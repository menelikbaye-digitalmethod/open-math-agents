import OMAStatements.S_oeis_a364175
import Mathlib
-- oeis-a364175: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-
Ported from: Mohamed Vadel Hadweni and Ahmedou Yahye Gleiguem Kheyri, bala-supercongruences,
https://github.com/Ahmedouyahya/bala-supercongruences, commit 697a8545e225bea2d2717a7774c0c6007babc817,
files lean/BalaProofs/UnitSquaresCore, UnitSquares, InvSquares, UnitSums, UnitProduct, BlockProduct,
ProductSplit, FactorialSplit, FloorCounting, GammaShift and A364175 (.lean). The authors' Lean code is
licensed under the Apache License, Version 2.0, and is used here under that licence. The definition
of a in A364175.lean is taken from the Formal Conjectures file
FormalConjectures/OEIS/Auto/364175_*.lean, Copyright 2026 The Formal Conjectures Authors,
Apache License, Version 2.0.
Changes: the modules are concatenated in import order, each in its own section; import lines
removed; the bridge at the end (OMA.solution) is new.
-/

section

open Finset

/-- Core arithmetic fact behind Lemma 3 of A361711 (`notes/A361711-proof.md`): for a prime `p ≥ 5`,
`k ≥ 1` and any integer `S` with `6 S = (q−1) q (2q−1) − p² (m−1) m (2m−1)`, where `q = p^k`, `m = p^(k−1)`,
one has `p^k ∣ S` (the two products carry `p^k` and `p^(k+1)` respectively, and `6` is a unit mod `p`). -/
theorem pk_dvd_core (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) (S : ℤ)
    (hS : 6 * S = ((p:ℤ) ^ k - 1) * (p:ℤ) ^ k * (2 * (p:ℤ) ^ k - 1)
                  - (p:ℤ) ^ 2 * (((p:ℤ) ^ (k - 1) - 1) * (p:ℤ) ^ (k - 1) * (2 * (p:ℤ) ^ (k - 1) - 1))) :
    (p:ℤ) ^ k ∣ S := by
  -- 6 and p^k are coprime
  have hnd : ¬ p ∣ 6 := by
    intro h
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) h
    interval_cases p
    · exact absurd h (by norm_num)
    · exact absurd hp (by norm_num)
  have hcop6 : Nat.Coprime 6 p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  have h6 : IsCoprime (6 : ℤ) ((p:ℤ) ^ k) := by
    have h := (Nat.isCoprime_iff_coprime.mpr hcop6)
    exact_mod_cast h.pow_right
  -- p^k divides 6 S
  have hA : (p:ℤ) ^ k ∣ ((p:ℤ) ^ k - 1) * (p:ℤ) ^ k * (2 * (p:ℤ) ^ k - 1) :=
    Dvd.dvd.mul_right (dvd_mul_left _ _) _
  have hB : (p:ℤ) ^ k ∣ (p:ℤ) ^ 2 * (((p:ℤ) ^ (k - 1) - 1) * (p:ℤ) ^ (k - 1) * (2 * (p:ℤ) ^ (k - 1) - 1)) := by
    have hpow : (p:ℤ) ^ k ∣ (p:ℤ) ^ 2 * (p:ℤ) ^ (k - 1) := by
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    have hre : (p:ℤ) ^ 2 * (((p:ℤ) ^ (k - 1) - 1) * (p:ℤ) ^ (k - 1) * (2 * (p:ℤ) ^ (k - 1) - 1))
        = ((p:ℤ) ^ 2 * (p:ℤ) ^ (k - 1)) * (((p:ℤ) ^ (k - 1) - 1) * (2 * (p:ℤ) ^ (k - 1) - 1)) := by ring
    rw [hre]
    exact Dvd.dvd.mul_right hpow _
  have hdvd : (p:ℤ) ^ k ∣ 6 * S := by
    rw [hS]
    exact dvd_sub hA hB
  exact h6.symm.dvd_of_dvd_mul_left hdvd

end

section

/-!
Lemma 3 of `notes/A361711-proof.md`, integer core (milestone M1):
for a prime `p ≥ 5` and `k ≥ 1`, the sum of the squares of the unit residues modulo `p^k`
(represented by `v < p^k` with `¬ p ∣ v`) is divisible by `p^k`.
-/

open Finset

/-- `6 * Σ_{i < m+1} i^2 = m (m+1) (2m+1)` -/
theorem six_mul_sum_sq (m : ℕ) :
    6 * (∑ i ∈ range (m + 1), i ^ 2) = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- The multiples of `p` below `p^k` (`k ≥ 1`) are exactly the `p * j` with `j < p^(k-1)`. -/
theorem filter_dvd_range_pow (p k : ℕ) (hp : 0 < p) (hk : 1 ≤ k) :
    (range (p ^ k)).filter (fun v => p ∣ v) = (range (p ^ (k - 1))).image (fun j => p * j) := by
  have hpk : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  ext x
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hx, ⟨j, rfl⟩⟩
    refine ⟨j, ?_, rfl⟩
    rw [hpk] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, dvd_mul_right p j⟩
    rw [hpk]
    exact Nat.mul_lt_mul_of_pos_left hj hp

/-- the sum of squares of the unit residues below `p^k`, as a difference of two full sums -/
theorem sum_unit_sq_eq (p k : ℕ) (hp : 0 < p) (hk : 1 ≤ k) :
    (∑ v ∈ (range (p ^ k)).filter (fun v => ¬ p ∣ v), (v : ℤ) ^ 2)
      = (∑ i ∈ range (p ^ k), (i : ℤ) ^ 2)
        - (p : ℤ) ^ 2 * (∑ j ∈ range (p ^ (k - 1)), (j : ℤ) ^ 2) := by
  have hsplit := sum_filter_add_sum_filter_not (range (p ^ k)) (fun v => p ∣ v) (fun v => v ^ 2)
  have hinj : Set.InjOn (fun j => p * j) ↑(range (p ^ (k - 1))) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  rw [filter_dvd_range_pow p k hp hk, sum_image hinj] at hsplit
  have h2 : ∑ x ∈ range (p ^ (k - 1)), (p * x) ^ 2 = p ^ 2 * ∑ j ∈ range (p ^ (k - 1)), j ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [h2] at hsplit
  have hc := congrArg (fun n : ℕ => (n : ℤ)) hsplit
  push_cast at hc ⊢
  linarith

/-- Main divisibility statement for `k ≥ 1` and `p ≥ 5` prime: `p^k ∣ Σ_{v < p^k, p ∤ v} v^2`. -/
theorem pk_dvd_sum_unit_sq (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    p ^ k ∣ ∑ v ∈ (range (p ^ k)).filter (fun v => ¬ p ∣ v), v ^ 2 := by
  have hp0 : 0 < p := hp.pos
  have hS := sum_unit_sq_eq p k hp0 hk
  have hq : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp0
  have hm : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp0
  have h1 : (6 : ℤ) * ∑ i ∈ range (p ^ k), (i : ℤ) ^ 2
      = ((p : ℤ) ^ k - 1) * (p : ℤ) ^ k * (2 * (p : ℤ) ^ k - 1) := by
    have h := six_mul_sum_sq (p ^ k - 1)
    rw [Nat.sub_add_cancel hq] at h
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub hq] at hc
    rw [hc]
    ring
  have h2 : (6 : ℤ) * ∑ j ∈ range (p ^ (k - 1)), (j : ℤ) ^ 2
      = ((p : ℤ) ^ (k - 1) - 1) * (p : ℤ) ^ (k - 1) * (2 * (p : ℤ) ^ (k - 1) - 1) := by
    have h := six_mul_sum_sq (p ^ (k - 1) - 1)
    rw [Nat.sub_add_cancel hm] at h
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub hm] at hc
    rw [hc]
    ring
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ ((∑ v ∈ (range (p ^ k)).filter (fun v => ¬ p ∣ v), v ^ 2 : ℕ) : ℤ) := by
    push_cast
    apply pk_dvd_core p k hp hp5 hk
    rw [hS]
    linear_combination h1 - (p : ℤ) ^ 2 * h2
  exact Int.natCast_dvd_natCast.mp hdvd

end

section

/-!
Lemma 3 of `notes/A361711-proof.md` (milestone M2):
for a prime `p ≥ 5`, `k ≥ 1`, `N = p^k`, `n = (N-1)/2` and
`U = {u ∈ [1, n] : p ∤ u}`, the sum of the squares of the inverses of the `u ∈ U`
modulo `N` vanishes modulo `N`.

Route: inversion permutes the units of `ZMod N` (sum over `(ZMod N)ˣ` reindexed by `x ↦ x⁻¹`),
so `Σ_{units} v⁻² = Σ_{units} v² = 0` (M1); the pairing `u ↦ N - u` identifies the full unit sum
with twice the half sum; `2` is a unit.
-/

open Finset

namespace Bala

/-- Reindexing a sum over the units of `ZMod (p^k)` as a sum over the natural numbers
`v < p^k` with `p ∤ v`. -/
theorem sum_units_eq (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)] {α : Type*}
    [AddCommMonoid α] (f : ZMod (p ^ k) → α) :
    ∑ x : (ZMod (p ^ k))ˣ, f x = ∑ v ∈ (range (p ^ k)).filter (fun v => ¬ p ∣ v), f v := by
  apply Finset.sum_bij (fun (x : (ZMod (p ^ k))ˣ) _ => (x : ZMod (p ^ k)).val)
  · intro x _
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    intro hdvd
    have hcop := ZMod.val_coe_unit_coprime x
    have hp1 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h1 : Nat.Coprime (x : ZMod (p ^ k)).val p := Nat.Coprime.coprime_dvd_right hp1 hcop
    have h2 := Nat.Coprime.eq_one_of_dvd h1.symm hdvd
    exact hp.one_lt.ne' h2
  · intro x _ y _ hxy
    exact Units.ext (ZMod.val_injective _ hxy)
  · intro v hv
    simp only [mem_filter, mem_range] at hv
    have hcop : Nat.Coprime v (p ^ k) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hv.2).symm
    refine ⟨ZMod.unitOfCoprime v hcop, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hv.1]
  · intro x _
    rw [ZMod.natCast_zmod_val]

/-- the sum of the inverse squares over all units below `p^k` vanishes in `ZMod (p^k)` -/
theorem sum_inv_sq_units_zero (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    ∑ v ∈ (range (p ^ k)).filter (fun v => ¬ p ∣ v), ((v : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← sum_units_eq p k hp hk (fun x => (x⁻¹) ^ 2)]
  have h1 : ∑ x : (ZMod (p ^ k))ˣ, ((x : ZMod (p ^ k))⁻¹) ^ 2
      = ∑ x : (ZMod (p ^ k))ˣ, ((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 := by
    apply Fintype.sum_congr
    intro x
    rw [ZMod.inv_coe_unit]
  have h2 := Equiv.sum_comp (Equiv.inv (ZMod (p ^ k))ˣ)
    (fun x : (ZMod (p ^ k))ˣ => ((x : ZMod (p ^ k)) ^ 2))
  simp only [Equiv.inv_apply] at h2
  rw [h1, h2, sum_units_eq p k hp hk (fun x => x ^ 2)]
  have hdvd := pk_dvd_sum_unit_sq p k hp hp5 hk
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  exact hz

/-- For a unit `a` of `ZMod N`, `((-a)⁻¹)^2 = (a⁻¹)^2`. -/
theorem neg_inv_sq {N : ℕ} (a : ZMod N) (ha : IsUnit a) : ((-a)⁻¹) ^ 2 = (a⁻¹) ^ 2 := by
  have h1 : (-a) * (-a)⁻¹ = 1 := ZMod.mul_inv_of_unit (-a) ha.neg
  have h2 : (-a) * (-(a⁻¹)) = 1 := by
    rw [neg_mul_neg]
    exact ZMod.mul_inv_of_unit a ha
  have h3 : (-a)⁻¹ = -(a⁻¹) := ha.neg.mul_left_cancel (h1.trans h2.symm)
  rw [h3, neg_sq]

/-- Lemma 3 in `ZMod (p^k)`: the half sum of inverse squares vanishes. -/
theorem sum_inv_sq_half_zero (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    ∑ u ∈ (Icc 1 ((p ^ k - 1) / 2)).filter (fun u => ¬ p ∣ u), ((u : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨n, hn⟩ := hodd
  have hn' : (p ^ k - 1) / 2 = n := by omega
  rw [hn']
  have hpN : p ∣ p ^ k := dvd_pow_self p (by omega)
  -- the full sum, split at `n`
  have hV := sum_inv_sq_units_zero p k hp hp5 hk
  rw [← sum_filter_add_sum_filter_not ((range (p ^ k)).filter (fun v => ¬ p ∣ v))
    (fun v => v ≤ n)] at hV
  have hV1 : ((range (p ^ k)).filter (fun v => ¬ p ∣ v)).filter (fun v => v ≤ n)
      = (Icc 1 n).filter (fun u => ¬ p ∣ u) := by
    ext v
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, h3⟩, h2⟩
      rcases Nat.eq_zero_or_pos v with rfl | h
      · exact absurd (dvd_zero p) h2
      · exact h
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
  have hV2 : ((range (p ^ k)).filter (fun v => ¬ p ∣ v)).filter (fun v => ¬ v ≤ n)
      = ((Icc 1 n).filter (fun u => ¬ p ∣ u)).image (fun u => p ^ k - u) := by
    ext v
    simp only [mem_filter, mem_range, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨p ^ k - v, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro hd
      apply h2
      have : v = p ^ k - (p ^ k - v) := by omega
      rw [this]
      exact Nat.dvd_sub hpN hd
    · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro hd
      apply h3
      have : u = p ^ k - (p ^ k - u) := by omega
      rw [this]
      exact Nat.dvd_sub hpN hd
  rw [hV1, hV2] at hV
  have hinj : Set.InjOn (fun u => p ^ k - u) ↑((Icc 1 n).filter (fun u => ¬ p ∣ u)) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    omega
  rw [sum_image hinj] at hV
  have hsame : ∀ u ∈ (Icc 1 n).filter (fun u => ¬ p ∣ u),
      (((p ^ k - u : ℕ) : ZMod (p ^ k))⁻¹) ^ 2 = ((u : ZMod (p ^ k))⁻¹) ^ 2 := by
    intro u hu
    simp only [mem_filter, mem_Icc] at hu
    have hcop : Nat.Coprime u (p ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu.2).symm
    have hunit : IsUnit (u : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime u (p ^ k)).mpr hcop
    have hcast : ((p ^ k - u : ℕ) : ZMod (p ^ k)) = -(u : ZMod (p ^ k)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hcast]
    exact neg_inv_sq _ hunit
  rw [sum_congr rfl hsame] at hV
  -- hV : S + S = 0 ; 2 is a unit
  have h2unit : IsUnit (2 : ZMod (p ^ k)) := by
    have hcop : Nat.Coprime 2 (p ^ k) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop
    simpa using this
  have h2 : (2 : ZMod (p ^ k)) * ∑ u ∈ (Icc 1 n).filter (fun u => ¬ p ∣ u),
      ((u : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
    rw [two_mul]
    exact hV
  exact (h2unit.mul_right_eq_zero).mp h2

end Bala

end

section

/-!
# Generalised Wolstenholme sums over the units below `p^r`

Lemma 2 of `notes/TheoremF-coefficient-framing-proof.md`, which is the arithmetic input of the
unit-product principle of `notes/A364175-A364178-factorial-ratio-towers.md`.
For a prime `p ≥ 5`, `r ≥ 1` and `R_r = {v < p^r : p ∤ v}`:

* `S₂ = Σ_{v ∈ R_r} v⁻² ≡ 0 (mod p^r)` — the integer form of `sum_inv_sq_units_zero` (`InvSquares`);
* `S₁ = Σ_{v ∈ R_r} v⁻¹ ≡ 0 (mod p^(2r))` — by the pairing `v ↦ p^r − v`: modulo `p^(2r)` one has
  `(p^r − v)⁻¹ = −v⁻¹ − p^r v⁻²`, hence `2 S₁ ≡ −p^r S₂ ≡ 0`.

Both statements are given for an arbitrary system `w : ℕ → ℤ` of integer inverses.
-/

open Finset

namespace Bala

theorem coprime_pow_of_mem {p r v : ℕ} (hp : p.Prime)
    (hv : v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v)) (k : ℕ) :
    Nat.Coprime v (p ^ k) := by
  simp only [mem_filter, mem_range] at hv
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hv.2).symm

theorem isUnit_of_mem {p r v : ℕ} (hp : p.Prime)
    (hv : v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v)) (k : ℕ) :
    IsUnit (v : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime v (p ^ k)).mpr (coprime_pow_of_mem hp hv k)

/-- `S₂ ≡ 0 (mod p^r)`, integer form: if `w v` is an inverse of `v` modulo `p^r` for every
`v ∈ R_r`, then `Σ_{v ∈ R_r} (w v)^2 ≡ 0 (mod p^r)`. -/
theorem sum_inv_sq_units_modEq (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (w : ℕ → ℤ)
    (hw : ∀ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      (v : ℤ) * w v ≡ 1 [ZMOD ((p ^ r : ℕ) : ℤ)]) :
    (∑ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (w v) ^ 2) ≡ 0 [ZMOD ((p ^ r : ℕ) : ℤ)] := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsame : ∀ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      ((w v : ℤ) : ZMod (p ^ r)) ^ 2 = ((v : ZMod (p ^ r))⁻¹) ^ 2 := by
    intro v hv
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hw v hv)
    push_cast at h
    have hunit : IsUnit (v : ZMod (p ^ r)) := isUnit_of_mem hp hv r
    have h1 : (v : ZMod (p ^ r)) * (v : ZMod (p ^ r))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
    rw [hunit.mul_left_cancel (h.trans h1.symm)]
  have hz := sum_inv_sq_units_zero p r hp hp5 hr
  rw [← sum_congr rfl hsame] at hz
  apply Int.modEq_zero_iff_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact hz

/-- `S₁ ≡ 0 (mod p^(2r))`, integer form: if `w v` is an inverse of `v` modulo `p^(2r)` for every
`v ∈ R_r`, then `Σ_{v ∈ R_r} w v ≡ 0 (mod p^(2r))`. -/
theorem sum_inv_units_modEq (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (w : ℕ → ℤ)
    (hw : ∀ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      (v : ℤ) * w v ≡ 1 [ZMOD ((p ^ (2 * r) : ℕ) : ℤ)]) :
    (∑ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), w v) ≡ 0 [ZMOD ((p ^ (2 * r) : ℕ) : ℤ)] := by
  have : NeZero (p ^ (2 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set S := (range (p ^ r)).filter (fun v => ¬ p ∣ v) with hS
  have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
  -- the inverses in `ZMod (p^(2r))`
  have hinv : ∀ v ∈ S, (v : ZMod (p ^ (2 * r))) * ((w v : ℤ) : ZMod (p ^ (2 * r))) = 1 := by
    intro v hv
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hw v hv)
    push_cast at h
    exact h
  -- `(p^r)^2 = 0`
  have hp2 : ((p : ZMod (p ^ (2 * r))) ^ r) ^ 2 = 0 := by
    have h0 : ((p ^ (2 * r) : ℕ) : ZMod (p ^ (2 * r))) = 0 := ZMod.natCast_self _
    push_cast at h0
    calc ((p : ZMod (p ^ (2 * r))) ^ r) ^ 2 = (p : ZMod (p ^ (2 * r))) ^ (2 * r) := by ring
      _ = 0 := h0
  -- `v ↦ p^r - v` preserves `S`
  have hmem : ∀ v ∈ S, p ^ r - v ∈ S := by
    intro v hv
    simp only [hS, mem_filter, mem_range] at hv ⊢
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv.2 (dvd_zero p)
    refine ⟨by omega, ?_⟩
    intro hd
    apply hv.2
    have : v = p ^ r - (p ^ r - v) := by omega
    rw [this]
    exact Nat.dvd_sub hpr hd
  have hlt : ∀ v ∈ S, v < p ^ r := by
    intro v hv
    simp only [hS, mem_filter, mem_range] at hv
    exact hv.1
  -- the reflection formula `(p^r - v)⁻¹ = -v⁻¹ - p^r v⁻²`
  have hrefl : ∀ v ∈ S, ((w (p ^ r - v) : ℤ) : ZMod (p ^ (2 * r)))
      = -((w v : ℤ) : ZMod (p ^ (2 * r)))
        - (p : ZMod (p ^ (2 * r))) ^ r * ((w v : ℤ) : ZMod (p ^ (2 * r))) ^ 2 := by
    intro v hv
    have h1 := hinv v hv
    have h2 := hinv (p ^ r - v) (hmem v hv)
    have hcast : ((p ^ r - v : ℕ) : ZMod (p ^ (2 * r))) = (p : ZMod (p ^ (2 * r))) ^ r - v := by
      rw [Nat.cast_sub (hlt v hv).le]
      push_cast
      ring
    rw [hcast] at h2
    set x : ZMod (p ^ (2 * r)) := ((w v : ℤ) : ZMod (p ^ (2 * r))) with hx
    set y : ZMod (p ^ (2 * r)) := ((w (p ^ r - v) : ℤ) : ZMod (p ^ (2 * r))) with hy
    set P : ZMod (p ^ (2 * r)) := (p : ZMod (p ^ (2 * r))) ^ r with hP
    -- both `y` and `-x - P x^2` are inverses of `P - v`
    linear_combination (-(y) * (1 + P * x)) * h1 + (y * x ^ 2) * hp2 + (-x - P * x ^ 2) * h2
  -- reindex the sum by `v ↦ p^r - v`
  have hsum_refl : ∑ v ∈ S, ((w (p ^ r - v) : ℤ) : ZMod (p ^ (2 * r)))
      = ∑ v ∈ S, ((w v : ℤ) : ZMod (p ^ (2 * r))) := by
    apply Finset.sum_nbij' (fun v => p ^ r - v) (fun v => p ^ r - v)
    · intro v hv
      exact hmem v hv
    · intro v hv
      exact hmem v hv
    · intro v hv
      have := hlt v hv
      show p ^ r - (p ^ r - v) = v
      omega
    · intro v hv
      have := hlt v hv
      show p ^ r - (p ^ r - v) = v
      omega
    · intro v _
      rfl
  -- `2 Σ x = -p^r Σ x²`
  have hsum2 : (2 : ZMod (p ^ (2 * r))) * ∑ v ∈ S, ((w v : ℤ) : ZMod (p ^ (2 * r)))
      = -((p : ZMod (p ^ (2 * r))) ^ r * ∑ v ∈ S, ((w v : ℤ) : ZMod (p ^ (2 * r))) ^ 2) := by
    have h := hsum_refl
    rw [sum_congr rfl hrefl, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at h
    linear_combination -h
  -- `p^r Σ x² = 0` from `S₂ ≡ 0 (mod p^r)`
  have hS2 : (p : ZMod (p ^ (2 * r))) ^ r * ∑ v ∈ S, ((w v : ℤ) : ZMod (p ^ (2 * r))) ^ 2 = 0 := by
    have hw' : ∀ v ∈ S, (v : ℤ) * w v ≡ 1 [ZMOD ((p ^ r : ℕ) : ℤ)] := by
      intro v hv
      exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))) (hw v hv)
    have h := sum_inv_sq_units_modEq p r hp hp5 hr w hw'
    have hdvd : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * ∑ v ∈ S, (w v) ^ 2 := by
      have h1 := Int.modEq_zero_iff_dvd.mp h
      have h2 : ((p ^ (2 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h2]
      exact mul_dvd_mul_left _ h1
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h3
    exact h3
  -- `2` is a unit
  have h2unit : IsUnit (2 : ZMod (p ^ (2 * r))) := by
    have hcop : Nat.Coprime 2 (p ^ (2 * r)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have := (ZMod.isUnit_iff_coprime 2 (p ^ (2 * r))).mpr hcop
    simpa using this
  have hzero : ∑ v ∈ S, ((w v : ℤ) : ZMod (p ^ (2 * r))) = 0 := by
    have h := hsum2
    rw [hS2, neg_zero] at h
    exact (h2unit.mul_right_eq_zero).mp h
  apply Int.modEq_zero_iff_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact hzero

end Bala

end

section

/-!
# The unit-product principle, core lemma

Lemma A/B of `notes/A364175-A364178-factorial-ratio-towers.md`, in one statement:
for a prime `p ≥ 5`, `r ≥ 1`, `R_r = {v < p^r : p ∤ v}`, and `e ∈ ZMod (p^(3r))`,

  `∏_{v ∈ R_r} (1 + e p^r v⁻¹) = 1`   in `ZMod (p^(3r))`.

Proof: with `ε_v = e p^r v⁻¹` all triple products vanish (`p^(3r) = 0`), so
`2 ∏ (1 + ε_v) = 2 + 2 e₁ + e₁² − Σ ε_v²`, and `e₁ = e p^r S₁ = 0`, `Σ ε_v² = e² p^(2r) S₂ = 0`
by the generalised Wolstenholme congruences of `UnitSums`; finally `2` is a unit.

Consequence (`prod_linear_block`): `∏_{v ∈ R_r} (d v + c p^r) = d^{|R_r|} ∏_{v ∈ R_r} v` for every
unit `d` and every `c`.
-/

open Finset

namespace Bala

/-- `2 ∏ (1 + ε u) = 2 + 2 Σ ε u + (Σ ε u)² − Σ (ε u)²` when all triple products vanish. -/
theorem two_mul_prod_one_add {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ε : ι → R) (h : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, ε u * ε v * ε w = 0) :
    2 * ∏ u ∈ s, (1 + ε u)
      = 2 + 2 * (∑ u ∈ s, ε u) + (∑ u ∈ s, ε u) ^ 2 - ∑ u ∈ s, (ε u) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun u hu v hv w hw =>
      h u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
    have h1 : ε a * (∑ u ∈ s, ε u) ^ 2 = 0 := by
      rw [sq, sum_mul_sum, mul_sum]
      apply sum_eq_zero
      intro u hu
      rw [mul_sum]
      apply sum_eq_zero
      intro v hv
      rw [← mul_assoc]
      exact h a (mem_insert_self a s) u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    have h2 : ε a * ∑ u ∈ s, (ε u) ^ 2 = 0 := by
      rw [mul_sum]
      apply sum_eq_zero
      intro u hu
      rw [sq, ← mul_assoc]
      exact h a (mem_insert_self a s) u (mem_insert_of_mem hu) u (mem_insert_of_mem hu)
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 + ε a) * ih' + h1 - h2

/-- Core of the unit-product principle: `∏_{v ∈ R_r} (1 + e p^r v⁻¹) = 1` in `ZMod (p^(3r))`. -/
theorem prod_one_add_mul_inv (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (e : ZMod (p ^ (3 * r))) :
    ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      (1 + e * (p : ZMod (p ^ (3 * r))) ^ r * (v : ZMod (p ^ (3 * r)))⁻¹) = 1 := by
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set S := (range (p ^ r)).filter (fun v => ¬ p ∣ v) with hS
  set P : ZMod (p ^ (3 * r)) := (p : ZMod (p ^ (3 * r))) ^ r with hP
  have hP3 : P ^ 3 = 0 := by
    have h0 : ((p ^ (3 * r) : ℕ) : ZMod (p ^ (3 * r))) = 0 := ZMod.natCast_self _
    push_cast at h0
    calc P ^ 3 = (p : ZMod (p ^ (3 * r))) ^ (3 * r) := by rw [hP]; ring
      _ = 0 := h0
  -- integer inverses modulo `p^(3r)`
  have hinv : ∀ v ∈ S, ∃ w : ℤ, (v : ℤ) * w ≡ 1 [ZMOD ((p ^ (3 * r) : ℕ) : ℤ)] := by
    intro v hv
    have hc : Nat.Coprime v (p ^ (3 * r)) := coprime_pow_of_mem hp hv (3 * r)
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hc
    refine ⟨a, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨b, by linear_combination -hab⟩
  choose! w hw using hinv
  have hwcast : ∀ v ∈ S, ((w v : ℤ) : ZMod (p ^ (3 * r))) = (v : ZMod (p ^ (3 * r)))⁻¹ := by
    intro v hv
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hw v hv)
    push_cast at h
    have hunit := isUnit_of_mem hp hv (3 * r)
    have h1 : (v : ZMod (p ^ (3 * r))) * (v : ZMod (p ^ (3 * r)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hunit
    exact hunit.mul_left_cancel (h.trans h1.symm)
  -- `p^r S₁ = 0`
  have hS1 : P * ∑ v ∈ S, (v : ZMod (p ^ (3 * r)))⁻¹ = 0 := by
    have hw' : ∀ v ∈ S, (v : ℤ) * w v ≡ 1 [ZMOD ((p ^ (2 * r) : ℕ) : ℤ)] := fun v hv =>
      Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))) (hw v hv)
    have h := sum_inv_units_modEq p r hp hp5 hr w hw'
    have hdvd : ((p ^ (3 * r) : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * ∑ v ∈ S, w v := by
      have h1 := Int.modEq_zero_iff_dvd.mp h
      have h2 : ((p ^ (3 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * ((p ^ (2 * r) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h2]
      exact mul_dvd_mul_left _ h1
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h3
    rw [sum_congr rfl hwcast] at h3
    exact h3
  -- `p^(2r) S₂ = 0`
  have hS2 : P ^ 2 * ∑ v ∈ S, ((v : ZMod (p ^ (3 * r)))⁻¹) ^ 2 = 0 := by
    have hw' : ∀ v ∈ S, (v : ℤ) * w v ≡ 1 [ZMOD ((p ^ r : ℕ) : ℤ)] := fun v hv =>
      Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))) (hw v hv)
    have h := sum_inv_sq_units_modEq p r hp hp5 hr w hw'
    have hdvd : ((p ^ (3 * r) : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) ^ 2 * ∑ v ∈ S, (w v) ^ 2 := by
      have h1 := Int.modEq_zero_iff_dvd.mp h
      have h2 : ((p ^ (3 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) ^ 2 * ((p ^ r : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h2]
      exact mul_dvd_mul_left _ h1
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h3
    have h4 : ∀ v ∈ S, ((w v : ℤ) : ZMod (p ^ (3 * r))) ^ 2
        = ((v : ZMod (p ^ (3 * r)))⁻¹) ^ 2 := by
      intro v hv
      rw [hwcast v hv]
    rw [sum_congr rfl h4] at h3
    exact h3
  -- the expansion
  have hε : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S,
      (e * P * (u : ZMod (p ^ (3 * r)))⁻¹) * (e * P * (v : ZMod (p ^ (3 * r)))⁻¹)
        * (e * P * (x : ZMod (p ^ (3 * r)))⁻¹) = 0 := by
    intro u _ v _ x _
    linear_combination (e ^ 3 * (u : ZMod (p ^ (3 * r)))⁻¹ * (v : ZMod (p ^ (3 * r)))⁻¹
      * (x : ZMod (p ^ (3 * r)))⁻¹) * hP3
  have hexp : 2 * ∏ v ∈ S, (1 + e * P * (v : ZMod (p ^ (3 * r)))⁻¹)
      = 2 + 2 * (∑ v ∈ S, e * P * (v : ZMod (p ^ (3 * r)))⁻¹)
        + (∑ v ∈ S, e * P * (v : ZMod (p ^ (3 * r)))⁻¹) ^ 2
        - ∑ v ∈ S, (e * P * (v : ZMod (p ^ (3 * r)))⁻¹) ^ 2 :=
    two_mul_prod_one_add S (fun v => e * P * (v : ZMod (p ^ (3 * r)))⁻¹) hε
  have hsum1 : ∑ v ∈ S, e * P * (v : ZMod (p ^ (3 * r)))⁻¹ = 0 := by
    rw [← mul_sum, mul_assoc, hS1, mul_zero]
  have hsum2 : ∑ v ∈ S, (e * P * (v : ZMod (p ^ (3 * r)))⁻¹) ^ 2 = 0 := by
    have h : ∀ v ∈ S, (e * P * (v : ZMod (p ^ (3 * r)))⁻¹) ^ 2
        = e ^ 2 * (P ^ 2 * ((v : ZMod (p ^ (3 * r)))⁻¹) ^ 2) := by
      intro v _
      ring
    rw [sum_congr rfl h, ← mul_sum, ← mul_sum, hS2, mul_zero]
  rw [hsum1, hsum2] at hexp
  have h2unit : IsUnit (2 : ZMod (p ^ (3 * r))) := by
    have hcop : Nat.Coprime 2 (p ^ (3 * r)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have := (ZMod.isUnit_iff_coprime 2 (p ^ (3 * r))).mpr hcop
    simpa using this
  have hfin : (2 : ZMod (p ^ (3 * r))) * ∏ v ∈ S, (1 + e * P * (v : ZMod (p ^ (3 * r)))⁻¹)
      = 2 * 1 := by
    rw [hexp]
    ring
  exact h2unit.mul_left_cancel hfin

/-- `∏_{v ∈ R_r} (d v + c p^r) = d^{|R_r|} ∏_{v ∈ R_r} v` in `ZMod (p^(3r))`, for a unit `d`. -/
theorem prod_linear_block (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (d c : ZMod (p ^ (3 * r))) (hd : IsUnit d) :
    ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
        (d * (v : ZMod (p ^ (3 * r))) + c * (p : ZMod (p ^ (3 * r))) ^ r)
      = d ^ ((range (p ^ r)).filter (fun v => ¬ p ∣ v)).card
        * ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (v : ZMod (p ^ (3 * r))) := by
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set S := (range (p ^ r)).filter (fun v => ¬ p ∣ v) with hS
  have hdd : d * d⁻¹ = 1 := ZMod.mul_inv_of_unit d hd
  have hfac : ∀ v ∈ S, d * (v : ZMod (p ^ (3 * r))) + c * (p : ZMod (p ^ (3 * r))) ^ r
      = (d * (v : ZMod (p ^ (3 * r))))
        * (1 + c * d⁻¹ * (p : ZMod (p ^ (3 * r))) ^ r * (v : ZMod (p ^ (3 * r)))⁻¹) := by
    intro v hv
    have hvv : (v : ZMod (p ^ (3 * r))) * (v : ZMod (p ^ (3 * r)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (isUnit_of_mem hp hv (3 * r))
    linear_combination
      (-(c * (p : ZMod (p ^ (3 * r))) ^ r
        * ((v : ZMod (p ^ (3 * r))) * (v : ZMod (p ^ (3 * r)))⁻¹))) * hdd
      + (-(c * (p : ZMod (p ^ (3 * r))) ^ r)) * hvv
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_mul_distrib, prod_const,
    prod_one_add_mul_inv p r hp hp5 hr (c * d⁻¹), mul_one]

end Bala

end

section

/-!
# Block decomposition of the units below `m p^r`, and Lemmas A, B of
`notes/A364175-A364178-factorial-ratio-towers.md`

The units in `[0, m p^r)` are the `b p^r + v` with `b < m`, `v ∈ R_r`. Hence, in `ZMod (p^(3r))`
(`p ≥ 5`, `r ≥ 1`, `W = ∏_{v ∈ R_r} v`):

* Lemma A: `∏_{k < m p^r, p ∤ k} k = W^m`;
* Lemma B: `∏_{k < m p^r, p ∤ k} (d k + c p^r) = ∏_{k < m p^r, p ∤ k} (d k)` for a unit `d` and any `c`.
-/

open Finset

namespace Bala

/-- The units below `m p^r`, decomposed into `m` blocks `b p^r + R_r`. -/
theorem prod_units_blocks {M : Type*} [CommMonoid M] (p r m : ℕ) (hp : 0 < p) (hr : 1 ≤ r)
    (f : ℕ → M) :
    ∏ k ∈ (range (m * p ^ r)).filter (fun k => ¬ p ∣ k), f k
      = ∏ b ∈ range m, ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), f (b * p ^ r + v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← ih]
    simp only [prod_filter]
    rw [add_mul, one_mul, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro v _
    have hdvd : p ∣ m * p ^ r := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) m
    have hiff : p ∣ m * p ^ r + v ↔ p ∣ v := Nat.dvd_add_right hdvd
    simp only [hiff]

/-- Lemma A: `∏_{k < m p^r, p ∤ k} k = W^m` in `ZMod (p^(3r))`. -/
theorem prod_units_eq_pow (p r m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∏ k ∈ (range (m * p ^ r)).filter (fun k => ¬ p ∣ k), (k : ZMod (p ^ (3 * r)))
      = (∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (v : ZMod (p ^ (3 * r)))) ^ m := by
  rw [prod_units_blocks p r m hp.pos hr]
  have hW : (∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (v : ZMod (p ^ (3 * r)))) ^ m
      = ∏ _b ∈ range m, ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
          (v : ZMod (p ^ (3 * r))) := by
    rw [prod_const, card_range]
  rw [hW]
  apply prod_congr rfl
  intro b _
  have h := prod_linear_block p r hp hp5 hr 1 (b : ZMod (p ^ (3 * r))) isUnit_one
  simp only [one_mul, one_pow] at h
  rw [← h]
  apply prod_congr rfl
  intro v _
  push_cast
  ring

/-- Lemma B: `∏_{k < m p^r, p ∤ k} (d k + c p^r) = ∏_{k < m p^r, p ∤ k} (d k)` for a unit `d`. -/
theorem prod_units_linear (p r m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (d c : ZMod (p ^ (3 * r))) (hd : IsUnit d) :
    ∏ k ∈ (range (m * p ^ r)).filter (fun k => ¬ p ∣ k),
        (d * (k : ZMod (p ^ (3 * r))) + c * (p : ZMod (p ^ (3 * r))) ^ r)
      = ∏ k ∈ (range (m * p ^ r)).filter (fun k => ¬ p ∣ k), (d * (k : ZMod (p ^ (3 * r)))) := by
  rw [prod_units_blocks p r m hp.pos hr, prod_units_blocks p r m hp.pos hr]
  apply prod_congr rfl
  intro b _
  have h1 := prod_linear_block p r hp hp5 hr d (d * b + c) hd
  have h2 := prod_linear_block p r hp hp5 hr d (d * b) hd
  rw [← h2] at h1
  have e1 : ∀ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      d * ((b * p ^ r + v : ℕ) : ZMod (p ^ (3 * r))) + c * (p : ZMod (p ^ (3 * r))) ^ r
        = d * (v : ZMod (p ^ (3 * r))) + (d * b + c) * (p : ZMod (p ^ (3 * r))) ^ r := by
    intro v _
    push_cast
    ring
  have e2 : ∀ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v),
      d * ((b * p ^ r + v : ℕ) : ZMod (p ^ (3 * r)))
        = d * (v : ZMod (p ^ (3 * r))) + (d * b) * (p : ZMod (p ^ (3 * r))) ^ r := by
    intro v _
    push_cast
    ring
  rw [prod_congr rfl e1, prod_congr rfl e2]
  exact h1

/-- `W` is a unit of `ZMod (p^(3r))`. -/
theorem isUnit_W (p r : ℕ) (hp : p.Prime) :
    IsUnit (∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (v : ZMod (p ^ (3 * r)))) := by
  have hc : Nat.Coprime (∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), v) (p ^ (3 * r)) := by
    apply Nat.Coprime.prod_left
    intro v hv
    exact coprime_pow_of_mem hp hv (3 * r)
  have := (ZMod.isUnit_iff_coprime _ _).mpr hc
  push_cast at this
  exact this

end Bala

end

section

/-!
Lemma 2 of `notes/A361711-proof.md` in product form (milestone M3).

For `M = p·M'` with `p` and `M'` odd, `n = (M-1)/2`, `n' = (M'-1)/2` and any `g : ℚ → ℚ`,

  `∏_{i=1}^{n} g(M/i) = (∏_{u ∈ U} g(M/u)) · ∏_{i=1}^{n'} g(M'/i)`,   `U = {u ∈ [1,n] : p ∤ u}`.

Applied with `g x = 1 - x^2` this is `(E1)·(E2)` of the note.
Also the product formulas `(-1)^n C(2n,n) = ∏_{i<n} (1 - (2n+1)/(i+1))` and
`C(3n+1,n) = ∏_{i<n} (1 + (2n+1)/(i+1))`.
-/

open Finset

namespace Bala

/-- the multiples of `p` in `[1, p*n'+q]` (with `q < p`) are the `p*i'` with `i' ∈ [1, n']` -/
theorem filter_dvd_Icc (p n' q : ℕ) (hq : q < p) :
    (Icc 1 (p * n' + q)).filter (fun i => p ∣ i) = (Icc 1 n').image (fun i => p * i) := by
  ext x
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩
    refine ⟨i, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · omega
      · exact h
    · by_contra hcon
      push_neg at hcon
      have h3 : p * (n' + 1) ≤ p * i := Nat.mul_le_mul_left p hcon
      have h4 : p * (n' + 1) = p * n' + p := Nat.mul_succ p n'
      omega
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p i⟩
    · have : 0 < p * i := Nat.mul_pos (by omega) h1
      omega
    · have : p * i ≤ p * n' := Nat.mul_le_mul_left p h2
      omega

/-- products over `Icc 1 n` versus products over `range n` -/
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Icc 1 n, f i = ∏ i ∈ range n, f (i + 1) := by
  have : Icc 1 n = Ico 1 (n + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [this, prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  apply prod_congr rfl
  intro i _
  rw [add_comm]

end Bala

end

section

/-!
# Lemma C of `notes/A364175-A364178-factorial-ratio-towers.md` (Legendre-type splittings)

For `p ≥ 1` and `M ≥ 0`, with `U p Y := ∏_{k < Y, p ∤ k} k`:

* `(pM)! = p^M · M! · U p (pM)`;
* `∏_{j=1}^{pM} (u·pM + d·j) = p^M · ∏_{i=1}^{M} (u·M + d·i) · ∏_{j < pM, p ∤ j} (u·pM + d·j)`;
* `#{k < pM : p ∤ k} = pM − M`.
-/

open Finset

namespace Bala

/-- the product of the integers below `Y` that are prime to `p` -/
def U (p Y : ℕ) : ℕ := ∏ k ∈ (range Y).filter (fun k => ¬ p ∣ k), k

theorem prod_Icc_id_eq_factorial' (n : ℕ) : ∏ i ∈ Icc 1 n, i = n.factorial := by
  rw [prod_Icc_one_eq_prod_range (fun i => i) n]
  exact prod_range_add_one_eq_factorial n

theorem filter_not_dvd_Icc_eq_range (p M : ℕ) :
    (Icc 1 (p * M)).filter (fun k => ¬ p ∣ k) = (range (p * M)).filter (fun k => ¬ p ∣ k) := by
  ext k
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    rcases Nat.lt_or_ge k (p * M) with h | h
    · exact h
    · exfalso
      apply h3
      rw [le_antisymm h2 h]
      exact dvd_mul_right p M
  · rintro ⟨h1, h3⟩
    refine ⟨⟨?_, h1.le⟩, h3⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (dvd_zero p) h3
    · exact h

/-- Lemma C: `(pM)! = p^M · M! · U p (pM)`. -/
theorem factorial_mul_eq (p M : ℕ) (hp : 0 < p) :
    (p * M).factorial = p ^ M * M.factorial * U p (p * M) := by
  have hsplit : (∏ x ∈ (Icc 1 (p * M)).filter (fun k => p ∣ k), x)
      * ∏ x ∈ (Icc 1 (p * M)).filter (fun k => ¬ p ∣ k), x = ∏ x ∈ Icc 1 (p * M), x :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← prod_Icc_id_eq_factorial' (p * M), ← hsplit, filter_not_dvd_Icc_eq_range p M]
  unfold U
  congr 1
  have hf := filter_dvd_Icc p M 0 hp
  rw [add_zero] at hf
  rw [hf, prod_image]
  · rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, prod_Icc_id_eq_factorial']
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp hxy

/-- the linear-form product, split into the multiples of `p` (which reproduce the lower level)
and the units -/
theorem prod_linear_split (p M u d : ℕ) (hp : 0 < p) :
    ∏ j ∈ Icc 1 (p * M), (u * (p * M) + d * j)
      = p ^ M * (∏ i ∈ Icc 1 M, (u * M + d * i))
        * ∏ j ∈ (range (p * M)).filter (fun j => ¬ p ∣ j), (u * (p * M) + d * j) := by
  have hsplit : (∏ j ∈ (Icc 1 (p * M)).filter (fun k => p ∣ k), (u * (p * M) + d * j))
      * ∏ j ∈ (Icc 1 (p * M)).filter (fun k => ¬ p ∣ k), (u * (p * M) + d * j)
      = ∏ j ∈ Icc 1 (p * M), (u * (p * M) + d * j) :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← hsplit, filter_not_dvd_Icc_eq_range p M]
  congr 1
  have hf := filter_dvd_Icc p M 0 hp
  rw [add_zero] at hf
  rw [hf, prod_image]
  · have h : ∀ i ∈ Icc 1 M, u * (p * M) + d * (p * i) = p * (u * M + d * i) := by
      intro i _
      ring
    rw [prod_congr rfl h, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp hxy

/-- the multiples of `p` below `pX` -/
theorem filter_dvd_range_mul (p X : ℕ) (hp : 0 < p) :
    (range (p * X)).filter (fun v => p ∣ v) = (range X).image (fun j => p * j) := by
  ext x
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hx, ⟨j, rfl⟩⟩
    exact ⟨j, Nat.lt_of_mul_lt_mul_left hx, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hj hp, dvd_mul_right p j⟩

/-- `#{k < pX : p ∤ k} = pX − X` -/
theorem card_filter_not_dvd_range_mul (p X : ℕ) (hp : 0 < p) :
    ((range (p * X)).filter (fun v => ¬ p ∣ v)).card = p * X - X := by
  have h := card_filter_add_card_filter_not (s := range (p * X)) (fun v => p ∣ v)
  have hinj : Function.Injective (fun j => p * j) := fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  rw [filter_dvd_range_mul p X hp, card_image_of_injective _ hinj, card_range, card_range] at h
  omega

end Bala

end

section

/-!
# Counting and floor lemmas for the integrality proofs of §1 of
`notes/A364175-A364178-factorial-ratio-towers.md`

* `mul_div_decompose`: `a n / Q = a (n / Q) + a (n % Q) / Q`;
* `card_filter_le_div_add`: for `gcd(Q, d) = 1`, `#{1 ≤ j ≤ n : Q ∣ u n + d j} ≤ n / Q + [Q ≤ (u+d)(n % Q)]`
  (at most one solution per block of `Q` consecutive integers; none in the last partial block
  unless `(u+d)(n % Q) ≥ Q`);
* the finite floor checks (`floor_ineq_b`, `floor_ineq_vas`, …), reduced to a `decide` over
  `k = L ρ / Q < L`;
* Legendre bookkeeping: `padicValNat_factorial_of_lt`, `padicValNat_finset_prod`,
  `padicValNat_prod_linear`.
-/

open Finset

namespace Bala

theorem mul_div_decompose (a m Q : ℕ) (hQ : 0 < Q) :
    a * m / Q = a * (m / Q) + a * (m % Q) / Q := by
  have h : a * m = a * (m % Q) + Q * (a * (m / Q)) := by
    have := Nat.div_add_mod m Q
    calc a * m = a * (Q * (m / Q) + m % Q) := by rw [this]
      _ = a * (m % Q) + Q * (a * (m / Q)) := by ring
  rw [h, Nat.add_mul_div_left _ _ hQ, add_comm]

/-- `c ρ / Q = (c k ρ / Q) / k` -/
theorem div_scale (c k ρ Q : ℕ) (hk : 0 < k) : c * ρ / Q = c * k * ρ / Q / k := by
  rw [Nat.div_div_eq_div_mul, show c * k * ρ = k * (c * ρ) by ring, show Q * k = k * Q by ring,
    Nat.mul_div_mul_left _ _ hk]

theorem div_lt_of_lt (L ρ Q : ℕ) (hL : 0 < L) (hQ : 0 < Q) (hρ : ρ < Q) : L * ρ / Q < L := by
  rw [Nat.div_lt_iff_lt_mul hQ]
  exact Nat.mul_lt_mul_of_pos_left hρ hL

/-! ### Finite floor checks -/

theorem check_b : ∀ k, k < 30 → k / 5 + k / 6 + (if 10 ≤ k then 1 else 0) ≤ k / 3 + k / 10 := by
  decide

theorem check_vas : ∀ k, k < 60 → k / 5 + k / 6 + k / 30 + k / 20 ≤ k / 3 + k / 10 + k / 60 := by
  decide

theorem check_a : ∀ k, k < 30 → k / 10 + k / 15 + (if 6 ≤ k then 1 else 0) ≤ k / 5 := by
  decide

theorem check_vas_a : ∀ k, k < 90 → k / 10 + k / 15 + k / 18 ≤ k / 5 + k / 45 := by
  decide

/-- the floor inequality for A364175: `⌊3x⌋ + ⌊2x⌋ + [x ≥ 1/5] ≤ ⌊6x⌋` on `[0,1)` -/
theorem floor_ineq_a (Q ρ : ℕ) (hQ : 0 < Q) (hρ : ρ < Q) :
    3 * ρ / Q + 2 * ρ / Q + (if Q ≤ 5 * ρ then 1 else 0) ≤ 6 * ρ / Q := by
  have h3 : 3 * ρ / Q = 30 * ρ / Q / 10 := by
    have := div_scale 3 10 ρ Q (by norm_num)
    rwa [show 3 * 10 = 30 by norm_num] at this
  have h2 : 2 * ρ / Q = 30 * ρ / Q / 15 := by
    have := div_scale 2 15 ρ Q (by norm_num)
    rwa [show 2 * 15 = 30 by norm_num] at this
  have h6 : 6 * ρ / Q = 30 * ρ / Q / 5 := by
    have := div_scale 6 5 ρ Q (by norm_num)
    rwa [show 6 * 5 = 30 by norm_num] at this
  have hind : (Q ≤ 5 * ρ) ↔ 6 ≤ 30 * ρ / Q := by
    rw [Nat.le_div_iff_mul_le hQ]
    constructor <;> intro h <;> omega
  have hlt : 30 * ρ / Q < 30 := div_lt_of_lt 30 ρ Q (by norm_num) hQ hρ
  have hite : (if Q ≤ 5 * ρ then 1 else 0) = (if 6 ≤ 30 * ρ / Q then 1 else 0) := by
    simp only [hind]
  rw [h3, h2, h6, hite]
  exact check_a _ hlt

/-- the Landau inequality of the Vasyunin ratio `(18m)!(2m)!/((9m)!(6m)!(5m)!)` -/
theorem floor_ineq_vas_a (Q ρ : ℕ) (hQ : 0 < Q) (hρ : ρ < Q) :
    9 * ρ / Q + 6 * ρ / Q + 5 * ρ / Q ≤ 18 * ρ / Q + 2 * ρ / Q := by
  have h9 : 9 * ρ / Q = 90 * ρ / Q / 10 := by
    have := div_scale 9 10 ρ Q (by norm_num)
    rwa [show 9 * 10 = 90 by norm_num] at this
  have h6 : 6 * ρ / Q = 90 * ρ / Q / 15 := by
    have := div_scale 6 15 ρ Q (by norm_num)
    rwa [show 6 * 15 = 90 by norm_num] at this
  have h5 : 5 * ρ / Q = 90 * ρ / Q / 18 := by
    have := div_scale 5 18 ρ Q (by norm_num)
    rwa [show 5 * 18 = 90 by norm_num] at this
  have h18 : 18 * ρ / Q = 90 * ρ / Q / 5 := by
    have := div_scale 18 5 ρ Q (by norm_num)
    rwa [show 18 * 5 = 90 by norm_num] at this
  have h2 : 2 * ρ / Q = 90 * ρ / Q / 45 := by
    have := div_scale 2 45 ρ Q (by norm_num)
    rwa [show 2 * 45 = 90 by norm_num] at this
  have hlt : 90 * ρ / Q < 90 := div_lt_of_lt 90 ρ Q (by norm_num) hQ hρ
  rw [h9, h6, h5, h18, h2]
  exact check_vas_a _ hlt

/-! ### Counting the solutions of `Q ∣ c + d j` -/

/-- at most one solution in any block of `Q` consecutive integers, when `gcd(Q, d) = 1` -/
theorem card_filter_block_le_one (Q d c a : ℕ) (hcop : Nat.Coprime Q d) :
    ((Icc (a + 1) (a + Q)).filter (fun j => Q ∣ c + d * j)).card ≤ 1 := by
  rw [card_le_one]
  have key : ∀ j j', j ∈ (Icc (a + 1) (a + Q)).filter (fun j => Q ∣ c + d * j) →
      j' ∈ (Icc (a + 1) (a + Q)).filter (fun j => Q ∣ c + d * j) → j ≤ j' → j = j' := by
    intro j j' hj hj' hle
    simp only [mem_filter, mem_Icc] at hj hj'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : Q ∣ (c + d * (j + e)) - (c + d * j) := Nat.dvd_sub hj'.2 hj.2
    have h2 : (c + d * (j + e)) - (c + d * j) = d * e := by
      rw [mul_add]
      omega
    rw [h2] at h1
    have h3 : Q ∣ e := hcop.dvd_of_dvd_mul_left h1
    have h4 : e < Q := by omega
    have h5 : e = 0 := Nat.eq_zero_of_dvd_of_lt h3 h4
    omega
  intro j hj j' hj'
  rcases le_total j j' with h | h
  · exact key j j' hj hj' h
  · exact (key j' j hj' hj h).symm

theorem card_filter_Icc_le (Q d c ρ : ℕ) (hcop : Nat.Coprime Q d) (t : ℕ) :
    ((Icc 1 (t * Q + ρ)).filter (fun j => Q ∣ c + d * j)).card
      ≤ t + ((Icc 1 ρ).filter (fun j => Q ∣ c + d * j)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hunion : Icc 1 ((t + 1) * Q + ρ)
        = Icc 1 (t * Q + ρ) ∪ Icc (t * Q + ρ + 1) (t * Q + ρ + Q) := by
      rw [add_mul, one_mul]
      ext j
      simp only [mem_Icc, mem_union]
      omega
    have hdisj : Disjoint (Icc 1 (t * Q + ρ)) (Icc (t * Q + ρ + 1) (t * Q + ρ + Q)) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [mem_Icc] at hj hj'
      omega
    rw [hunion, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    have hb := card_filter_block_le_one Q d c (t * Q + ρ) hcop
    omega

theorem card_filter_partial (Q d u n : ℕ) (hQ : 0 < Q) (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    ((Icc 1 (n % Q)).filter (fun j => Q ∣ u * n + d * j)).card
      ≤ if Q ≤ (u + d) * (n % Q) then 1 else 0 := by
  split_ifs with h
  · have hsub : (Icc 1 (n % Q)).filter (fun j => Q ∣ u * n + d * j)
        ⊆ (Icc (0 + 1) (0 + Q)).filter (fun j => Q ∣ u * n + d * j) := by
      apply filter_subset_filter
      intro j hj
      simp only [mem_Icc] at hj ⊢
      have := Nat.mod_lt n hQ
      omega
    exact (card_le_card hsub).trans (card_filter_block_le_one Q d (u * n) 0 hcop)
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro j hj hdvd
    simp only [mem_Icc] at hj
    have h' : (u + d) * (n % Q) < Q := not_le.mp h
    have h1 : u * n + d * j = Q * (u * (n / Q)) + (u * (n % Q) + d * j) := by
      have := Nat.div_add_mod n Q
      calc u * n + d * j = u * (Q * (n / Q) + n % Q) + d * j := by rw [this]
        _ = Q * (u * (n / Q)) + (u * (n % Q) + d * j) := by ring
    rw [h1] at hdvd
    have h2 : Q ∣ u * (n % Q) + d * j := (Nat.dvd_add_right (dvd_mul_right Q _)).mp hdvd
    have h3 : 0 < d * j := Nat.mul_pos hd (by omega)
    have h4 : d * j ≤ d * (n % Q) := Nat.mul_le_mul_left d hj.2
    have h5 : (u + d) * (n % Q) = u * (n % Q) + d * (n % Q) := by ring
    have h6 : u * (n % Q) + d * j < Q := by omega
    exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.mpr h6)

/-- `#{1 ≤ j ≤ n : Q ∣ u n + d j} ≤ n / Q + [Q ≤ (u + d) (n % Q)]` for `gcd(Q, d) = 1`, `d ≥ 1` -/
theorem card_filter_le_div_add (Q d u n : ℕ) (hQ : 0 < Q) (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    ((Icc 1 n).filter (fun j => Q ∣ u * n + d * j)).card
      ≤ n / Q + if Q ≤ (u + d) * (n % Q) then 1 else 0 := by
  have h1 := card_filter_Icc_le Q d (u * n) (n % Q) hcop (n / Q)
  rw [Nat.div_add_mod' n Q] at h1
  have h2 := card_filter_partial Q d u n hQ hd hcop
  split_ifs at h2 ⊢ <;> omega

/-! ### Legendre bookkeeping -/

/-- Legendre's formula with a uniform bound `b > X`. -/
theorem padicValNat_factorial_of_lt (q X b : ℕ) [hq : Fact q.Prime] (hXb : X < b) :
    padicValNat q X.factorial = ∑ i ∈ Ico 1 b, X / q ^ i := by
  apply padicValNat_factorial
  apply Nat.log_lt_of_lt_pow' (by omega)
  calc X < b := hXb
    _ < q ^ b := Nat.lt_pow_self hq.out.one_lt

theorem padicValNat_finset_prod {ι : Type*} (q : ℕ) [hq : Fact q.Prime] (S : Finset ι)
    (g : ι → ℕ) (hg : ∀ x ∈ S, g x ≠ 0) :
    padicValNat q (∏ x ∈ S, g x) = ∑ x ∈ S, padicValNat q (g x) := by
  have h := Nat.factorization_prod hg
  have h2 := congrArg (fun f => f q) h
  simp only [Finsupp.finsetSum_apply, Nat.factorization_def _ hq.out] at h2
  exact h2

/-- the `q`-adic valuation of `∏_{j=1}^{n} (u n + d j)` as a double count -/
theorem padicValNat_prod_linear (q u d n b : ℕ) [hq : Fact q.Prime] (hd : 0 < d)
    (hb : (u + d) * n < b) :
    padicValNat q (∏ j ∈ Icc 1 n, (u * n + d * j))
      = ∑ i ∈ Ico 1 b, ((Icc 1 n).filter (fun j => q ^ i ∣ u * n + d * j)).card := by
  have hne : ∀ j ∈ Icc 1 n, u * n + d * j ≠ 0 := by
    intro j hj
    simp only [mem_Icc] at hj
    have := Nat.mul_pos hd hj.1
    omega
  rw [padicValNat_finset_prod q _ _ hne]
  have hterm : ∀ j ∈ Icc 1 n, padicValNat q (u * n + d * j)
      = ((Ico 1 b).filter (fun i => q ^ i ∣ u * n + d * j)).card := by
    intro j hj
    have hpos : 0 < u * n + d * j := Nat.pos_of_ne_zero (hne j hj)
    have hlog : Nat.log q (u * n + d * j) < b := by
      apply Nat.log_lt_of_lt_pow' (by omega)
      simp only [mem_Icc] at hj
      have hdj : d * j ≤ d * n := Nat.mul_le_mul_left d hj.2
      calc u * n + d * j ≤ (u + d) * n := by rw [add_mul]; omega
        _ < b := hb
        _ < q ^ b := Nat.lt_pow_self hq.out.one_lt
    have := Nat.emultiplicity_eq_card_pow_dvd hq.out.ne_one hpos hlog
    rw [← padicValNat_eq_emultiplicity (hne j hj)] at this
    exact_mod_cast this
  rw [sum_congr rfl hterm]
  simp only [card_filter]
  rw [sum_comm]

end Bala

end

section

/-!
# `Γ(x + n) = Γ(x) ∏_{j < n} (x + j)` for real `x > 0`

Used to convert the Γ-quotients of the Formal Conjectures statements of A364175 and A364178 into
the integer forms of `notes/A364175-A364178-factorial-ratio-towers.md`:
`Γ(1 + n/2)/Γ(1 + 3n/2) = 2^n / ∏_{j=1}^{n} (n + 2j)` and
`Γ(1 + 2n/3)/Γ(1 + 5n/3) = 3^n / ∏_{j=1}^{n} (2n + 3j)`.
-/

open Finset

namespace Bala

theorem Gamma_add_nat_eq (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = Real.Gamma x * ∏ j ∈ range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have hpos : x + n ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos]
    ring

end Bala

end

section
/-
Parts of this file are taken from the benchmark file statements/lean-targets/364175_1518df7a.lean:
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changed by the authors of this repository: the definitions and the statement are copied verbatim from that file and a proof is supplied; the import lines differ.
-/

/-!
# A364175: integrality (Radcliffe) and Bala's supercongruence `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))`

Formalisation of `notes/A364175-A364178-factorial-ratio-towers.md` for A364175, parallel to
`BalaProofs/A364178.lean`.

* integer form: `a(n) = Num175 n / Den175 n` with `Num175 n = 3^n (6n)!` and
  `Den175 n = (3n)! (2n)! ∏_{j=1}^{n} (2n + 3j)` (from `Γ(1 + 2n/3)/Γ(1 + 5n/3) = 3^n / ∏ (2n + 3j)`);
* integrality (Theorem 1 of the note, Radcliffe 2026): for `3 ∣ n` the value is the Vasyunin ratio
  `(18m)!(2m)!/((9m)!(6m)!(5m)!)`; for `3 ∤ n` the count of `j ≤ n` with `q^i ∣ 2n + 3j` is
  controlled by `FloorCounting` (`q ≠ 3`), and vanishes for `q = 3`;
* the tower (Theorem 3): with `X = n p^(r-1)`,
  `B(pX) · U(3pX) U(2pX) L(pX) = 3^(pX−X) · U(6pX) · B(X)` in `ℕ`, and in `ZMod (p^(3r))`
  `U(c pX) = W^(cn)` (Lemma A), `L(pX) = 3^(pX−X) W^n` (Lemma B).
-/

open Finset

namespace Bala

/-- the numerator `3^n (6n)!` -/
def Num175 (n : ℕ) : ℕ := 3 ^ n * (6 * n).factorial

/-- the denominator `(3n)! (2n)! ∏_{j=1}^{n} (2n + 3j)` -/
def Den175 (n : ℕ) : ℕ := (3 * n).factorial * (2 * n).factorial * ∏ j ∈ Icc 1 n, (2 * n + 3 * j)

/-- the linear-form product over the units, `L(pX) = ∏_{j < pX, p ∤ j} (2pX + 3j)` -/
def L175 (p X : ℕ) : ℕ :=
  ∏ j ∈ (range (p * X)).filter (fun j => ¬ p ∣ j), (2 * (p * X) + 3 * j)

theorem prod_linear175_pos (n : ℕ) : 0 < ∏ j ∈ Icc 1 n, (2 * n + 3 * j) := by
  apply prod_pos
  intro j hj
  simp only [mem_Icc] at hj
  omega

theorem Den175_pos (n : ℕ) : 0 < Den175 n := by
  unfold Den175
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (prod_linear175_pos n)

theorem Num175_pos (n : ℕ) : 0 < Num175 n := by
  unfold Num175
  positivity

/-! ### Integrality (Theorem 1 of the note) -/

/-- the Vasyunin ratio `(18m)!(2m)!/((9m)!(6m)!(5m)!)` is an integer -/
theorem vasyunin_a_dvd (m : ℕ) :
    (9 * m).factorial * (6 * m).factorial * (5 * m).factorial
      ∣ (18 * m).factorial * (2 * m).factorial := by
  have hD : (9 * m).factorial * (6 * m).factorial * (5 * m).factorial ≠ 0 := by positivity
  have hN : (18 * m).factorial * (2 * m).factorial ≠ 0 := by positivity
  rw [← Nat.factorization_prime_le_iff_dvd hD hN]
  intro q hq
  have := Fact.mk hq
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  have hL : padicValNat q ((9 * m).factorial * (6 * m).factorial * (5 * m).factorial)
      = padicValNat q (9 * m).factorial + padicValNat q (6 * m).factorial
        + padicValNat q (5 * m).factorial := by
    rw [padicValNat.mul, padicValNat.mul] <;> positivity
  have hR : padicValNat q ((18 * m).factorial * (2 * m).factorial)
      = padicValNat q (18 * m).factorial + padicValNat q (2 * m).factorial := by
    rw [padicValNat.mul] <;> positivity
  rw [hL, hR]
  set b := 18 * m + 1 with hb
  rw [padicValNat_factorial_of_lt q (9 * m) b (by omega),
    padicValNat_factorial_of_lt q (6 * m) b (by omega),
    padicValNat_factorial_of_lt q (5 * m) b (by omega),
    padicValNat_factorial_of_lt q (18 * m) b (by omega),
    padicValNat_factorial_of_lt q (2 * m) b (by omega)]
  have key : ∀ i ∈ Ico 1 b, 9 * m / q ^ i + 6 * m / q ^ i + 5 * m / q ^ i
      ≤ 18 * m / q ^ i + 2 * m / q ^ i := by
    intro i _
    have hQ : 0 < q ^ i := pow_pos hq.pos i
    have hρ : m % q ^ i < q ^ i := Nat.mod_lt m hQ
    have h9 := mul_div_decompose 9 m (q ^ i) hQ
    have h6 := mul_div_decompose 6 m (q ^ i) hQ
    have h5 := mul_div_decompose 5 m (q ^ i) hQ
    have h18 := mul_div_decompose 18 m (q ^ i) hQ
    have h2 := mul_div_decompose 2 m (q ^ i) hQ
    have hfl := floor_ineq_vas_a (q ^ i) (m % q ^ i) hQ hρ
    omega
  have h := sum_le_sum key
  simp only [sum_add_distrib] at h
  omega

/-- `3 ∣ n`, `n = 3m`: `Den175 (3m) · (2m)! = 3^(3m) (9m)!(6m)!(5m)!`,
`Num175 (3m) · (2m)! = 3^(3m) (18m)!(2m)!` -/
theorem den_dvd_num175_three (m : ℕ) : Den175 (3 * m) ∣ Num175 (3 * m) := by
  have hprod : ∏ j ∈ Icc 1 (3 * m), (2 * (3 * m) + 3 * j)
      = 3 ^ (3 * m) * ∏ j ∈ Icc 1 (3 * m), (2 * m + j) := by
    have h : ∀ j ∈ Icc 1 (3 * m), 2 * (3 * m) + 3 * j = 3 * (2 * m + j) := by
      intro j _
      ring
    rw [prod_congr rfl h, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hfac : (2 * m).factorial * ∏ j ∈ Icc 1 (3 * m), (2 * m + j) = (5 * m).factorial := by
    rw [prod_Icc_one_eq_prod_range]
    have h := Nat.factorial_mul_ascFactorial (2 * m) (3 * m)
    rw [Nat.ascFactorial_eq_prod_range] at h
    rw [show 5 * m = 2 * m + 3 * m by ring, ← h]
    congr 1
    apply prod_congr rfl
    intro i _
    ring
  have hvas := vasyunin_a_dvd m
  have hmpos : 0 < (2 * m).factorial := Nat.factorial_pos _
  apply Nat.dvd_of_mul_dvd_mul_right hmpos
  have e1 : Den175 (3 * m) * (2 * m).factorial
      = 3 ^ (3 * m) * ((9 * m).factorial * (6 * m).factorial * (5 * m).factorial) := by
    unfold Den175
    rw [hprod, show 3 * (3 * m) = 9 * m by ring, show 2 * (3 * m) = 6 * m by ring, ← hfac]
    ring
  have e2 : Num175 (3 * m) * (2 * m).factorial
      = 3 ^ (3 * m) * ((18 * m).factorial * (2 * m).factorial) := by
    unfold Num175
    rw [show 6 * (3 * m) = 18 * m by ring]
    ring
  rw [e1, e2]
  exact mul_dvd_mul_left _ hvas

/-- the termwise Legendre inequality for `3 ∤ n` -/
theorem termwise_a (q i n : ℕ) (hq : q.Prime) (hi : 1 ≤ i) (hn : ¬ 3 ∣ n) :
    3 * n / q ^ i + 2 * n / q ^ i + ((Icc 1 n).filter (fun j => q ^ i ∣ 2 * n + 3 * j)).card
      ≤ 6 * n / q ^ i := by
  have hQ : 0 < q ^ i := pow_pos hq.pos i
  have hρ : n % q ^ i < q ^ i := Nat.mod_lt n hQ
  have h3 := mul_div_decompose 3 n (q ^ i) hQ
  have h2 := mul_div_decompose 2 n (q ^ i) hQ
  have h6 := mul_div_decompose 6 n (q ^ i) hQ
  have hfl := floor_ineq_a (q ^ i) (n % q ^ i) hQ hρ
  have hcount : ((Icc 1 n).filter (fun j => q ^ i ∣ 2 * n + 3 * j)).card
      ≤ n / q ^ i + if q ^ i ≤ 5 * (n % q ^ i) then 1 else 0 := by
    by_cases hq3 : q = 3
    · subst hq3
      have hempty : (Icc 1 n).filter (fun j => 3 ^ i ∣ 2 * n + 3 * j) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j _ hdvd
        have h2 : 3 ∣ 3 ^ i := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 2 * n + 3 * j := h2.trans hdvd
        omega
      rw [hempty, card_empty]
      exact Nat.zero_le _
    · have hcop : Nat.Coprime (q ^ i) 3 :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes hq Nat.prime_three).mpr hq3)
      have h := card_filter_le_div_add (q ^ i) 3 2 n hQ (by norm_num) hcop
      simp only [Nat.reduceAdd] at h
      exact h
  split_ifs at hfl hcount with hc <;> omega

theorem den_dvd_num175_coprime (n : ℕ) (hn : ¬ 3 ∣ n) : Den175 n ∣ Num175 n := by
  have hden : Den175 n ≠ 0 := (Den175_pos n).ne'
  have hnum : Num175 n ≠ 0 := (Num175_pos n).ne'
  rw [← Nat.factorization_prime_le_iff_dvd hden hnum]
  intro q hq
  have := Fact.mk hq
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  have hprod := (prod_linear175_pos n).ne'
  have hv_den : padicValNat q (Den175 n)
      = padicValNat q (3 * n).factorial + padicValNat q (2 * n).factorial
        + padicValNat q (∏ j ∈ Icc 1 n, (2 * n + 3 * j)) := by
    unfold Den175
    rw [padicValNat.mul _ hprod, padicValNat.mul] <;> positivity
  have hv_num : padicValNat q (Num175 n)
      = padicValNat q (3 ^ n) + padicValNat q (6 * n).factorial := by
    unfold Num175
    rw [padicValNat.mul] <;> positivity
  rw [hv_den, hv_num]
  set b := 6 * n + 1 with hb
  rw [padicValNat_factorial_of_lt q (3 * n) b (by omega),
    padicValNat_factorial_of_lt q (2 * n) b (by omega),
    padicValNat_factorial_of_lt q (6 * n) b (by omega)]
  have hprodv := padicValNat_prod_linear q 2 3 n b (by norm_num) (by linarith)
  rw [hprodv]
  have key : ∀ i ∈ Ico 1 b, 3 * n / q ^ i + 2 * n / q ^ i
      + ((Icc 1 n).filter (fun j => q ^ i ∣ 2 * n + 3 * j)).card ≤ 6 * n / q ^ i := by
    intro i hi
    simp only [mem_Ico] at hi
    exact termwise_a q i n hq hi.1 hn
  have h := sum_le_sum key
  simp only [sum_add_distrib] at h
  omega

/-- **Theorem 1 of the note** (Radcliffe): A364175 is an integer sequence. -/
theorem den_dvd_num175 (n : ℕ) : Den175 n ∣ Num175 n := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    exact den_dvd_num175_three m
  · exact den_dvd_num175_coprime n h3

/-- the integer value `B175 n = Num175 n / Den175 n` -/
def B175 (n : ℕ) : ℕ := Num175 n / Den175 n

theorem B175_mul_den (n : ℕ) : B175 n * Den175 n = Num175 n :=
  Nat.div_mul_cancel (den_dvd_num175 n)

/-! ### The tower: the exact identity in `ℕ` -/

/-- `B(pX) · U(3pX) U(2pX) L(pX) = 3^(pX−X) · U(6pX) · B(X)` -/
theorem key_identity175 (p X : ℕ) (hp : 0 < p) :
    B175 (p * X) * (U p (3 * (p * X)) * U p (2 * (p * X)) * L175 p X)
      = 3 ^ (p * X - X) * U p (6 * (p * X)) * B175 X := by
  have hXY : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hY : 3 ^ (p * X) = 3 ^ (p * X - X) * 3 ^ X := by
    rw [← pow_add, Nat.sub_add_cancel hXY]
  have hf : ∀ c : ℕ, (c * (p * X)).factorial
      = p ^ (c * X) * (c * X).factorial * U p (c * (p * X)) := by
    intro c
    have h := factorial_mul_eq p (c * X) hp
    rwa [show p * (c * X) = c * (p * X) by ring] at h
  have hL := prod_linear_split p X 2 3 hp
  have hNumY : Num175 (p * X)
      = 3 ^ (p * X - X) * p ^ (6 * X) * U p (6 * (p * X)) * Num175 X := by
    unfold Num175
    rw [hf 6, hY]
    ring
  have hDenY : Den175 (p * X)
      = p ^ (6 * X) * Den175 X * (U p (3 * (p * X)) * U p (2 * (p * X)) * L175 p X) := by
    unfold Den175 L175
    rw [hf 3, hf 2, hL]
    ring
  have hpos : 0 < p ^ (6 * X) * Den175 X := Nat.mul_pos (pow_pos hp _) (Den175_pos X)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (6 * X) * Den175 X
        * (B175 (p * X) * (U p (3 * (p * X)) * U p (2 * (p * X)) * L175 p X))
      = B175 (p * X) * (p ^ (6 * X) * Den175 X
          * (U p (3 * (p * X)) * U p (2 * (p * X)) * L175 p X)) := by ring
    _ = B175 (p * X) * Den175 (p * X) := by rw [hDenY]
    _ = Num175 (p * X) := B175_mul_den (p * X)
    _ = 3 ^ (p * X - X) * p ^ (6 * X) * U p (6 * (p * X)) * Num175 X := hNumY
    _ = 3 ^ (p * X - X) * p ^ (6 * X) * U p (6 * (p * X)) * (B175 X * Den175 X) := by
        rw [B175_mul_den X]
    _ = p ^ (6 * X) * Den175 X * (3 ^ (p * X - X) * U p (6 * (p * X)) * B175 X) := by ring

/-! ### The tower in `ZMod (p^(3r))` -/

theorem B175_congr (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    B175 (n * p ^ r) ≡ B175 (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set X := n * p ^ (r - 1) with hX
  have hpr : p ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hY : n * p ^ r = p * X := by
    rw [hX, hpr]
    ring
  rw [hY, ← ZMod.natCast_eq_natCast_iff]
  have key := key_identity175 p X hp.pos
  have hcast := congrArg (fun k : ℕ => (k : ZMod (p ^ (3 * r)))) key
  push_cast at hcast
  set W : ZMod (p ^ (3 * r)) :=
    ∏ v ∈ (range (p ^ r)).filter (fun v => ¬ p ∣ v), (v : ZMod (p ^ (3 * r))) with hW
  have hU : ∀ c : ℕ, ((U p (c * (p * X)) : ℕ) : ZMod (p ^ (3 * r))) = W ^ (c * n) := by
    intro c
    unfold U
    push_cast
    have h := prod_units_eq_pow p r (c * n) hp hp5 hr
    rw [show c * n * p ^ r = c * (p * X) by rw [hX, hpr]; ring] at h
    exact h
  have hU1 : ((U p (p * X) : ℕ) : ZMod (p ^ (3 * r))) = W ^ n := by
    have h := hU 1
    rwa [one_mul, one_mul] at h
  have h3unit : IsUnit (3 : ZMod (p ^ (3 * r))) := by
    have hcop : Nat.Coprime 3 (p ^ (3 * r)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have := (ZMod.isUnit_iff_coprime 3 (p ^ (3 * r))).mpr hcop
    simpa using this
  have hL : ((L175 p X : ℕ) : ZMod (p ^ (3 * r))) = 3 ^ (p * X - X) * W ^ n := by
    unfold L175
    push_cast
    have h := prod_units_linear p r n hp hp5 hr 3 (2 * (n : ZMod (p ^ (3 * r)))) h3unit
    rw [show n * p ^ r = p * X by rw [hX, hpr]; ring] at h
    have hpX : (p : ZMod (p ^ (3 * r))) * (X : ZMod (p ^ (3 * r)))
        = (n : ZMod (p ^ (3 * r))) * (p : ZMod (p ^ (3 * r))) ^ r := by
      have h' : ((p * X : ℕ) : ZMod (p ^ (3 * r))) = ((n * p ^ r : ℕ) : ZMod (p ^ (3 * r))) := by
        rw [hY]
      push_cast at h'
      exact h'
    have e : ∀ j ∈ (range (p * X)).filter (fun j => ¬ p ∣ j),
        (2 * ((p : ZMod (p ^ (3 * r))) * (X : ZMod (p ^ (3 * r)))) + 3 * (j : ZMod (p ^ (3 * r))))
          = 3 * (j : ZMod (p ^ (3 * r)))
            + 2 * (n : ZMod (p ^ (3 * r))) * (p : ZMod (p ^ (3 * r))) ^ r := by
      intro j _
      linear_combination 2 * hpX
    rw [prod_congr rfl e, h, prod_mul_distrib, prod_const, card_filter_not_dvd_range_mul p X hp.pos]
    congr 1
    have h1 := hU1
    unfold U at h1
    push_cast at h1
    exact h1
  rw [hU 3, hU 2, hU 6, hL] at hcast
  have hunit : IsUnit ((3 : ZMod (p ^ (3 * r))) ^ (p * X - X) * W ^ (6 * n)) :=
    (h3unit.pow _).mul ((isUnit_W p r hp).pow _)
  apply hunit.mul_right_cancel
  calc (B175 (p * X) : ZMod (p ^ (3 * r))) * (3 ^ (p * X - X) * W ^ (6 * n))
      = (B175 (p * X) : ZMod (p ^ (3 * r)))
          * (W ^ (3 * n) * W ^ (2 * n) * (3 ^ (p * X - X) * W ^ n)) := by ring
    _ = 3 ^ (p * X - X) * W ^ (6 * n) * (B175 X : ZMod (p ^ (3 * r))) := hcast
    _ = (B175 X : ZMod (p ^ (3 * r))) * (3 ^ (p * X - X) * W ^ (6 * n)) := by ring

end Bala

/-! ### The benchmark statement (`lean-targets/364175_1518df7a.lean`) -/

open Real

/--
A364175: $a(n) = \frac{(6n)! (2n/3)!}{(3n)! (2n)! (5n/3)!}$.
The fractional factorial $x!$ is defined as $\Gamma(x+1)$.
This sequence is only conjecturally an integer sequence. We round the real-valued result to obtain a natural number.
-/
noncomputable def a (n : ℕ) : ℕ :=
  let n_r : ℝ := n.cast
  let val_R : ℝ :=
    (Real.Gamma (6 * n_r + 1) * Real.Gamma (2 / 3 * n_r + 1)) /
    (Real.Gamma (3 * n_r + 1) * Real.Gamma (2 * n_r + 1) * Real.Gamma (5 / 3 * n_r + 1))
  (round val_R).toNat

namespace Bala

/-- the Γ-quotient of the benchmark equals the integer form -/
theorem val_eq175 (n : ℕ) :
    (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (2 / 3 * (n : ℝ) + 1)) /
      (Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1)
        * Real.Gamma (5 / 3 * (n : ℝ) + 1))
      = (Num175 n : ℝ) / (Den175 n : ℝ) := by
  have h6 : Real.Gamma (6 * (n : ℝ) + 1) = ((6 * n).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (6 * n)
    push_cast at h
    exact h
  have h3 : Real.Gamma (3 * (n : ℝ) + 1) = ((3 * n).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (3 * n)
    push_cast at h
    exact h
  have h2 : Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (2 * n)
    push_cast at h
    exact h
  have hx : (0 : ℝ) < 2 / 3 * (n : ℝ) + 1 := by positivity
  have hthird : Real.Gamma (5 / 3 * (n : ℝ) + 1)
      = Real.Gamma (2 / 3 * (n : ℝ) + 1) * ∏ j ∈ range n, (2 / 3 * (n : ℝ) + 1 + j) := by
    rw [← Gamma_add_nat_eq _ hx n]
    congr 1
    ring
  have hP : ∏ j ∈ range n, (2 / 3 * (n : ℝ) + 1 + j)
      = ((∏ j ∈ Icc 1 n, (2 * n + 3 * j) : ℕ) : ℝ) / 3 ^ n := by
    push_cast
    rw [prod_Icc_one_eq_prod_range]
    have h3n : (3 : ℝ) ^ n = ∏ _j ∈ range n, (3 : ℝ) := by
      rw [prod_const, card_range]
    rw [h3n, ← prod_div_distrib]
    apply prod_congr rfl
    intro j _
    push_cast
    ring
  rw [h6, h3, h2, hthird, hP]
  unfold Num175 Den175
  push_cast
  have hG : Real.Gamma (2 / 3 * (n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hPne : (∏ j ∈ Icc 1 n, (2 * (n : ℝ) + 3 * (j : ℝ))) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro j hj
    simp only [mem_Icc] at hj
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    positivity
  have hf6 : ((6 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf3 : ((3 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- the benchmark's `a n` is the integer `Num175 n / Den175 n` -/
theorem a_eq_B175 (n : ℕ) : a n = B175 n := by
  have hdvd := den_dvd_num175 n
  have hden : (Den175 n : ℝ) ≠ 0 := by exact_mod_cast (Den175_pos n).ne'
  unfold a B175
  dsimp only
  rw [val_eq175 n, ← Nat.cast_div hdvd hden, round_natCast, Int.toNat_natCast]

end Bala

open Bala in
open Bala in
/--
Conjecture: the supercongruences $a(n p^r) \equiv a(n p^{r-1}) \pmod{p^{3r}}$
hold for all primes $p \ge 5$ and all positive integers $n$ and $r$.
Note: The expression $r-1$ is a natural number subtraction, which is safe since $r$ is positive.
-/
theorem oeis_364175_conjecture_0 (p n r : ℕ) (hp : p.Prime) (h_prime_ge_five : 5 ≤ p)
  (hn : 0 < n) (hr : 0 < r) :
  a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  rw [a_eq_B175, a_eq_B175]
  exact B175_congr p n r hp h_prime_ge_five hr

end

theorem OMA.solution : type_of% @OMA.S_oeis_a364175.main := by
  have ha : ∀ n, OMA.S_oeis_a364175.a n = a n := fun n => rfl
  refine ⟨fun n => ?_, fun p n r hp h5 hn hr => ?_⟩
  · have hdvd := Bala.den_dvd_num175 n
    have hden : (Bala.Den175 n : ℝ) ≠ 0 := by exact_mod_cast (Bala.Den175_pos n).ne'
    rw [ha, Bala.a_eq_B175]
    unfold OMA.S_oeis_a364175.G Bala.B175
    rw [Bala.val_eq175 n, Nat.cast_div hdvd hden]
  · rw [ha, ha]
    exact oeis_364175_conjecture_0 p n r hp h5 hn hr
