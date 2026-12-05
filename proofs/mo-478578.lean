import OMAStatements.S_mo_478578
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Proof of `OMA.S_mo_478578.main`

We prove `restrictedSum p a b c % 2 = parityFormula p a b c % 2` for every odd prime `p`
and integers `a, b, c`:
1. If `p ∣ a ∧ p ∣ b ∧ p ∣ c`, both sides vanish.
2. Otherwise, we split the unrestricted sum over `1 ≤ j < k < p` into `restrictedSum` plus
   the excluded sum over pairs with `p ∣ form a b c j k`.
3. In `ZMod 2`, the unrestricted sum simplifies by induction on `m = p / 2` to
   `a * m^2 + b * (m.choose 2)`.
4. Partitioning the excluded pairs by `r ≡ j * k⁻¹ (mod p)` (`r ∈ slopes p a b c`) and
   further by parities `(j % 2, k % 2) = (e, f)` puts each non-trivial parity bucket in
   explicit bijection with the integer interval counted by `parityCount p r e f`.
-/

namespace Proof478578

open Finset

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero n)

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private lemma zmod2_sum_j_step (m : ℕ) :
    (∑ j ∈ Ico 1 (2 * m + 1), (j : ZMod 2)) = (m : ZMod 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * m + 1 ≤ 2 * (m + 1) + 1 := by omega
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * m + 1) h1, ih]
    have h2 : Ico (2 * m + 1) (2 * (m + 1) + 1) = {2 * m + 1, 2 * m + 2} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [h2, sum_pair (by omega)]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := zmod2_two_eq_zero
    simp [htwo]

private lemma unrestricted_a (m : ℕ) :
    (∑ k ∈ Ico 1 (2 * m + 1), ∑ j ∈ Ico 1 k, (j : ZMod 2)) = (m : ZMod 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * m + 1 ≤ 2 * (m + 1) + 1 := by omega
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * m + 1) h1, ih]
    have h2 : Ico (2 * m + 1) (2 * (m + 1) + 1) = {2 * m + 1, 2 * m + 2} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [h2, sum_pair (by omega)]
    have h1_sum : (∑ j ∈ Ico 1 (2 * m + 1), (j : ZMod 2)) = (m : ZMod 2) := zmod2_sum_j_step m
    have h2_sum : (∑ j ∈ Ico 1 (2 * m + 2), (j : ZMod 2)) = (m : ZMod 2) + 1 := by
      rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * m + 1) (by omega : 2 * m + 1 ≤ 2 * m + 2)]
      rw [h1_sum]
      have hsing : Ico (2 * m + 1) (2 * m + 2) = {2 * m + 1} := by
        ext x; simp only [mem_Ico, mem_singleton]; omega
      rw [hsing, sum_singleton]
      push_cast
      simp [zmod2_two_eq_zero]
    rw [h1_sum, h2_sum]
    push_cast
    calc
      (m : ZMod 2) ^ 2 + ((m : ZMod 2) + ((m : ZMod 2) + 1))
        = (m : ZMod 2) ^ 2 + (2 : ZMod 2) * (m : ZMod 2) + 1 := by ring
      _ = ((m : ZMod 2) + 1) ^ 2 := by ring

private lemma unrestricted_c (m : ℕ) :
    (∑ k ∈ Ico 1 (2 * m + 1), ∑ _j ∈ Ico 1 k, (k : ZMod 2)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * m + 1 ≤ 2 * (m + 1) + 1 := by omega
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * m + 1) h1, ih, zero_add]
    have h2 : Ico (2 * m + 1) (2 * (m + 1) + 1) = {2 * m + 1, 2 * m + 2} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [h2, sum_pair (by omega)]
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hsub2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub1, hsub2]
    push_cast
    simp [zmod2_two_eq_zero]

private lemma unrestricted_b (m : ℕ) :
    (∑ k ∈ Ico 1 (2 * m + 1), ∑ j ∈ Ico 1 k, (j : ZMod 2) * (k : ZMod 2)) =
      ((m.choose 2 : ℕ) : ZMod 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * m + 1 ≤ 2 * (m + 1) + 1 := by omega
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * m + 1) h1, ih]
    have h2 : Ico (2 * m + 1) (2 * (m + 1) + 1) = {2 * m + 1, 2 * m + 2} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [h2, sum_pair (by omega)]
    have hk1 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; simp [zmod2_two_eq_zero]
    have hk2 : ((2 * m + 2 : ℕ) : ZMod 2) = 0 := by
      push_cast; simp [zmod2_two_eq_zero]
    simp only [hk1, hk2, mul_one, mul_zero, sum_const_zero, add_zero]
    rw [zmod2_sum_j_step m]
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    push_cast
    rfl

private lemma unrestricted_sum_zmod2 {p : ℕ} (hp_odd : Odd p) (a b c : ℤ) :
    ((∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, OMA.S_mo_478578.form a b c j k : ℤ) : ZMod 2) =
      ((a * ((p / 2 : ℕ) : ℤ) ^ 2 + b * (((p / 2).choose 2 : ℕ) : ℤ) : ℤ) : ZMod 2) := by
  have hp_eq : 2 * (p / 2) + 1 = p := by
    have hmod := Nat.odd_iff.mp hp_odd
    omega
  conv_lhs => rw [← hp_eq]
  set m := p / 2
  push_cast
  simp only [OMA.S_mo_478578.form]
  push_cast
  have h1 : (∑ k ∈ Ico 1 (2 * m + 1), ∑ j ∈ Ico 1 k,
      ((a : ZMod 2) * (j : ZMod 2) ^ 2 + (b : ZMod 2) * (j : ZMod 2) * (k : ZMod 2) +
        (c : ZMod 2) * (k : ZMod 2) ^ 2)) =
      (a : ZMod 2) * (∑ k ∈ Ico 1 (2 * m + 1), ∑ j ∈ Ico 1 k, (j : ZMod 2)) +
      (b : ZMod 2) * (∑ k ∈ Ico 1 (2 * m + 1), ∑ j ∈ Ico 1 k, (j : ZMod 2) * (k : ZMod 2)) +
      (c : ZMod 2) * (∑ k ∈ Ico 1 (2 * m + 1), ∑ _j ∈ Ico 1 k, (k : ZMod 2)) := by
    simp only [sum_add_distrib, mul_sum]
    congr 1
    · congr 1
      · refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        rw [zmod2_sq]
      · refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        ring
    · refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rw [zmod2_sq]
  rw [h1, unrestricted_a, unrestricted_b, unrestricted_c, mul_zero, add_zero]

private lemma ediv_interval_card (L U d : ℤ) (hd : 0 < d) (hLU : L ≤ U) :
    ((Finset.range (U / d - L / d).toNat).card : ℤ) = U / d - L / d := by
  have hdiv : L / d ≤ U / d := Int.ediv_le_ediv hd hLU
  rw [Finset.card_range, Int.toNat_of_nonneg (sub_nonneg.mpr hdiv)]

private lemma mem_range_ediv_iff (L U d : ℤ) (n : ℕ) (hd : 0 < d) :
    n ∈ Finset.range (U / d - L / d).toNat ↔
      L < d * (L / d + 1 + (n : ℤ)) ∧ d * (L / d + 1 + (n : ℤ)) ≤ U := by
  rw [Finset.mem_range, Int.lt_toNat]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · rw [mul_comm d _, ← Int.ediv_lt_iff_lt_mul hd]
      omega
    · rw [mul_comm d _, ← Int.le_ediv_iff_mul_le hd]
      omega
  · rintro ⟨_, h2⟩
    rw [mul_comm d _, ← Int.le_ediv_iff_mul_le hd] at h2
    omega

private def upperPairs (p : ℕ) : Finset (ℕ × ℕ) :=
  (Ico 1 p ×ˢ Ico 1 p).filter (fun x => x.2 < x.1)

private lemma mem_upperPairs {p k j : ℕ} :
    (k, j) ∈ upperPairs p ↔ 1 ≤ j ∧ j < k ∧ k < p := by
  simp only [upperPairs, mem_filter, mem_product, mem_Ico]
  omega

private lemma sum_upperPairs {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ upperPairs p, f x.1 x.2) = ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, f k j := by
  rw [upperPairs, sum_filter, sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter]
  congr 1
  ext j
  rw [mem_Ico] at hk
  simp only [mem_filter, mem_Ico]
  omega

private lemma parityBucket_card {p r e f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : e < 2) (hf : f < 2) :
    (((upperPairs p).filter
      (fun x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ) ∧
        x.2 % 2 = e ∧ x.1 % 2 = f)).card : ℤ) =
      OMA.S_mo_478578.parityCount p r e f := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hd_pos : (0 : ℤ) < 2 * (p : ℤ) := by omega
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  let S := ((upperPairs p).filter
    (fun x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ) ∧
      x.2 % 2 = e ∧ x.1 % 2 = f))
  have hS_eq : (S.card : ℤ) = ∑ k ∈ (Ico 1 p).filter (fun k => k % 2 = f),
      (((Ico 1 k).filter (fun j => j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ))).card : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [S, sum_filter, Nat.cast_one]
    rw [sum_upperPairs p (fun k j =>
      if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) ∧ j % 2 = e ∧ k % 2 = f then (1 : ℤ) else 0)]
    refine sum_congr rfl fun k _ => ?_
    by_cases hkf : k % 2 = f
    · simp only [hkf, ↓reduceIte, and_true, card_eq_sum_ones, Nat.cast_sum, sum_filter,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine sum_congr rfl fun j _ => ?_
      simp [and_comm]
    · simp [hkf]
  rw [hS_eq]
  have h_reidx : (∑ k ∈ (Ico 1 p).filter (fun k => k % 2 = f),
      (((Ico 1 k).filter (fun j => j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ))).card : ℤ)) =
      ∑ i ∈ range (p / 2),
        (((Ico 1 (2 * i + (2 - f))).filter
          (fun j => j % 2 = e ∧ (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * ((2 * i + (2 - f) : ℕ) : ℤ))).card : ℤ) := by
    symm
    refine sum_nbij' (fun i => 2 * i + (2 - f)) (fun k => (k - (2 - f)) / 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_filter, mem_Ico] at hk
      rw [mem_range]
      omega
    · intro i _; omega
    · intro k hk
      rw [mem_filter, mem_Ico] at hk
      omega
    · intro i _; rfl
  rw [h_reidx]
  simp only [OMA.S_mo_478578.parityCount, OMA.S_mo_478578.floorSum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let k : ℕ := 2 * i + (2 - f)
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  let offset : ℤ := (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ))
  let j₀ : ℤ := (r : ℤ) * (k : ℤ) + offset
  let L : ℤ := j₀ - (k : ℤ)
  let U : ℤ := j₀ - 1
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hL_eq : L = 2 * ((r : ℤ) - 1) * (i : ℤ) +
      (((r : ℤ) - 1) * (2 - (f : ℤ)) + (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ))) := by
    dsimp [L, j₀, k, offset]
    have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
    rw [hf_cast]
    ring
  have hU_eq : U = 2 * (r : ℤ) * (i : ℤ) +
      ((r : ℤ) * (2 - (f : ℤ)) + (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ)) - 1) := by
    dsimp [U, j₀, k, offset]
    have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
    rw [hf_cast]
    ring
  rw [← hU_eq, ← hL_eq, ← ediv_interval_card L U (2 * (p : ℤ)) hd_pos hLU]
  congr 1
  let tOf : ℕ → ℤ := fun n => L / (2 * (p : ℤ)) + 1 + (n : ℤ)
  refine card_nbij'
      (fun j => (((e : ℤ) - (r : ℤ) * (f : ℤ) - ((j : ℤ) - (r : ℤ) * (k : ℤ)) / (p : ℤ)) / 2 -
        L / (2 * (p : ℤ)) - 1).toNat)
      (fun n => (j₀ - 2 * (p : ℤ) * tOf n).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_coe, mem_filter, mem_Ico] at hj
    dsimp only
    rcases hj with ⟨⟨hj1, hjk⟩, hje, q, hq⟩
    have hq_div : ((j : ℤ) - (r : ℤ) * (k : ℤ)) / (p : ℤ) = q := by
      rw [hq, mul_comm, Int.mul_ediv_cancel _ hp_pos.ne']
    rw [hq_div]
    have hk_mod2 : (k : ℤ) % 2 = (f : ℤ) := by dsimp [k]; omega
    have hj_mod2 : (j : ℤ) % 2 = (e : ℤ) := by omega
    have hp_mod2' : (p : ℤ) % 2 = 1 := by omega
    have h_even : 2 ∣ ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℤ, (j : ℤ) - (e : ℤ) = 2 * u₁ := ⟨((j : ℤ) - (e : ℤ)) / 2, by omega⟩
      obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℤ, (k : ℤ) - (f : ℤ) = 2 * u₂ := ⟨((k : ℤ) - (f : ℤ)) / 2, by omega⟩
      obtain ⟨u₃, hu₃⟩ : ∃ u₃ : ℤ, (p : ℤ) - 1 = 2 * u₃ := ⟨((p : ℤ) - 1) / 2, by omega⟩
      refine ⟨-u₁ + (r : ℤ) * u₂ + u₃ * q, ?_⟩
      calc
        (e : ℤ) - (r : ℤ) * (f : ℤ) - q
          = ((j : ℤ) - (r : ℤ) * (k : ℤ)) - q - ((j : ℤ) - (e : ℤ)) +
              (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by ring
        _ = ((p : ℤ) - 1) * q - ((j : ℤ) - (e : ℤ)) + (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by
              rw [hq]; ring
        _ = 2 * (-u₁ + (r : ℤ) * u₂ + u₃ * q) := by rw [hu₁, hu₂, hu₃]; ring
    let t : ℤ := ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) / 2
    have h2t : 2 * t = (e : ℤ) - (r : ℤ) * (f : ℤ) - q := Int.mul_ediv_cancel' h_even
    have h2pt : 2 * (p : ℤ) * t = offset - (p : ℤ) * q := by
      calc
        2 * (p : ℤ) * t = (p : ℤ) * (2 * t) := by ring
        _ = (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by rw [h2t]
        _ = offset - (p : ℤ) * q := by dsimp [offset]; ring
    have hj_int : (j : ℤ) = (r : ℤ) * (k : ℤ) + (p : ℤ) * q := by
      change (j : ℤ) - (r : ℤ) * (k : ℤ) = (p : ℤ) * q at hq
      omega
    have hjk' : (j : ℤ) < (k : ℤ) := by dsimp [k]; omega
    have hL_lt : L < 2 * (p : ℤ) * t := by dsimp [L, j₀]; rw [h2pt]; omega
    have hU_le : 2 * (p : ℤ) * t ≤ U := by dsimp [U, j₀]; rw [h2pt]; omega
    have hL_div : L / (2 * (p : ℤ)) < t := by
      rw [Int.ediv_lt_iff_lt_mul hd_pos, mul_comm t _]
      exact hL_lt
    have ht_nonneg : 0 ≤ t - L / (2 * (p : ℤ)) - 1 := by omega
    have hn_eq : tOf ((t - L / (2 * (p : ℤ)) - 1).toNat) = t := by
      dsimp [tOf]
      rw [Int.toNat_of_nonneg ht_nonneg]
      ring
    change (t - L / (2 * (p : ℤ)) - 1).toNat ∈ Finset.range (U / (2 * (p : ℤ)) - L / (2 * (p : ℤ))).toNat
    rw [mem_range_ediv_iff L U (2 * (p : ℤ)) _ hd_pos]
    change L < 2 * (p : ℤ) * tOf _ ∧ 2 * (p : ℤ) * tOf _ ≤ U
    rw [hn_eq]
    exact ⟨hL_lt, hU_le⟩
  · intro n hn
    rw [mem_coe, mem_range_ediv_iff L U (2 * (p : ℤ)) n hd_pos] at hn
    change L < 2 * (p : ℤ) * tOf n ∧ 2 * (p : ℤ) * tOf n ≤ U at hn
    rw [mem_coe, mem_filter, mem_Ico]
    dsimp only
    have ht1 : 1 ≤ j₀ - 2 * (p : ℤ) * tOf n := by
      have hle := hn.2
      dsimp [U] at hle
      omega
    have htk : j₀ - 2 * (p : ℤ) * tOf n < (k : ℤ) := by
      have hlt := hn.1
      dsimp [L] at hlt
      omega
    have hval : ((j₀ - 2 * (p : ℤ) * tOf n).toNat : ℤ) = j₀ - 2 * (p : ℤ) * tOf n :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨⟨by omega, by dsimp [k] at htk; omega⟩, ?_, ?_⟩
    · have hk_mod2 : (k : ℤ) % 2 = (f : ℤ) := by dsimp [k]; omega
      have hp_mod2' : (p : ℤ) % 2 = 1 := by omega
      obtain ⟨u, hu⟩ : ∃ u : ℤ, (k : ℤ) - (f : ℤ) = 2 * u := ⟨((k : ℤ) - (f : ℤ)) / 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v : ℤ, (p : ℤ) - 1 = 2 * v := ⟨((p : ℤ) - 1) / 2, by omega⟩
      have hdiff_even : j₀ - 2 * (p : ℤ) * tOf n =
          (e : ℤ) + 2 * ((r : ℤ) * u + v * ((e : ℤ) - (r : ℤ) * (f : ℤ)) - (p : ℤ) * tOf n) := by
        have hk' : (k : ℤ) = (f : ℤ) + 2 * u := by omega
        have hp' : (p : ℤ) = 1 + 2 * v := by omega
        dsimp [j₀, offset]
        rw [hk', hp']
        ring
      have hmod' : (((j₀ - 2 * (p : ℤ) * tOf n).toNat : ℤ) % 2) = (e : ℤ) := by
        rw [hval, hdiff_even]
        omega
      exact_mod_cast hmod'
    · refine ⟨(e : ℤ) - (r : ℤ) * (f : ℤ) - 2 * tOf n, ?_⟩
      rw [hval]
      dsimp [j₀, offset, k]
      have hf_cast : ((2 - f : ℕ) : ℤ) = 2 - (f : ℤ) := by omega
      rw [hf_cast]
      ring
  · intro j hj
    rw [mem_coe, mem_filter, mem_Ico] at hj
    dsimp only
    rcases hj with ⟨⟨hj1, hjk⟩, hje, q, hq⟩
    have hq_div : ((j : ℤ) - (r : ℤ) * (k : ℤ)) / (p : ℤ) = q := by
      rw [hq, mul_comm, Int.mul_ediv_cancel _ hp_pos.ne']
    rw [hq_div]
    have hk_mod2 : (k : ℤ) % 2 = (f : ℤ) := by dsimp [k]; omega
    have hj_mod2 : (j : ℤ) % 2 = (e : ℤ) := by omega
    have hp_mod2' : (p : ℤ) % 2 = 1 := by omega
    have h_even : 2 ∣ ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℤ, (j : ℤ) - (e : ℤ) = 2 * u₁ := ⟨((j : ℤ) - (e : ℤ)) / 2, by omega⟩
      obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℤ, (k : ℤ) - (f : ℤ) = 2 * u₂ := ⟨((k : ℤ) - (f : ℤ)) / 2, by omega⟩
      obtain ⟨u₃, hu₃⟩ : ∃ u₃ : ℤ, (p : ℤ) - 1 = 2 * u₃ := ⟨((p : ℤ) - 1) / 2, by omega⟩
      refine ⟨-u₁ + (r : ℤ) * u₂ + u₃ * q, ?_⟩
      calc
        (e : ℤ) - (r : ℤ) * (f : ℤ) - q
          = ((j : ℤ) - (r : ℤ) * (k : ℤ)) - q - ((j : ℤ) - (e : ℤ)) +
              (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by ring
        _ = ((p : ℤ) - 1) * q - ((j : ℤ) - (e : ℤ)) + (r : ℤ) * ((k : ℤ) - (f : ℤ)) := by
              rw [hq]; ring
        _ = 2 * (-u₁ + (r : ℤ) * u₂ + u₃ * q) := by rw [hu₁, hu₂, hu₃]; ring
    let t : ℤ := ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) / 2
    have h2t : 2 * t = (e : ℤ) - (r : ℤ) * (f : ℤ) - q := Int.mul_ediv_cancel' h_even
    have h2pt : 2 * (p : ℤ) * t = offset - (p : ℤ) * q := by
      calc
        2 * (p : ℤ) * t = (p : ℤ) * (2 * t) := by ring
        _ = (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ) - q) := by rw [h2t]
        _ = offset - (p : ℤ) * q := by dsimp [offset]; ring
    have hj_int : (j : ℤ) = (r : ℤ) * (k : ℤ) + (p : ℤ) * q := by
      change (j : ℤ) - (r : ℤ) * (k : ℤ) = (p : ℤ) * q at hq
      omega
    have hjk' : (j : ℤ) < (k : ℤ) := by dsimp [k]; omega
    have hL_lt : L < 2 * (p : ℤ) * t := by dsimp [L, j₀]; rw [h2pt]; omega
    have hL_div : L / (2 * (p : ℤ)) < t := by
      rw [Int.ediv_lt_iff_lt_mul hd_pos, mul_comm t _]
      exact hL_lt
    have hn_eq : tOf ((t - L / (2 * (p : ℤ)) - 1).toNat) = t := by
      dsimp [tOf]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    change (j₀ - 2 * (p : ℤ) * tOf ((t - L / (2 * (p : ℤ)) - 1).toNat)).toNat = j
    rw [hn_eq, h2pt]
    have heq : j₀ - (offset - (p : ℤ) * q) = (j : ℤ) := by
      dsimp [j₀]
      omega
    rw [heq, Int.toNat_natCast]
  · intro n hn
    rw [mem_coe, mem_range_ediv_iff L U (2 * (p : ℤ)) n hd_pos] at hn
    change L < 2 * (p : ℤ) * tOf n ∧ 2 * (p : ℤ) * tOf n ≤ U at hn
    dsimp only
    have ht1 : 1 ≤ j₀ - 2 * (p : ℤ) * tOf n := by
      have hle := hn.2
      dsimp [U] at hle
      omega
    have hval : ((j₀ - 2 * (p : ℤ) * tOf n).toNat : ℤ) = j₀ - 2 * (p : ℤ) * tOf n :=
      Int.toNat_of_nonneg (by omega)
    rw [hval]
    have hdiff : j₀ - 2 * (p : ℤ) * tOf n - (r : ℤ) * (k : ℤ) =
        (p : ℤ) * ((e : ℤ) - (r : ℤ) * (f : ℤ) - 2 * tOf n) := by
      dsimp [j₀, offset]; ring
    rw [hdiff, mul_comm (p : ℤ) _, Int.mul_ediv_cancel _ hp_pos.ne']
    have : (e : ℤ) - (r : ℤ) * (f : ℤ) - ((e : ℤ) - (r : ℤ) * (f : ℤ) - 2 * tOf n) =
        2 * tOf n := by ring
    rw [this, mul_comm 2 (tOf n), Int.mul_ediv_cancel (tOf n) (by norm_num)]
    dsimp [tOf]
    omega

private lemma fiber_sum_zmod2 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (a b c : ℤ) (r : ℕ) :
    ((∑ x ∈ (upperPairs p).filter
        (fun x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ)),
        OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2) =
      ((a * OMA.S_mo_478578.parityCount p r 1 0 +
        c * OMA.S_mo_478578.parityCount p r 0 1 +
        (a + b + c) * OMA.S_mo_478578.parityCount p r 1 1 : ℤ) : ZMod 2) := by
  let B := (upperPairs p).filter
    (fun x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ))
  let B00 := B.filter (fun x : ℕ × ℕ => x.2 % 2 = 0 ∧ x.1 % 2 = 0)
  let B10 := B.filter (fun x : ℕ × ℕ => x.2 % 2 = 1 ∧ x.1 % 2 = 0)
  let B01 := B.filter (fun x : ℕ × ℕ => x.2 % 2 = 0 ∧ x.1 % 2 = 1)
  let B11 := B.filter (fun x : ℕ × ℕ => x.2 % 2 = 1 ∧ x.1 % 2 = 1)
  have h_split : B = B00 ∪ B10 ∪ B01 ∪ B11 := by
    ext x
    simp only [B00, B10, B01, B11, mem_union, mem_filter]
    have hx2 : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := Nat.mod_two_eq_zero_or_one x.2
    have hx1 : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one x.1
    tauto
  have hd00_10 : Disjoint B00 B10 := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [B00, B10, mem_filter] at hx1 hx2; omega
  have hd01 : Disjoint (B00 ∪ B10) B01 := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [B00, B10, B01, mem_union, mem_filter] at hx1 hx2; omega
  have hd11 : Disjoint (B00 ∪ B10 ∪ B01) B11 := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [B00, B10, B01, B11, mem_union, mem_filter] at hx1 hx2; omega
  have hsum : (∑ x ∈ B, OMA.S_mo_478578.form a b c x.2 x.1) =
      (∑ x ∈ B00, OMA.S_mo_478578.form a b c x.2 x.1) +
      (∑ x ∈ B10, OMA.S_mo_478578.form a b c x.2 x.1) +
      (∑ x ∈ B01, OMA.S_mo_478578.form a b c x.2 x.1) +
      (∑ x ∈ B11, OMA.S_mo_478578.form a b c x.2 x.1) := by
    rw [h_split, sum_union hd11, sum_union hd01, sum_union hd00_10]
  rw [hsum]
  push_cast
  have hz_of_mod : ∀ (n e : ℕ), n % 2 = e → (n : ZMod 2) = (e : ZMod 2) := by
    intro n e hn
    have hmod : (n : ℕ) % 2 = e % 2 := by omega
    exact (ZMod.natCast_eq_natCast_iff' n e 2).mpr hmod
  have hs00 : ((∑ x ∈ B00, OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2) = 0 := by
    push_cast
    refine sum_eq_zero fun x hx => ?_
    simp only [B00, mem_filter] at hx
    simp only [OMA.S_mo_478578.form]
    push_cast
    rw [hz_of_mod x.2 0 hx.2.1, hz_of_mod x.1 0 hx.2.2]
    norm_num
  have hs10 : ((∑ x ∈ B10, OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2) =
      (a : ZMod 2) * (B10.card : ZMod 2) := by
    push_cast
    have : (∑ x ∈ B10, ((OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2)) =
        ∑ _x ∈ B10, (a : ZMod 2) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [B10, mem_filter] at hx
      simp only [OMA.S_mo_478578.form]
      push_cast
      rw [hz_of_mod x.2 1 hx.2.1, hz_of_mod x.1 0 hx.2.2]
      norm_num
    rw [this, sum_const, nsmul_eq_mul, mul_comm]
  have hs01 : ((∑ x ∈ B01, OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2) =
      (c : ZMod 2) * (B01.card : ZMod 2) := by
    push_cast
    have : (∑ x ∈ B01, ((OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2)) =
        ∑ _x ∈ B01, (c : ZMod 2) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [B01, mem_filter] at hx
      simp only [OMA.S_mo_478578.form]
      push_cast
      rw [hz_of_mod x.2 0 hx.2.1, hz_of_mod x.1 1 hx.2.2]
      norm_num
    rw [this, sum_const, nsmul_eq_mul, mul_comm]
  have hs11 : ((∑ x ∈ B11, OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2) =
      ((a + b + c : ℤ) : ZMod 2) * (B11.card : ZMod 2) := by
    push_cast
    have : (∑ x ∈ B11, ((OMA.S_mo_478578.form a b c x.2 x.1 : ℤ) : ZMod 2)) =
        ∑ _x ∈ B11, ((a + b + c : ℤ) : ZMod 2) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [B11, mem_filter] at hx
      simp only [OMA.S_mo_478578.form]
      push_cast
      rw [hz_of_mod x.2 1 hx.2.1, hz_of_mod x.1 1 hx.2.2]
      push_cast
      ring
    rw [this, sum_const, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  push_cast at hs00 hs10 hs01 hs11
  rw [hs00, zero_add, hs10, hs01, hs11]
  have hc10 : (B10.card : ℤ) = OMA.S_mo_478578.parityCount p r 1 0 := by
    have h := parityBucket_card (p := p) (r := r) (e := 1) (f := 0) hp hp_odd (by norm_num) (by norm_num)
    simpa [B10, B, filter_filter, and_assoc] using h
  have hc01 : (B01.card : ℤ) = OMA.S_mo_478578.parityCount p r 0 1 := by
    have h := parityBucket_card (p := p) (r := r) (e := 0) (f := 1) hp hp_odd (by norm_num) (by norm_num)
    simpa [B01, B, filter_filter, and_assoc] using h
  have hc11 : (B11.card : ℤ) = OMA.S_mo_478578.parityCount p r 1 1 := by
    have h := parityBucket_card (p := p) (r := r) (e := 1) (f := 1) hp hp_odd (by norm_num) (by norm_num)
    simpa [B11, B, filter_filter, and_assoc] using h
  have hcast10 : (B10.card : ZMod 2) = (OMA.S_mo_478578.parityCount p r 1 0 : ZMod 2) := by
    simpa using congrArg (Int.cast (R := ZMod 2)) hc10
  have hcast01 : (B01.card : ZMod 2) = (OMA.S_mo_478578.parityCount p r 0 1 : ZMod 2) := by
    simpa using congrArg (Int.cast (R := ZMod 2)) hc01
  have hcast11 : (B11.card : ZMod 2) = (OMA.S_mo_478578.parityCount p r 1 1 : ZMod 2) := by
    simpa using congrArg (Int.cast (R := ZMod 2)) hc11
  rw [hcast10, hcast01, hcast11]

private lemma excluded_sum_zmod2 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (a b c : ℤ) :
    ((∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k),
        OMA.S_mo_478578.form a b c j k : ℤ) : ZMod 2) =
      ((∑ r ∈ OMA.S_mo_478578.slopes p a b c,
        (a * OMA.S_mo_478578.parityCount p r 1 0 +
         c * OMA.S_mo_478578.parityCount p r 0 1 +
         (a + b + c) * OMA.S_mo_478578.parityCount p r 1 1) : ℤ) : ZMod 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let P := (upperPairs p).filter
    (fun x : ℕ × ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c x.2 x.1)
  have hP_sum : (∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k),
      OMA.S_mo_478578.form a b c j k) = ∑ x ∈ P, OMA.S_mo_478578.form a b c x.2 x.1 := by
    symm
    simp only [P, sum_filter]
    rw [sum_upperPairs p (fun k j => if (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k then OMA.S_mo_478578.form a b c j k else 0)]
  rw [hP_sum]
  let rOf : ℕ × ℕ → ℕ := fun x => ((x.2 : ZMod p) * (x.1 : ZMod p)⁻¹).val
  have hk_mul_inv : ∀ {k : ℕ}, 1 ≤ k → k < p → (k : ZMod p) * (k : ZMod p)⁻¹ = 1 := by
    intro k hk1 hkp
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt hkp, Nat.gcd_comm,
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp), Nat.cast_one]
  have hk_inv_mul : ∀ {k : ℕ}, 1 ≤ k → k < p → (k : ZMod p)⁻¹ * (k : ZMod p) = 1 :=
    fun hk1 hkp => (mul_comm _ _).trans (hk_mul_inv hk1 hkp)
  have h_maps : ∀ x ∈ P, rOf x ∈ OMA.S_mo_478578.slopes p a b c := by
    intro x hx
    simp only [P, mem_filter] at hx
    rcases hx with ⟨hxup, hdiv⟩
    have hmem : 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < p := mem_upperPairs.mp hxup
    rw [OMA.S_mo_478578.slopes, mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv ⊢
    have hr_cast : ((rOf x : ℕ) : ZMod p) = (x.2 : ZMod p) * (x.1 : ZMod p)⁻¹ :=
      ZMod.natCast_zmod_val _
    have hj_eq : (x.2 : ZMod p) = ((rOf x : ℕ) : ZMod p) * (x.1 : ZMod p) := by
      rw [hr_cast, mul_assoc, hk_inv_mul (by omega) hmem.2.2, mul_one]
    have hmul : (x.1 : ZMod p) ^ 2 * (OMA.S_mo_478578.form a b c (rOf x) 1 : ZMod p) =
        (OMA.S_mo_478578.form a b c x.2 x.1 : ZMod p) := by
      simp only [OMA.S_mo_478578.form]
      push_cast
      rw [hj_eq]
      ring
    have hform_eq : (OMA.S_mo_478578.form a b c (rOf x) 1 : ZMod p) =
        ((x.1 : ZMod p)⁻¹) ^ 2 * (OMA.S_mo_478578.form a b c x.2 x.1 : ZMod p) := by
      rw [← hmul]
      calc
        (OMA.S_mo_478578.form a b c (rOf x) 1 : ZMod p)
          = ((x.1 : ZMod p)⁻¹ * (x.1 : ZMod p)) ^ 2 * (OMA.S_mo_478578.form a b c (rOf x) 1 : ZMod p) := by
              rw [hk_inv_mul (by omega) hmem.2.2, one_pow, one_mul]
        _ = ((x.1 : ZMod p)⁻¹) ^ 2 * ((x.1 : ZMod p) ^ 2 * (OMA.S_mo_478578.form a b c (rOf x) 1 : ZMod p)) := by ring
    rw [hform_eq, hdiv, mul_zero]
  have h_fib := Finset.sum_fiberwise_of_maps_to h_maps (fun x => OMA.S_mo_478578.form a b c x.2 x.1)
  rw [← h_fib]
  push_cast
  refine sum_congr rfl fun r hr => ?_
  have hfib_eq : P.filter (fun x => rOf x = r) =
      (upperPairs p).filter
        (fun x : ℕ × ℕ => (p : ℤ) ∣ (x.2 : ℤ) - (r : ℤ) * (x.1 : ℤ)) := by
    rw [OMA.S_mo_478578.slopes, mem_filter, mem_range] at hr
    rcases hr with ⟨hrp, hr_dvd⟩
    ext x
    simp only [P, mem_filter]
    constructor
    · rintro ⟨⟨hxup, hdiv⟩, hrx⟩
      have hmem : 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < p := mem_upperPairs.mp hxup
      refine ⟨hxup, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hr_cast : ((r : ℕ) : ZMod p) = (x.2 : ZMod p) * (x.1 : ZMod p)⁻¹ := by
        rw [← hrx]
        exact ZMod.natCast_zmod_val _
      push_cast
      rw [hr_cast, mul_assoc, hk_inv_mul (by omega) hmem.2.2, mul_one, sub_self]
    · rintro ⟨hxup, hdiv⟩
      have hmem : 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < p := mem_upperPairs.mp hxup
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
      have hj_eq : (x.2 : ZMod p) = (r : ZMod p) * (x.1 : ZMod p) := by
        push_cast at hdiv
        exact sub_eq_zero.mp hdiv
      have hdiv_form : (p : ℤ) ∣ OMA.S_mo_478578.form a b c x.2 x.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr_dvd ⊢
        have hmul : (OMA.S_mo_478578.form a b c x.2 x.1 : ZMod p) =
            (x.1 : ZMod p) ^ 2 * (OMA.S_mo_478578.form a b c r 1 : ZMod p) := by
          simp only [OMA.S_mo_478578.form]
          push_cast
          rw [hj_eq]
          ring
        rw [hmul, hr_dvd, mul_zero]
      have hrOf_eq : rOf x = r := by
        dsimp [rOf]
        rw [hj_eq, mul_assoc, hk_mul_inv (by omega) hmem.2.2, mul_one]
        exact ZMod.val_natCast_of_lt hrp
      exact ⟨⟨hxup, hdiv_form⟩, hrOf_eq⟩
  rw [hfib_eq]
  have hf := fiber_sum_zmod2 hp hp_odd a b c r
  push_cast at hf
  exact hf

lemma main_proof :
    ∀ (p : ℕ) (a b c : ℤ), p.Prime → Odd p →
      OMA.S_mo_478578.restrictedSum p a b c % 2 =
        OMA.S_mo_478578.parityFormula p a b c % 2 := by
  intro p a b c hp hp_odd
  by_cases h_all : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c
  · have h_rhs : OMA.S_mo_478578.parityFormula p a b c = 0 := by
      simp [OMA.S_mo_478578.parityFormula, h_all]
    have h_lhs : OMA.S_mo_478578.restrictedSum p a b c = 0 := by
      dsimp [OMA.S_mo_478578.restrictedSum]
      refine sum_eq_zero fun k _ => sum_eq_zero fun j hj => ?_
      rw [mem_filter] at hj
      exfalso
      apply hj.2
      dsimp [OMA.S_mo_478578.form]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left h_all.1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h_all.2.1 _) _))
        (dvd_mul_of_dvd_left h_all.2.2 _)
    rw [h_lhs, h_rhs]
  · change OMA.S_mo_478578.restrictedSum p a b c ≡ OMA.S_mo_478578.parityFormula p a b c [ZMOD (2 : ℕ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    have hsplit : (∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, OMA.S_mo_478578.form a b c j k) =
        OMA.S_mo_478578.restrictedSum p a b c +
        ∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k),
          OMA.S_mo_478578.form a b c j k := by
      dsimp [OMA.S_mo_478578.restrictedSum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not (Ico 1 k)
        (fun j : ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k)
        (fun j : ℕ => OMA.S_mo_478578.form a b c j k)).symm
    have h_unr := unrestricted_sum_zmod2 hp_odd a b c
    have h_exc := excluded_sum_zmod2 hp hp_odd a b c
    have h_pf : OMA.S_mo_478578.parityFormula p a b c =
        a * ((p / 2 : ℕ) : ℤ) ^ 2 + b * (((p / 2).choose 2 : ℕ) : ℤ) -
          (∑ r ∈ OMA.S_mo_478578.slopes p a b c,
            (a * OMA.S_mo_478578.parityCount p r 1 0 +
             c * OMA.S_mo_478578.parityCount p r 0 1 +
             (a + b + c) * OMA.S_mo_478578.parityCount p r 1 1)) := by
      simp [OMA.S_mo_478578.parityFormula, h_all]
    rw [h_pf]
    have hsplit_cast : ((OMA.S_mo_478578.restrictedSum p a b c : ℤ) : ZMod 2) =
        ((∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, OMA.S_mo_478578.form a b c j k : ℤ) : ZMod 2) -
        ((∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ OMA.S_mo_478578.form a b c j k),
          OMA.S_mo_478578.form a b c j k : ℤ) : ZMod 2) := by
      have := congrArg (Int.cast (R := ZMod 2)) hsplit
      push_cast at this ⊢
      exact eq_sub_of_add_eq this.symm
    rw [hsplit_cast, h_unr, h_exc]
    push_cast
    rfl

end Proof478578

theorem OMA.solution : type_of% @OMA.S_mo_478578.main :=
  Proof478578.main_proof
