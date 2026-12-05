import OMAStatements.S_mo_498167
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace OMA.R_mo_498167_R1

private theorem rational_tail_iff (f : ℕ → ℚ) (m : ℕ) :
    (∃ q : ℚ, HasSum (fun n : ℕ => (f (n + m) : ℝ)) (q : ℝ)) ↔
      ∃ q : ℚ, HasSum (fun n : ℕ => (f n : ℝ)) (q : ℝ) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q + ∑ i ∈ range m, f i, ?_⟩
    push_cast
    exact (hasSum_nat_add_iff m).1 hq
  · rintro ⟨q, hq⟩
    refine ⟨q - ∑ i ∈ range m, f i, ?_⟩
    push_cast
    exact (hasSum_nat_add_iff' m).2 hq

private theorem rational_square_residue (r d : ℚ) (hr : 0 < r) (p : ℚ)
    (hsum : HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 - d)⁻¹) (p : ℝ)) :
    ∃ u : ℚ, 0 < u ∧ u ≤ 1 ∧
      ∃ v : ℚ, HasSum (fun n : ℕ => (((n : ℝ) + u) ^ 2 - d)⁻¹) (v : ℝ) := by
  let z : ℤ := ⌈r⌉ - 1
  have hz : 0 ≤ z := by
    have hpQ : (0 : ℚ) < (⌈r⌉ : ℤ) := hr.trans_le (Int.le_ceil r)
    have hpZ : 0 < ⌈r⌉ := by exact_mod_cast hpQ
    dsimp [z]
    omega
  let u : ℚ := r - z
  have hu : 0 < u := by
    dsimp [u, z]
    push_cast
    linarith [Int.ceil_lt_add_one r]
  have hu1 : u ≤ 1 := by
    dsimp [u, z]
    push_cast
    linarith [Int.le_ceil r]
  have hshift : u + (z.toNat : ℚ) = r := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    exact sub_add_cancel r (z : ℚ)
  let g : ℕ → ℚ := fun n => (((n : ℚ) + u) ^ 2 - d)⁻¹
  have htail : HasSum (fun n : ℕ => (g (n + z.toNat) : ℝ)) (p : ℝ) := by
    have he (n : ℕ) : ((n + z.toNat : ℕ) : ℚ) + u = (n : ℚ) + r := by
      push_cast
      linarith
    simpa only [g, he, Rat.cast_inv, Rat.cast_sub, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast] using hsum
  obtain ⟨v, hv⟩ := (rational_tail_iff g z.toNat).1 ⟨p, htail⟩
  exact ⟨u, hu, hu1, v, by simpa [g] using hv⟩

private theorem hasSum_inv_sub_shift (r : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => ((n : ℝ) + r)⁻¹ - ((↑(n + k) : ℝ) + r)⁻¹)
      (∑ i ∈ range k, ((i : ℝ) + r)⁻¹) := by
  let f : ℕ → ℝ := fun n => ((n : ℝ) + r)⁻¹
  let g : ℕ → ℝ := fun n => ∑ i ∈ range k, f (n + i)
  let h : ℕ → ℝ := fun n => f n - f (n + k)
  rw [show (∑ i ∈ range k, ((i : ℝ) + r)⁻¹) = g 0 by simp [g, f]]
  change HasSum h (g 0)
  have hpartial (N : ℕ) : ∑ i ∈ range N, h i = g 0 - g N := by
    have he := sum_range_add f k N
    rw [Nat.add_comm k N, sum_range_add f N k] at he
    simp only [g, h, sum_sub_distrib, Nat.zero_add]
    simp_rw [Nat.add_comm _ k]
    change (∑ i ∈ range N, f i) - (∑ i ∈ range N, f (k + i)) =
      (∑ i ∈ range k, f i) - (∑ i ∈ range k, f (N + i))
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (-r)
  rw [← hasSum_nat_add_iff' m, hpartial, sub_sub_cancel]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).2
  · have hlarge : Tendsto (fun N : ℕ => g (m + N)) atTop (𝓝 0) := by
      have hi (i : ℕ) : Tendsto (fun N : ℕ => f (m + N + i)) atTop (𝓝 0) := by
        have ht : Tendsto (fun N : ℕ => (N : ℝ) + ((m : ℝ) + i + r)) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have hi : Tendsto (fun N : ℕ => ((N : ℝ) + ((m : ℝ) + i + r))⁻¹)
            atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
        simpa only [f, Nat.cast_add, add_assoc, add_left_comm, add_comm] using hi
      simpa only [g, sum_const_zero] using tendsto_finsetSum (range k) (fun i _ => hi i)
    have hlim := (tendsto_const_nhds (x := g m)).sub hlarge
    rw [sub_zero] at hlim
    convert hlim using 1
    ext N
    have he := sum_range_add h m N
    rw [hpartial, hpartial] at he
    simp_rw [Nat.add_comm _ m]
    linarith
  · have hp : 0 < (↑(i + m) : ℝ) + r := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    exact sub_nonneg.mpr (inv_anti₀ hp (by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]))

private theorem complete_square (a b c : ℤ) (ha : a ≠ 0) (n : ℕ) :
    (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ) =
      (a : ℝ) * (((n : ℝ) + (1 + (b : ℝ) / (2 * a))) ^ 2 -
        ((b : ℝ) ^ 2 - 4 * a * c) / (4 * (a : ℝ) ^ 2)) := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  unfold OMA.S_mo_498167.denominator
  push_cast
  field_simp
  ring

private theorem rational_of_square_discriminant (a b c : ℤ) (ha : a ≠ 0)
    (hn : ∀ n : ℕ, 0 < n → OMA.S_mo_498167.denominator a b c n ≠ 0)
    (k : ℕ) (hk : 0 < k) (hd : b ^ 2 - 4 * a * c = (k : ℤ) ^ 2 * a ^ 2) :
    ∃ q : ℚ, HasSum (fun n : ℕ => (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ)⁻¹)
      (q : ℝ) := by
  let r : ℚ := 1 + (b : ℚ) / (2 * a) - (k : ℚ) / 2
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdR : (b : ℝ) ^ 2 - 4 * a * c = (k : ℝ) ^ 2 * (a : ℝ) ^ 2 := by
    exact_mod_cast hd
  refine ⟨((a : ℚ) * k)⁻¹ * ∑ i ∈ range k, ((i : ℚ) + r)⁻¹, ?_⟩
  push_cast
  have hs := (hasSum_inv_sub_shift (r : ℝ) k).mul_left (((a : ℝ) * k)⁻¹)
  refine (show (fun n : ℕ => (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ)⁻¹) =
    (fun n : ℕ => ((a : ℝ) * k)⁻¹ *
      (((n : ℝ) + r)⁻¹ - ((↑(n + k) : ℝ) + r)⁻¹)) from ?_) ▸ hs
  funext n
  have hfactor :
      (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ) =
        (a : ℝ) * ((n : ℝ) + r) * ((↑(n + k) : ℝ) + r) := by
    rw [complete_square a b c ha n, hdR]
    dsimp [r]
    push_cast
    field_simp
    ring
  have hp : (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast hn (n + 1) (Nat.succ_pos n)
  rw [hfactor, mul_ne_zero_iff, mul_ne_zero_iff] at hp
  have hshift : (↑(n + k) : ℝ) + r = ((n : ℝ) + r) + k := by
    push_cast
    ring
  rw [hshift] at hp
  rw [hfactor, hshift]
  field_simp [haR, hkR, hp.1.2, hp.2]
  ring

-- Distinct rational roots with nonintegral difference.
-- The transcendence result of Adhikari, Saradha, Shorey, and Tijdeman applies
-- after clearing a common denominator (see https://arxiv.org/abs/0909.2387, p. 2).
def H1 : Prop :=
  ∀ (r s : ℚ), 0 < r → r < s → (∀ k : ℕ, s - r ≠ k) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) * ((n : ℝ) + s))⁻¹) (q : ℝ)

-- The repeated-root case reduces to a Hurwitz zeta value at a rational point in (0, 1].
def H2 : Prop :=
  ∀ (r : ℚ), 0 < r → r ≤ 1 →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2)⁻¹) (q : ℝ)

-- Distinct real irrational roots, with the series starting to the right of both roots.
def H3 : Prop :=
  ∀ (r d : ℚ), 0 < r → 0 < d → d < r ^ 2 → (∀ t : ℚ, t ^ 2 ≠ d) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 - d)⁻¹) (q : ℝ)

-- Nonreal roots with the starting argument reduced modulo integers.
def H4 : Prop :=
  ∀ (r d : ℚ), 0 < r → r ≤ 1 → 0 < d →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 + d)⁻¹) (q : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_498167.main := by
  intro hsplit hrepeat hreal hcomplex a b c ha hn
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    let center : ℚ := 1 + (b : ℚ) / (2 * a)
    let d : ℚ := ((b : ℚ) ^ 2 - 4 * a * c) / (4 * (a : ℚ) ^ 2)
    let f : ℕ → ℚ := fun n => (((n : ℚ) + center) ^ 2 - d)⁻¹
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hscaled : HasSum (fun n : ℕ => (f n : ℝ)) (((a : ℚ) * q : ℚ) : ℝ) := by
      push_cast
      have he : (fun n : ℕ => (f n : ℝ)) =
          (fun n : ℕ => (a : ℝ) * (OMA.S_mo_498167.denominator a b c (n + 1) : ℝ)⁻¹) := by
        funext n
        rw [complete_square a b c ha n]
        push_cast [f, center, d]
        rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ haR, mul_one]
      rw [he]
      exact hq.mul_left (a : ℝ)
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (d + 1) - center)
    let r : ℚ := center + m
    have hr1 : 1 < r := by linarith [le_max_left (1 : ℚ) (d + 1)]
    have hr : 0 < r := by linarith
    have hdr : d < r ^ 2 := by
      have : d + 1 < r := by linarith [le_max_right (1 : ℚ) (d + 1)]
      nlinarith [sq_nonneg (r - 1)]
    obtain ⟨p, hp⟩ := (rational_tail_iff f m).2 ⟨_, hscaled⟩
    have hsum : HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 - d)⁻¹) (p : ℝ) := by
      simpa [f, r, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hp
    by_cases hd : d ≤ 0
    · obtain ⟨u, hu, hu1, v, hv⟩ := rational_square_residue r d hr p hsum
      rcases hd.lt_or_eq with hnegative | hzero
      · exact False.elim (hcomplex u (-d) hu hu1 (neg_pos.mpr hnegative) v (by
          simpa only [Rat.cast_neg, ← sub_eq_add_neg] using hv))
      · exact False.elim (hrepeat u hu hu1 v (by
          simpa only [hzero, Rat.cast_zero, sub_zero] using hv))
    · have hpositive : 0 < d := lt_of_not_ge hd
      by_cases hex : ∃ t : ℚ, t ^ 2 = d
      · obtain ⟨t, ht⟩ := hex
        let s := |t|
        have hsq : s ^ 2 = d := (sq_abs t).trans ht
        have hs : 0 < s := by
          apply abs_pos.mpr
          intro ht0
          rw [ht0, zero_pow (by decide : 2 ≠ 0)] at ht
          linarith
        have hsr : s < r := (sq_lt_sq₀ hs.le hr.le).mp (hsq ▸ hdr)
        have hsmall : 0 < r - s := sub_pos.mpr hsr
        have horder : r - s < r + s := by linarith
        by_cases hgap : ∃ k : ℕ, (r + s) - (r - s) = (k : ℚ)
        · obtain ⟨k, hk⟩ := hgap
          have hkQ : (k : ℚ) = 2 * s := by linarith
          have hkpos : (0 : ℚ) < (k : ℚ) := by linarith
          refine ⟨k, by exact_mod_cast hkpos, ?_⟩
          have he : (b : ℚ) ^ 2 - 4 * a * c = d * (4 * (a : ℚ) ^ 2) := by
            dsimp [d]
            field_simp
          have hdisc : (b : ℚ) ^ 2 - 4 * a * c = (k : ℚ) ^ 2 * (a : ℚ) ^ 2 := by
            rw [he, ← hsq, hkQ]
            ring
          exact_mod_cast hdisc
        · exfalso
          apply hsplit (r - s) (r + s) hsmall horder (by simpa only [not_exists] using hgap) p
          have he (n : ℕ) : ((n : ℝ) + ((r - s : ℚ) : ℝ)) * ((n : ℝ) + ((r + s : ℚ) : ℝ)) =
              ((n : ℝ) + r) ^ 2 - d := by
            have hsquare : (s : ℝ) ^ 2 = (d : ℝ) := by exact_mod_cast hsq
            push_cast
            rw [← hsquare]
            ring
          simpa only [he] using hsum
      · exact False.elim (hreal r d hr hpositive hdr (by simpa only [not_exists] using hex) p hsum)
  · rintro ⟨k, hk, hd⟩
    exact rational_of_square_discriminant a b c ha hn k hk hd

end OMA.R_mo_498167_R1
