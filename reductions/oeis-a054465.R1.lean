import OMAStatements.S_oeis_a054465
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Range
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reducing the logarithmic count in OEIS A054465 to decimal digit frequencies

Summing the decimal fractions in one digit block gives the quadratic congruence
recorded in Herman Jamke's 2007 OEIS comment. The four roots modulo a power of
ten form two reflected pairs. The first pair contributes eighteen terms per
twenty blocks. The other pair contributes unless a pair of successive digits
in the even decimal idempotent selects a missing sector. Averages for the odd
and even positions determine the leading constant for the original count.
-/

section

open Finset

namespace OMA.DecimalStructure

theorem digit_count_of_bounds {b j : ℕ} (hlo : 10^b ≤ 2*j) (hhi : 2*j < 10^(b+1)) :
    (Nat.digits 10 (2*j)).length = b+1 := by
  exact Nat.le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr hhi)
    ((Nat.lt_digits_length_iff (by decide) _).mpr hlo)

private theorem sum_linear_interval (f : ℕ → ℚ) (q : ℚ) {m k : ℕ} (h : m ≤ k)
    (hf : ∀ i, m < i → i ≤ k → f i = 2*i/q) :
    (∑ i ∈ Icc 1 k, f i) = (∑ i ∈ Icc 1 m, f i) +
      ((k:ℚ)*(k+1)-(m:ℚ)*(m+1))/q := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), hf _ (by omega) le_rfl,
      ih (fun i hi hik => hf i hi (by omega))]
    push_cast
    ring

/-- Jamke's constant on the block having `b+1` decimal digits in `2*k`. -/
theorem sum_from_digit_blocks (f : ℕ → ℚ)
    (hf : ∀ b j, 10^b ≤ 2*j → 2*j < 10^(b+1) → f j = 2*j/(10:ℚ)^(b+1))
    (b k : ℕ) (hlo : 10^b ≤ 2*k) (hhi : 2*k < 10^(b+1)) :
    (∑ j ∈ Icc 1 k, f j) = (k:ℚ)*(k+1)/10^(b+1) + (10^(b+1)+8-18*((b:ℚ)+1))/40 := by
  induction b generalizing k with
  | zero =>
    have hb := sum_linear_interval f (10:ℚ) (m:=0) (k:=k) (by omega) (fun i hi hik => by
      have h₁ : 10^0 ≤ 2*i := by simp; omega
      have h₂ : 2*i < 10^(0+1) := by omega
      simpa using hf 0 i h₁ h₂)
    norm_num at hb ⊢
    exact hb
  | succ b ih =>
    let m := 5*10^b-1
    have hp : 0 < 10^b := by positivity
    have hm0 : 10^b ≤ 2*m := by dsimp [m]; omega
    have hm1 : 2*m < 10^(b+1) := by dsimp [m]; rw [pow_succ]; omega
    have hmk : m ≤ k := by omega
    have prev := ih m hm0 hm1
    have step := sum_linear_interval f ((10:ℚ)^(b+1+1)) hmk (fun i hmi hik => by
      apply hf
      · dsimp [m] at hmi
        rw [pow_succ]
        omega
      · omega)
    rw [step,prev]
    have hm : (m:ℚ) = 5*(10:ℚ)^b-1 := by
      dsimp [m]
      rw [Nat.cast_sub (by omega : 1 ≤ 5*10^b)]
      push_cast
      rfl
    rw [hm]
    push_cast
    simp only [pow_succ]
    field_simp
    ring

private theorem denominator_quadratic (s : ℚ) (z u m : ℤ) (hm : m ≠ 0)
    (hs : s = (z:ℚ) + (u:ℚ)/(m:ℚ)) : s.den = 1 ↔ m ∣ u := by
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro h
    refine ⟨s.num-z, ?_⟩
    have hq := (Rat.coe_int_num_of_den_eq_one h).trans hs
    have eq : (u:ℚ) = (m:ℚ) * ((s.num:ℚ)-z) := by
      rw [← sub_eq_iff_eq_add'] at hq
      have hmul := (eq_div_iff hm').mp hq
      exact hmul.symm.trans (mul_comm _ _)
    exact_mod_cast eq
  · rintro ⟨v,hv⟩
    have eq : s = ((z+v:ℤ):ℚ) := by
      rw [hs,hv]
      push_cast
      field_simp
    rw [eq, Rat.den_intCast]

theorem denominator_from_block {s : ℚ} {a k : ℕ} (ha : 3 ≤ a)
    (hs : s = (k:ℚ)*(k+1)/10^a + (10^a+8-18*(a:ℚ))/40) :
    s.den = 1 ↔ (10:ℤ)^a ∣ (k:ℤ)*(k+1)+(20-45*(a:ℤ))*10^(a-2) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b+3 := ⟨a-3,by omega⟩
  apply denominator_quadratic s (25*10^b) _ _ (by positivity)
  rw [hs, show b+3-2=b+1 by omega]
  push_cast
  simp only [pow_succ]
  field_simp
  ring

theorem quadratic_iff_modEq {a k : ℕ} (ha : 3 ≤ a) :
    ((10:ℤ)^a ∣ (k:ℤ)*(k+1)+(20-45*(a:ℤ))*10^(a-2)) ↔
      Nat.ModEq (10^a) (k*(k+1)) (((9*a-4)%20)*(10^a/20)) := by
  let q := 10^a/20
  have hpow : 10^a = 20*(5*10^(a-2)) := by
    conv_lhs => rw [show a = (a-2)+2 by omega, pow_add]
    ring
  have hq : q = 5*10^(a-2) := by dsimp [q]; omega
  have hmod : 10^a = 20*q := by rw [hq,hpow]
  have hequiv : ((10:ℤ)^a ∣ (k:ℤ)*(k+1)+(20-45*(a:ℤ))*10^(a-2)) ↔
      Nat.ModEq (10^a) ((9*a-4)*q) (k*(k+1)) := by
    rw [Nat.modEq_iff_dvd,hq]
    push_cast [Nat.cast_sub (by omega : 4 ≤ 9*a)]
    ring_nf
  have hreduced : Nat.ModEq (10^a) (((9*a-4)%20)*q) ((9*a-4)*q) := by
    rw [hmod]
    exact (Nat.mod_modEq (9*a-4) 20).mul_right' q
  constructor
  · exact fun h => (hequiv.mp h).symm.trans hreduced.symm
  · exact fun h => hequiv.mpr (hreduced.symm.trans h.symm)

end OMA.DecimalStructure

end

section

open Finset OMA.S_oeis_a054465

namespace OMA.DecimalStructure

/-- The blockwise rational sum giving Herman Jamke's quadratic congruence,
recorded in OEIS A054465 on 6 May 2007. -/
theorem block_sum {a k : ℕ} (ha : 1 ≤ a) (hlo : 10^(a-1) ≤ 2*k) (hhi : 2*k < 10^a) :
    (∑ j ∈ Icc 1 k, d j) = (k:ℚ)*(k+1)/10^a + (10^a+8-18*(a:ℚ))/40 := by
  obtain ⟨b,rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  have hf (i j : ℕ) (h₁ : 10^i ≤ 2*j) (h₂ : 2*j < 10^(i+1)) :
      d j = 2*j/(10:ℚ)^(i+1) := by rw [d, digit_count_of_bounds h₁ h₂]
  simpa only [Nat.cast_add, Nat.cast_one] using
    sum_from_digit_blocks d hf b k (by simpa using hlo) hhi

theorem isTerm_iff_quadratic {a k : ℕ} (ha : 3 ≤ a)
    (hlo : 10^(a-1) ≤ 2*k) (hhi : 2*k < 10^a) :
    IsTerm k ↔ (10:ℤ)^a ∣ (k:ℤ)*(k+1)+(20-45*(a:ℤ))*10^(a-2) := by
  have hk : 0 < k := by
    have hp : 0<10^(a-1) := by positivity
    omega
  exact (and_iff_right hk).trans (denominator_from_block ha (block_sum (by omega) hlo hhi))

theorem isTerm_iff_modEq {a k : ℕ} (ha : 3 ≤ a)
    (hlo : 10^(a-1) ≤ 2*k) (hhi : 2*k < 10^a) :
    IsTerm k ↔ Nat.ModEq (10^a) (k*(k+1)) (((9*a-4)%20)*(10^a/20)) :=
  (isTerm_iff_quadratic ha hlo hhi).trans (quadratic_iff_modEq ha)

end OMA.DecimalStructure

end

section

open Finset OMA.S_oeis_a054465

namespace OMA.DecimalStructure

theorem count_monotone : Monotone OMA.S_oeis_a054465.count := by
  intro m n hmn
  apply card_le_card (filter_subset_filter IsTerm ?_)
  intro i hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hmn⟩

theorem count_decimal_succ
    (jamke : ∀ {a k : ℕ}, 3 ≤ a → 10^(a-1) ≤ 2*k → 2*k < 10^a →
      (IsTerm k ↔ k*(k+1) ≡ ((9*a-4)%20)*(10^a/20) [MOD 10^a]))
    {m : ℕ} (hm : 2 ≤ m) :
    OMA.S_oeis_a054465.count (5*10^(m+1)-1) = OMA.S_oeis_a054465.count (5*10^m-1) +
      ((Ico (10^(m+2)/20) (10^(m+2)/2)).filter (fun k =>
        k*(k+1) ≡ ((9*(m+2)-4)%20)*(10^(m+2)/20) [MOD 10^(m+2)])).card := by
  let lo := 5*10^m
  let hi := 5*10^(m+1)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hle : lo ≤ hi := by dsimp [lo,hi]; rw [pow_succ]; omega
  have hp : 10^(m+2) = 100*10^m := by rw [pow_add]; ring
  have start : 10^(m+2)/20 = lo := by dsimp [lo]; omega
  have stop : 10^(m+2)/2 = hi := by dsimp [hi]; rw [hp,pow_succ]; omega
  have block : (Ico lo hi).filter IsTerm = (Ico lo hi).filter (fun k =>
      k*(k+1) ≡ ((9*(m+2)-4)%20)*(10^(m+2)/20) [MOD 10^(m+2)]) := by
    apply filter_congr
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    apply jamke (by omega : 3 ≤ m+2)
    · dsimp [lo] at h₁
      rw [show m+2-1=m+1 by omega, pow_succ]
      omega
    · dsimp [hi] at h₂
      rw [pow_succ] at h₂
      omega
  have interval (u : ℕ) (hu : 0 < u) : Icc 1 (u-1) = Ico 1 u := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  have separated : Disjoint ((Ico 1 lo).filter IsTerm) ((Ico lo hi).filter IsTerm) :=
    (Ico_disjoint_Ico_consecutive 1 lo hi).mono (filter_subset _ _) (filter_subset _ _)
  have inter : Ico lo hi = Ico (10^(m+2)/20) (10^(m+2)/2) :=
    congrArg₂ Ico start.symm stop.symm
  change ((Icc 1 (hi-1)).filter IsTerm).card = ((Icc 1 (lo-1)).filter IsTerm).card + _
  rw [interval hi hhi, interval lo hlo, ← Ico_union_Ico_eq_Ico hlo hle,
    filter_union, card_union_of_disjoint separated, block, inter]

end OMA.DecimalStructure

end

section

namespace OMA.DecimalCRT

/-- Counts the pure and mixed CRT classes in the lower decimal block. The newest
digits of the idempotent give the sector of the mixed class. -/
theorem primitive_block_count :
    ∀ {a : ℕ}, 4 ≤ a →
    let e (j : ℕ) : ℕ :=
      (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
    let d (j : ℕ) := e j / 10^(j-1)
    let s := 2*d a + (if 5 ≤ d (a-1) then 1 else 0)
    ((Finset.Ico (10^a/20) (10^a/2)).filter
      (fun k => k*(k+1) ≡ ((9*a-4)%20)*(10^a/20) [MOD 10^a])).card =
      (if a%20=7 ∨ a%20=16 then 0 else 1) +
      (if s=(a+3)%20 ∨ s=(a+4)%20 then 0 else 1) := by
  -- The four CRT classes.
  let scale (a : ℕ) : ℕ := 10 ^ a / 20

  let residue (a : ℕ) : ℕ := (9 * a - 4) % 20

  let pure (a : ℕ) : ℕ := residue a * scale a

  let reflect (M x : ℕ) : ℕ := M - 1 - x

  let low (M x : ℕ) : ℕ := min x (reflect M x)

  have scale_facts {a : ℕ} (ha : 4 ≤ a) :
      10 ^ a = 20 * scale a ∧ 20 ∣ scale a ∧ 0 < scale a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    have h : 10 ^ (4 + k) = 10000 * 10 ^ k := by rw [pow_add]; norm_num
    simp only [scale, h]
    have he : 10000 * 10 ^ k = 500 * 10 ^ k * 20 := by ring
    rw [he, Nat.mul_div_cancel _ (by decide : 0 < 20)]
    refine ⟨by ring, ⟨25 * 10 ^ k, by ring⟩, by positivity⟩

  have pure_lt {a : ℕ} (ha : 4 ≤ a) : pure a < 10 ^ a := by
    obtain ⟨hm, _, hq⟩ := scale_facts ha
    change residue a * scale a < 10^a
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) hq

  have pure_is_root {a : ℕ} (ha : 4 ≤ a) :
      pure a * (pure a + 1) ≡ pure a [MOD 10 ^ a] := by
    obtain ⟨hm, ⟨k, hk⟩, _⟩ := scale_facts ha
    have hd : 10 ^ a ∣ pure a * pure a := by
      refine ⟨residue a * residue a * k, ?_⟩
      change residue a * scale a * (residue a * scale a) = _
      rw [hm, hk]
      ring
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_modEq_right_iff.mpr hd

  have reflect_eq {M x : ℕ} (hx : x < M) : reflect M x + x + 1 = M := by
    unfold reflect
    omega

  have reflect_lt {M x : ℕ} (hM : 0 < M) : reflect M x < M := by
    unfold reflect
    omega

  have reflect_invol {M x : ℕ} (hx : x < M) : reflect M (reflect M x) = x := by
    unfold reflect
    omega

  have reflect_modEq {M q x y : ℕ} (hx : x < M) (hy : y < M)
      (h : x ≡ y [MOD q]) : reflect M x ≡ reflect M y [MOD q] := by
    apply Int.natCast_modEq_iff.mp
    have hx' : (reflect M x : ℤ) + x + 1 = M := by exact_mod_cast reflect_eq hx
    have hy' : (reflect M y : ℤ) + y + 1 = M := by exact_mod_cast reflect_eq hy
    have hd := (Int.natCast_modEq_iff.mpr h).symm.dvd
    apply Int.modEq_iff_dvd.mpr
    convert hd using 1; omega

  have local_root {p a M u x : ℕ} (hp : Nat.Prime p) (hu : u < M)
      (hpu : p ∣ u) (hM : p ^ a ∣ M)
      (hr : x * (x + 1) ≡ u * (u + 1) [MOD M]) :
      x ≡ u [MOD p ^ a] ∨ x ≡ reflect M u [MOD p ^ a] := by
    have P : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have du : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hpu
    have hm : (p : ℤ)^a ∣ (M : ℤ) := by exact_mod_cast hM
    have hr' := (Int.natCast_modEq_iff.mpr hr).symm.dvd
    push_cast at hr'
    have hf : (p : ℤ)^a ∣ ((x : ℤ)-u) * ((x : ℤ)+u+1) := by
      rw [show ((x : ℤ)-u) * ((x : ℤ)+u+1) =
        (x : ℤ) * (x + 1 : ℤ) - (u : ℤ) * (u + 1 : ℤ) by ring]
      exact hm.trans hr'
    have hrfl : (reflect M u : ℤ) + u + 1 = M := by exact_mod_cast reflect_eq hu
    by_cases hd : (p : ℤ) ∣ (x : ℤ)-u
    · have hn : ¬(p : ℤ) ∣ (x : ℤ)+u+1 := by
        intro h
        have hb := dvd_sub (dvd_sub h hd) (dvd_add du du)
        have ho : (p : ℤ) ∣ 1 := by
          rw [show (1 : ℤ) = ((x : ℤ)+u+1-((x : ℤ)-u)) - ((u : ℤ)+u) by ring]
          exact hb
        exact P.not_dvd_one ho
      left
      apply Int.natCast_modEq_iff.mp
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, Nat.cast_pow]
      exact P.pow_dvd_of_dvd_mul_right a hn hf
    · right
      have hh := P.pow_dvd_of_dvd_mul_left a hd hf
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd, Nat.cast_pow]
      rw [show (reflect M u : ℤ) - x = (M : ℤ) - ((x : ℤ)+u+1) by omega]
      exact dvd_sub hm hh

  have cop (a : ℕ) : (2 ^ a).Coprime (5 ^ a) :=
    ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _

  have factor (a : ℕ) : 2 ^ a * 5 ^ a = 10 ^ a := by
    rw [← Nat.mul_pow]

  let mixed (a : ℕ) : ℕ :=
    (Nat.chineseRemainder (cop a) (pure a) (reflect (10 ^ a) (pure a))).val

  have mixed_mod (a : ℕ) : mixed a ≡ pure a [MOD 2 ^ a] ∧
      mixed a ≡ reflect (10 ^ a) (pure a) [MOD 5 ^ a] :=
    (Nat.chineseRemainder (cop a) (pure a) (reflect (10 ^ a) (pure a))).property

  have mixed_lt (a : ℕ) : mixed a < 10 ^ a := by
    rw [← factor a]
    exact Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by positivity)

  have crt_eq {a x y : ℕ} (hx : x < 10 ^ a) (hy : y < 10 ^ a)
      (h₂ : x ≡ y [MOD 2 ^ a]) (h₅ : x ≡ y [MOD 5 ^ a]) : x = y := by
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (cop a)).mp ⟨h₂,h₅⟩
    rw [factor] at h
    exact h.eq_of_lt_of_lt hx hy

  have four_roots {a x : ℕ} (ha : 4 ≤ a) (hx : x < 10 ^ a)
      (hr : x * (x+1) ≡ pure a [MOD 10 ^ a]) :
      x = pure a ∨ x = reflect (10^a) (pure a) ∨
      x = mixed a ∨ x = reflect (10^a) (mixed a) := by
    have hu := pure_lt ha
    have hu' := pure_is_root ha
    have hru := hr.trans hu'.symm
    obtain ⟨_, h20, _⟩ := scale_facts ha
    have hd : 20 ∣ pure a := dvd_mul_of_dvd_right h20 _
    have h₂ := local_root (p := 2) (a := a) (by decide) hu
      (dvd_trans (by decide : 2 ∣ 20) hd)
      (factor a ▸ dvd_mul_right (2^a) (5^a)) hru
    have h₅ := local_root (p := 5) (a := a) (by decide) hu
      (dvd_trans (by decide : 5 ∣ 20) hd)
      (factor a ▸ dvd_mul_left (5^a) (2^a)) hru
    obtain ⟨hm₂, hm₅⟩ := mixed_mod a
    have hm := mixed_lt a
    have hM : 0 < 10 ^ a := by positivity
    rcases h₂ with h₂ | h₂ <;> rcases h₅ with h₅ | h₅
    · exact Or.inl (crt_eq hx hu h₂ h₅)
    · exact Or.inr (Or.inr (Or.inl (crt_eq hx hm (h₂.trans hm₂.symm) (h₅.trans hm₅.symm))))
    · right; right; right
      have h₅' := reflect_modEq hm (reflect_lt (x := pure a) hM) hm₅
      rw [reflect_invol hu] at h₅'
      exact crt_eq hx (reflect_lt hM)
        (h₂.trans (reflect_modEq hm hu hm₂).symm) (h₅.trans h₅'.symm)
    · exact Or.inr (Or.inl (crt_eq hx (reflect_lt hM) h₂ h₅))

  -- Counting the two reflected pairs in the lower half.
  have reflect_poly {M x : ℕ} (hx : x < M) :
      reflect M x * (reflect M x + 1) ≡ x * (x + 1) [MOD M] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    push_cast
    have he : (reflect M x : ℤ) + x + 1 = M := by exact_mod_cast reflect_eq hx
    refine ⟨(x : ℤ) - reflect M x, ?_⟩
    rw [← he]
    ring

  have poly_map {x y q : ℕ} (h : x ≡ y [MOD q]) :
      x * (x+1) ≡ y * (y+1) [MOD q] := h.mul (h.add_right 1)

  have mixed_is_root {a : ℕ} (ha : 4 ≤ a) :
      mixed a * (mixed a+1) ≡ pure a [MOD 10^a] := by
    have hu := pure_is_root ha
    have hv := (reflect_poly (pure_lt ha)).trans hu
    obtain ⟨h₂,h₅⟩ := mixed_mod a
    have hf : 2^a * 5^a = 10^a := by rw [← Nat.mul_pow]
    have d₂ : 2^a ∣ 10^a := hf ▸ dvd_mul_right _ _
    have d₅ : 5^a ∣ 10^a := hf ▸ dvd_mul_left _ _
    have cop : (2 ^ a).Coprime (5 ^ a) :=
      ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
    rw [← hf, ← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨(poly_map h₂).trans (hu.of_dvd d₂), (poly_map h₅).trans (hv.of_dvd d₅)⟩

  have low_root {a x : ℕ} (hx : x < 10^a) (hr : x*(x+1) ≡ pure a [MOD 10^a]) :
      low (10^a) x * (low (10^a) x+1) ≡ pure a [MOD 10^a] := by
    unfold low
    rcases le_total x (reflect (10^a) x) with h | h
    · simpa only [min_eq_left h] using hr
    · simpa only [min_eq_right h] using (reflect_poly hx).trans hr

  have low_lt_half {M x : ℕ} (hx : x < M) (h : 2 ∣ M) : low M x < M/2 := by
    obtain ⟨n, hn⟩ := h
    unfold low reflect
    omega

  have low_of_pair {M k x : ℕ} (hx : x < M) (hk : k < M/2)
      (h : k = x ∨ k = reflect M x) : k = low M x := by
    unfold low reflect at *
    omega

  have block_root_iff {a k : ℕ} (ha : 4 ≤ a) (hk : k < 10^a/2) :
      k*(k+1) ≡ pure a [MOD 10^a] ↔
      k = low (10^a) (pure a) ∨ k = low (10^a) (mixed a) := by
    have hM : 0 < 10 ^ a := by positivity
    constructor
    · intro hr
      rcases four_roots ha (by omega) hr with h | h | h | h
      · exact Or.inl (low_of_pair (pure_lt ha) hk (Or.inl h))
      · exact Or.inl (low_of_pair (pure_lt ha) hk (Or.inr h))
      · exact Or.inr (low_of_pair (mixed_lt a) hk (Or.inl h))
      · exact Or.inr (low_of_pair (mixed_lt a) hk (Or.inr h))
    · rintro (rfl | rfl)
      · exact low_root (pure_lt ha) (pure_is_root ha)
      · exact low_root (mixed_lt a) (mixed_is_root ha)

  have diff_local {p a M u : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hu : u < M)
      (hpu : p ∣ u) (hpM : p ∣ M) : ¬ u ≡ reflect M u [MOD p^a] := by
    intro h
    have hd : p ∣ p ^ a := dvd_pow_self p (Nat.ne_of_gt ha)
    have hv := (h.dvd_iff hd).mp hpu
    have hx : p ∣ (reflect M u + u) := dvd_add hv hpu
    have hg : p ∣ (reflect M u + u) + 1 := by rw [reflect_eq hu]; exact hpM
    have h1 : p ∣ 1 := (Nat.dvd_add_right hx).mp hg
    exact hp.not_dvd_one h1

  have low_distinct {a : ℕ} (ha : 4 ≤ a) :
      low (10^a) (pure a) ≠ low (10^a) (mixed a) := by
    have hu := pure_lt ha
    have hm := mixed_lt a
    obtain ⟨hM,h20,_⟩ := scale_facts ha
    have hd : 20 ∣ pure a := dvd_mul_of_dvd_right h20 _
    have h2 := diff_local (p := 2) (a := a) (by decide) (by omega) hu
        (dvd_trans (by decide : 2 ∣ 20) hd)
        (hM ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 20) _)
    have h5 := diff_local (p := 5) (a := a) (by decide) (by omega) hu
        (dvd_trans (by decide : 5 ∣ 20) hd)
        (hM ▸ dvd_mul_of_dvd_left (by decide : 5 ∣ 20) _)
    obtain ⟨hm2,hm5⟩ := mixed_mod a
    have ne₁ : mixed a ≠ pure a := fun e => h5 (e ▸ hm5)
    have ne₂ : mixed a ≠ reflect (10^a) (pure a) := fun e => h2 (e ▸ hm2.symm)
    unfold low reflect at *
    omega

  let blockRoots (a : ℕ) : Finset ℕ :=
    (Finset.Ico (scale a) (10^a/2)).filter (fun k => k*(k+1) ≡ pure a [MOD 10^a])

  have block_count {a : ℕ} (ha : 4 ≤ a) :
      (blockRoots a).card =
      (if scale a ≤ low (10^a) (pure a) then 1 else 0) +
      (if scale a ≤ low (10^a) (mixed a) then 1 else 0) := by
    let u := low (10^a) (pure a)
    let v := low (10^a) (mixed a)
    have huv : u ≠ v := low_distinct ha
    obtain ⟨hf,_,_⟩ := scale_facts ha
    have even : 2 ∣ 10^a := hf ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 20) _
    have hu : u < 10^a/2 := low_lt_half (pure_lt ha) even
    have hv : v < 10^a/2 := low_lt_half (mixed_lt a) even
    have heq : blockRoots a = ({u,v} : Finset ℕ).filter (fun k => scale a ≤ k) := by
      ext k
      simp only [blockRoots, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo,hhi⟩,hr⟩
        exact ⟨(block_root_iff ha hhi).mp hr,hlo⟩
      · rintro ⟨h, hlo⟩
        have hhi : k < 10^a/2 := h.elim (fun e => e ▸ hu) (fun e => e ▸ hv)
        exact ⟨⟨hlo,hhi⟩,(block_root_iff ha hhi).mpr h⟩
    change (blockRoots a).card = (if scale a ≤ u then 1 else 0) + (if scale a ≤ v then 1 else 0)
    rw [heq]
    by_cases h₁ : scale a ≤ u <;> by_cases h₂ : scale a ≤ v <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h₁, h₂, huv]

  -- The periodic pure contribution.
  have low_iff_sector {q x : ℕ} (hq : 0 < q) (hx : x < 20*q) :
      q ≤ low (20*q) x ↔ 1 ≤ x/q ∧ x/q < 19 := by
    dsimp only [low]
    rw [le_min_iff,Nat.le_div_iff_mul_le hq,Nat.div_lt_iff_lt_mul hq,one_mul]
    unfold reflect
    omega

  have pure_indicator {a : ℕ} (ha : 4 ≤ a) :
      10^a/20 ≤ low (10^a) (pure a) ↔ ¬(a%20=7 ∨ a%20=16) := by
    obtain ⟨hM,_,hq⟩ := scale_facts ha
    have hx := pure_lt ha
    rw [hM] at hx
    change scale a ≤ low (10^a) (pure a) ↔ _
    rw [hM,low_iff_sector hq hx]
    simp only [pure,Nat.mul_div_cancel _ hq]
    have hr : residue a = (9*(a%20)+16)%20 := by
      calc
        _ = (9*a-4+20)%20 := (Nat.add_mod_right _ _).symm
        _ = (9*a+16)%20 := by congr 1; omega
        _ = _ := ((Nat.mod_modEq a 20).mul_left 9 |>.add_right 16).symm
    rw [hr]
    exact (by decide : ∀ r : Fin 20, (1 ≤ (9*r.val+16)%20 ∧ (9*r.val+16)%20<19) ↔
      ¬(r.val=7 ∨ r.val=16)) ⟨a%20,Nat.mod_lt _ (by decide)⟩

  -- Recovering the mixed contribution from two digits.
  let idem (a : ℕ) : ℕ := (Nat.chineseRemainder (cop a) 0 1).val

  have idem_mod (a : ℕ) : idem a ≡ 0 [MOD 2^a] ∧ idem a ≡ 1 [MOD 5^a] :=
    (Nat.chineseRemainder (cop a) 0 1).property

  have idem_lt (a : ℕ) : idem a < 10^a := by
    rw [← factor a]
    exact Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by positivity)

  have idem_lift (a : ℕ) : idem (a+1) % 10^a = idem a := by
    have h : idem (a+1) ≡ idem a [MOD 10^a] := by
      rw [← factor a, ← Nat.modEq_and_modEq_iff_modEq_mul (cop a)]
      exact ⟨((idem_mod (a+1)).1.of_dvd (pow_dvd_pow 2 (by omega))).trans (idem_mod a).1.symm,
        ((idem_mod (a+1)).2.of_dvd (pow_dvd_pow 5 (by omega))).trans (idem_mod a).2.symm⟩
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (idem_lt a)] using h

  have prime_scales {a : ℕ} (ha : 4 ≤ a) :
      2^a ∣ 4*scale a ∧ 5^a ∣ 5*scale a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    have q : scale (4+k) = 500*10^k := by
      unfold scale
      rw [pow_add,show (10:ℕ)^4=500*20 by decide]
      rw [show 500*20*10^k = (500*10^k)*20 by ring,Nat.mul_div_cancel _ (by decide)]
    rw [q,pow_add,pow_add,← factor k]
    exact ⟨⟨125*5^k,by ring⟩,⟨4*2^k,by ring⟩⟩

  have mixed_add_idem {a : ℕ} (ha : 4 ≤ a) :
      mixed a + idem a ≡ (a+4)*scale a [MOD 10^a] := by
    let q := scale a
    obtain ⟨hM,_,_⟩ := scale_facts ha
    obtain ⟨d₂,d₅⟩ := prime_scales ha
    have m₂ : 2^a ∣ 10^a := factor a ▸ dvd_mul_right _ _
    have m₅ : 5^a ∣ 10^a := factor a ▸ dvd_mul_left _ _
    have raw : pure a ≡ (9*a-4)*q [MOD 10^a] := by
      rw [hM]
      exact (Nat.mod_modEq (9*a-4) 20).mul_right' _
    have rot : (9*a-4)*q ≡ (a+4)*q [MOD 2^a] :=
      ((show 9*a-4 ≡ a+4 [MOD 4] by unfold Nat.ModEq; omega).mul_right' q).of_dvd d₂
    have zero5 : (9*a-4)*q+(a+4)*q ≡ 0 [MOD 5^a] := by
      rw [← Nat.add_mul,show 9*a-4+(a+4)=10*a by omega,Nat.modEq_zero_iff_dvd]
      exact d₅.trans ⟨2*a,by dsimp [q]; ring⟩
    have h5 : pure a + (a+4)*q ≡ 0 [MOD 5^a] :=
      ((raw.of_dvd m₅).add_right _).trans zero5
    have href : pure a + (reflect (10^a) (pure a)+1) = 10^a := by
      have h := reflect_eq (pure_lt ha)
      omega
    have refl5 : reflect (10^a) (pure a)+1 ≡ (a+4)*q [MOD 5^a] := by
      apply Nat.ModEq.add_left_cancel' (pure a)
      rw [href]
      exact (Nat.modEq_zero_iff_dvd.mpr m₅).trans h5.symm
    rw [← factor a, ← Nat.modEq_and_modEq_iff_modEq_mul (cop a)]
    have coord₂ : mixed a + idem a ≡ pure a [MOD 2^a] := by
      simpa only [Nat.add_zero] using ((mixed_mod a).1.add (idem_mod a).1)
    exact ⟨coord₂.trans
      ((raw.of_dvd m₂).trans rot), ((mixed_mod a).2.add (idem_mod a).2).trans refl5⟩

  have idem_not_on_grid {a : ℕ} (ha : 4 ≤ a) : idem a % scale a ≠ 0 := by
    obtain ⟨_,h20,_⟩ := scale_facts ha
    have hq : 5 ∣ scale a := (by decide : 5 ∣ 20).trans h20
    have h5 : 5 ∣ 5^a := by simpa only [pow_one] using (pow_dvd_pow 5 (by omega : 1≤ a))
    intro hz
    have he := hq.trans (Nat.dvd_of_mod_eq_zero hz)
    have bad := (Nat.modEq_zero_iff_dvd.mpr he).symm.trans ((idem_mod a).2.of_dvd h5)
    exact (by decide : ¬ (0 ≡ 1 [MOD 5])) bad

  have sector_test {x y q a : ℕ} (hq : 0< q) (hx : x<20*q) (hy : y<20*q)
      (hoff : y%q ≠ 0) (h : x+y ≡ (a+4)*q [MOD 20*q]) :
      q ≤ low (20*q) x ↔ ¬(y/q=(a+3)%20 ∨ y/q=(a+4)%20) := by
    have dx : q ∣ x+y := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_left q 20)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q _)))
    have xlt := Nat.mod_lt x hq
    have ylt := Nat.mod_lt y hq
    have rem0 : (x%q + y%q)%q=0 := by rw [← Nat.add_mod, Nat.mod_eq_zero_of_dvd dx]
    have rem : x%q+y%q=q := by
      by_cases hl : x%q+y%q < q
      · rw [Nat.mod_eq_of_lt hl] at rem0; omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x%q+y%q),Nat.mod_eq_of_lt (by omega)] at rem0
        omega
    have sum : x+y = (x/q+y/q+1)*q := by
      calc
        x+y = (x%q+q*(x/q))+(y%q+q*(y/q)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = (x%q+y%q)+(x/q+y/q)*q := by ring
        _ = _ := by rw [rem]; ring
    rw [sum] at h
    have hr := Nat.ModEq.mul_right_cancel' hq.ne' h
    have hr' : x/q+y/q ≡ a+3 [MOD 20] := Nat.ModEq.add_right_cancel' 1 hr
    rw [low_iff_sector hq hx,← (show (x/q+y/q)%20=(a+3)%20 from hr'),← (show (x/q+y/q+1)%20=(a+4)%20 from hr)]
    exact (by decide : ∀ i j : Fin 20, (1≤ i.val ∧ i.val<19) ↔
      ¬(j.val=(i.val+j.val)%20 ∨ j.val=(i.val+j.val+1)%20))
      ⟨x/q,(Nat.div_lt_iff_lt_mul hq).mpr hx⟩ ⟨y/q,(Nat.div_lt_iff_lt_mul hq).mpr hy⟩

  have mixed_indicator_sector {a : ℕ} (ha : 4 ≤ a) :
      scale a ≤ low (10^a) (mixed a) ↔
        ¬(idem a/scale a=(a+3)%20 ∨ idem a/scale a=(a+4)%20) := by
    obtain ⟨hm,_,hq⟩ := scale_facts ha
    have hx := mixed_lt a
    have hy := idem_lt a
    have h := mixed_add_idem ha
    rw [hm] at hx hy h ⊢
    exact sector_test hq hx hy (idem_not_on_grid ha) h

  let newest (a : ℕ) : ℕ := idem a / 10^(a-1)

  have sector_digits {a : ℕ} (ha : 4 ≤ a) :
      idem a / scale a = 2*newest a + if 5 ≤ newest (a-1) then 1 else 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤ a by omega)
    let v := idem (2+k) / 10^k
    have hscale : scale (2+k) = 10^k*5 := by
      unfold scale
      rw [pow_add,show 10^2*10^k=(10^k*5)*20 by ring,Nat.mul_div_cancel _ (by decide)]
    have hv : newest (2+k) = v/10 := by
      dsimp only [newest,v]
      rw [show 2+k-1=k+1 by omega,pow_succ,Nat.div_div_eq_div_mul]
    have hp : newest (2+k-1) = v%10 := by
      change idem (2+k-1)/10^(2+k-1-1) = (idem (2+k)/10^k)%10
      rw [show 2+k-1=k+1 by omega,show k+1-1=k by omega,← Nat.mod_mul_right_div_self,
        ← pow_succ,show 2+k=k+1+1 by omega,idem_lift]
    rw [hscale,← Nat.div_div_eq_div_mul,hv,hp]
    change v/5=2*(v/10)+if 5≤ v%10 then 1 else 0
    split_ifs <;> omega

  have mixed_indicator_digits {a : ℕ} (ha : 4 ≤ a) :
      let s := 2*newest a + if 5 ≤ newest (a-1) then 1 else 0
      scale a ≤ low (10^a) (mixed a) ↔ ¬(s=(a+3)%20 ∨ s=(a+4)%20) := by
    simpa only [sector_digits ha] using mixed_indicator_sector ha

  intro a ha
  change (blockRoots a).card = (if a%20=7 ∨ a%20=16 then 0 else 1) +
    (if (2*newest a + (if 5 ≤ newest (a-1) then 1 else 0)) = (a+3)%20 ∨
        (2*newest a + (if 5 ≤ newest (a-1) then 1 else 0)) = (a+4)%20 then 0 else 1)
  rw [block_count ha]
  have hp : scale a ≤ low (10^a) (pure a) ↔ ¬(a%20=7 ∨ a%20=16) := pure_indicator ha
  have hm : scale a ≤ low (10^a) (mixed a) ↔
      ¬((2*newest a + (if 5 ≤ newest (a-1) then 1 else 0)) = (a+3)%20 ∨
        (2*newest a + (if 5 ≤ newest (a-1) then 1 else 0)) = (a+4)%20) :=
    mixed_indicator_digits ha
  simp only [hp, hm, ite_not]

end OMA.DecimalCRT

end

section

open Filter Topology

namespace OMA.DecimalCount

private theorem idx_top : Tendsto (fun n : ℕ => Nat.log 10 (n / 5)) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (5 * 10 ^ k)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 10) (by omega)

private theorem bracket {n : ℕ} (hn : 5 ≤ n) :
    5 * 10 ^ Nat.log 10 (n / 5) ≤ n ∧ n < 5 * 10 ^ (Nat.log 10 (n / 5) + 1) := by
  have h := Nat.pow_log_le_self 10 (x := n / 5) (by omega)
  have h' := Nat.lt_pow_succ_log_self (b := 10) (by decide) (n / 5)
  omega

private theorem log_slope :
    Tendsto (fun n : ℕ => Real.log n / (Nat.log 10 (n / 5) : ℝ)) atTop (𝓝 (Real.log 10)) := by
  let idx (n : ℕ) := Nat.log 10 (n / 5)
  have idxtop : Tendsto idx atTop atTop := idx_top
  have bounds {n : ℕ} (hn : 5 ≤ n) : 5 * 10 ^ idx n ≤ n ∧ n < 5 * 10 ^ (idx n + 1) := bracket hn
  have top : Tendsto (fun n => (idx n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.2 idxtop
  have err : Tendsto (fun n => (2 * Real.log 10) / (idx n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n : ℕ => Real.log n / (idx n : ℝ))
    (tendsto_const_nhds (x := Real.log 10))
    (show Tendsto (fun n => Real.log 10 + (2 * Real.log 10) / (idx n : ℝ)) atTop _ from
      by simpa using (tendsto_const_nhds (x := Real.log 10)).add err)
  · filter_upwards [eventually_ge_atTop 5, idxtop.eventually (eventually_ge_atTop 1)] with n hn hi
    have hi' : (0 : ℝ) < idx n := by exact_mod_cast (show 0 < idx n by omega)
    have lower : 10 ^ idx n ≤ n := by have := (bounds hn).1; omega
    have hr : (10 : ℝ) ^ idx n ≤ n := by exact_mod_cast lower
    have hl := Real.log_le_log (by positivity : 0 < (10 : ℝ) ^ idx n) hr
    rw [Real.log_pow] at hl
    exact (le_div_iff₀ hi').2 (by linarith)
  · filter_upwards [eventually_ge_atTop 5, idxtop.eventually (eventually_ge_atTop 1)] with n hn hi
    have hi' : (0 : ℝ) < idx n := by exact_mod_cast (show 0 < idx n by omega)
    have upper : n ≤ 10 ^ (idx n + 2) := by
      have := (bounds hn).2
      rw [show idx n + 2 = (idx n + 1) + 1 by omega, pow_succ]
      omega
    have hr : (n : ℝ) ≤ (10 : ℝ) ^ (idx n + 2) := by exact_mod_cast upper
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hr
    rw [Real.log_pow] at hl
    push_cast at hl
    rw [div_le_iff₀ hi']
    field_simp
    nlinarith

theorem endpoint_interpolation (f : ℕ → ℕ) (mono : Monotone f) (L : ℝ)
    (h : Tendsto (fun k : ℕ => (f (5 * 10 ^ k - 1) : ℝ) / k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop (𝓝 (L / Real.log 10)) := by
  let idx (n : ℕ) := Nat.log 10 (n / 5)
  have idxtop : Tendsto idx atTop atTop := idx_top
  have bounds {n : ℕ} (hn : 5 ≤ n) : 5 * 10 ^ idx n ≤ n ∧ n < 5 * 10 ^ (idx n + 1) := bracket hn
  let endpoint (k : ℕ) := 5 * 10 ^ k - 1
  have top : Tendsto (fun n => (idx n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.2 idxtop
  have one : Tendsto (fun n => 1 + 1 / (idx n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop top : Tendsto (fun n => (1 : ℝ) / idx n) _ (𝓝 0))
  have shifted := (h.comp ((tendsto_add_atTop_nat 1).comp idxtop)).mul one
  have upper : Tendsto (fun n => (f (endpoint (idx n + 1)) : ℝ) / idx n) atTop (𝓝 L) := by
    rw [mul_one] at shifted
    apply shifted.congr'
    filter_upwards [idxtop.eventually (eventually_ge_atTop 1)] with n hi
    have hi' : (0 : ℝ) < idx n := by exact_mod_cast (show 0 < idx n by omega)
    change (f (endpoint (idx n + 1)) : ℝ) / (↑(idx n + 1) : ℝ) * _ = _
    push_cast
    field_simp
  have mid : Tendsto (fun n => (f n : ℝ) / idx n) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp idxtop) upper
    · filter_upwards [eventually_ge_atTop 5] with n hn
      have hnat : endpoint (idx n) ≤ n := by have := (bounds hn).1; unfold endpoint; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast mono hnat) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 5] with n hn
      have hnat : n ≤ endpoint (idx n + 1) := by have := (bounds hn).2; unfold endpoint; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast mono hnat) (Nat.cast_nonneg _)
  apply (mid.div log_slope (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne').congr'
  filter_upwards [idxtop.eventually (eventually_ge_atTop 1)] with n hi
  have hn : (idx n : ℝ) ≠ 0 := by exact_mod_cast (show idx n ≠ 0 by omega)
  change ((f n : ℝ) / idx n) / (Real.log n / idx n) = _
  field_simp

end OMA.DecimalCount

end

section

open Filter Topology Finset

namespace OMA.DecimalMean

private theorem pure_twenty (a : ℕ) :
    (∑ j ∈ range 20, if (a+j)%20=7 ∨ (a+j)%20=16 then 0 else 1 : ℕ)=18 := by
  have table : ∀ r : Fin 20,
      (∑ j ∈ range 20, if (r.val+j)%20=7 ∨ (r.val+j)%20=16 then 0 else 1 : ℕ)=18 := by decide
  simpa only [Nat.mod_add_mod] using table ⟨a%20,Nat.mod_lt _ (by decide)⟩

private theorem bounded_from_twenty (F : ℕ → ℝ) (period : ∀ m ≥ 2, F (m+20)=F m) :
    ∃ M : ℝ, ∀ m, |F m| ≤ M := by
  refine ⟨∑ i ∈ range 22, |F i|,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 22
    · exact single_le_sum (fun i _ => abs_nonneg (F i)) (mem_range.mpr small)
    · have hper := period (m-20) (by omega)
      rw [show m-20+20=m by omega] at hper
      rw [hper]
      exact ih _ (by omega)

/-- With a mixed-root miss at exponent `a` counted by `bad a`, the endpoint of exponent
`m+1` is `5*10^m-1`. Each transition to the next endpoint therefore uses `bad (m+2)`. -/
theorem endpoint_mean (C bad : ℕ → ℕ) (f : ℝ) (hbad : ∀ a, bad a ≤ 1)
    (row : ∀ m ≥ 2, C (m+1)+bad (m+2) = C m+1+
      (if (m+2)%20=7 ∨ (m+2)%20=16 then 0 else 1))
    (freq : Tendsto (fun m : ℕ => (∑ a ∈ range m, (bad a:ℝ))/(m:ℝ)) atTop (𝓝 f)) :
    Tendsto (fun m : ℕ => (C m:ℝ)/(m:ℝ)) atTop (𝓝 (19/10-f)) := by
  let p (a : ℕ) := if a%20=7 ∨ a%20=16 then (0:ℕ) else 1
  let S (m : ℕ) := ∑ a ∈ range m, (bad a:ℝ)
  let F (m : ℕ) := (C m:ℝ)+S (m+2)-(19/10)*(m:ℝ)
  have step (m : ℕ) (hm : 2 ≤ m) : F (m+1)=F m+(p (m+2):ℝ)-9/10 := by
    have rr : C (m+1)+bad (m+2)=C m+1+p (m+2) := row m hm
    have r : (C (m+1):ℝ)+bad (m+2)=C m+1+(p (m+2):ℝ) := by exact_mod_cast rr
    dsimp only [F,S]
    rw [show m+1+2=m+2+1 by omega,sum_range_succ _ (m+2),Nat.cast_add,Nat.cast_one]
    linarith
  have block (m t : ℕ) (hm : 2 ≤ m) :
      F (m+t)=F m+(∑ j ∈ range t,(p ((m+2)+j):ℝ))-(9/10)*(t:ℝ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc,step (m+t) (by omega),ih,sum_range_succ,Nat.cast_add,Nat.cast_one,
        show m+t+2=(m+2)+t by omega]
      ring
  have period (m : ℕ) (hm : 2 ≤ m) : F (m+20)=F m := by
    have hp : (∑ j ∈ range 20, p ((m+2)+j))=18 := pure_twenty _
    have hp' : (∑ j ∈ range 20, (p ((m+2)+j):ℝ))=18 := by exact_mod_cast hp
    rw [block m 20 hm,hp']
    ring
  obtain ⟨M,hM⟩ := bounded_from_twenty F period
  let D (m : ℕ) := (C m:ℝ)+S m-(19/10)*(m:ℝ)
  have hD (m : ℕ) : |D m| ≤ M+2 := by
    have hh : D m=F m-((bad m:ℝ)+bad (m+1)) := by simp [D,F,S,sum_range_succ]; ring
    have ha : (bad m:ℝ) ≤ 1 := by exact_mod_cast hbad m
    have hb : (bad (m+1):ℝ) ≤ 1 := by exact_mod_cast hbad (m+1)
    rw [hh]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (show 0≤(bad m:ℝ)+bad (m+1) by positivity)]
    linarith [hM m]
  have dsmall : Tendsto (fun m : ℕ => ‖D m/(m:ℝ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat (M+2))
    intro m
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (m:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (hD m) (by positivity)
  have t := ((tendsto_zero_iff_norm_tendsto_zero.mpr dsmall).add
    (tendsto_const_nhds (x:=(19/10:ℝ)))).sub freq
  have t' : Tendsto (fun m : ℕ => D m/(m:ℝ)+19/10-(∑ a ∈ range m,(bad a:ℝ))/(m:ℝ)) atTop
      (𝓝 (19/10-f)) := by simpa only [zero_add] using t
  apply t'.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hpos : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  dsimp [D,S]
  field_simp
  ring

end OMA.DecimalMean

end

section

open Filter Topology Finset

namespace OMA.DecimalMean

theorem endpoint_membership (m k : ℕ) :
    (5*10^m-1 < k ∧ k ≤ 5*10^(m+1)-1) ↔
      (10^(m+1) ≤ 2*k ∧ 2*k < 10^(m+2)) := by
  have hp : 0<10^m := by positivity
  simp only [pow_succ]
  omega

theorem endpoint_count_from_misses (count : ℕ → ℕ) (miss : ℕ → Prop) [DecidablePred miss]
    (f : ℝ)
    (row : ∀ m ≥ 2, count (5*10^(m+1)-1) + (if miss (m+2) then 1 else 0) =
      count (5*10^m-1)+1+(if (m+2)%20=7 ∨ (m+2)%20=16 then 0 else 1))
    (freq : Tendsto (fun m : ℕ => (((range m).filter miss).card:ℝ)/(m:ℝ)) atTop (𝓝 f)) :
    0 < 19/10-f ∧ Tendsto (fun m : ℕ => (count (5*10^m-1):ℝ)/(m:ℝ)) atTop (𝓝 (19/10-f)) := by
  let bad (a : ℕ) : ℕ := if miss a then 1 else 0
  have bound (a : ℕ) : bad a ≤ 1 := by dsimp [bad]; split_ifs <;> decide
  have fbound : f ≤ 1 := le_of_tendsto' freq fun m => by
    by_cases h : m=0
    · simp [h]
    · apply (div_le_iff₀ (show (0:ℝ)< m by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
      rw [one_mul]
      exact_mod_cast ((card_filter_le (range m) miss).trans_eq (card_range m))
  refine ⟨by linarith, endpoint_mean (fun m => count (5*10^m-1)) bad f bound row ?_⟩
  simpa [bad] using freq

end OMA.DecimalMean

end

section

open Finset Filter Topology

namespace OMA.DecimalParity

private theorem double_mod (b j : ℕ) (hj : j≤1) : (2*b+j)%20 = 2*(b%10)+j := by
  have h : 2*(b%10)+j ≡ 2*b+j [MOD 20] := ((Nat.mod_modEq b 10).mul_left' 2).add_right j
  have t := Nat.mod_lt b (by decide : 0<10)
  change (2*(b%10)+j)%20 = (2*b+j)%20 at h
  exact h.symm.trans (Nat.mod_eq_of_lt (by omega))

theorem frequency_from_parity (digit : ℕ → ℕ) :
    let miss (a : ℕ) : Prop :=
      let s := 2*digit a + if 5 ≤ digit (a-1) then 1 else 0
      s=(a+3)%20 ∨ s=(a+4)%20
    let oddMiss (a : ℕ) : Prop := a%2=1 ∧ digit a = (a/2+2)%10
    let evenMiss (a : ℕ) : Prop := a%2=0 ∧ digit a = (a/2 + if 5≤ digit (a-1) then 1 else 2)%10
    (∃ r : ℝ, Tendsto (fun m : ℕ => (((range m).filter oddMiss).card:ℝ)/m) atTop (𝓝 r)) →
    (∃ r : ℝ, Tendsto (fun m : ℕ => (((range m).filter evenMiss).card:ℝ)/m) atTop (𝓝 r)) →
    ∃ r : ℝ, Tendsto (fun m : ℕ => (((range m).filter miss).card:ℝ)/m) atTop (𝓝 r) := by
  intro miss oddMiss evenMiss ho he
  have miss_odd (b : ℕ) : miss (2*b+1) ↔ digit (2*b+1)=(b+2)%10 := by
    dsimp only [miss]
    rw [show 2*b+1+3 = 2*(b+2)+0 by omega,show 2*b+1+4=2*(b+2)+1 by omega,
      double_mod _ 0 (by decide), double_mod _ 1 (by decide)]
    split_ifs <;> omega

  have miss_even (b : ℕ) : miss (2*b) ↔
      digit (2*b)=(b + if 5≤ digit (2*b-1) then 1 else 2)%10 := by
    dsimp only [miss]
    rw [show 2*b+3=2*(b+1)+1 by omega,show 2*b+4=2*(b+2)+0 by omega,
      double_mod _ 1 (by decide),double_mod _ 0 (by decide)]
    split_ifs <;> omega

  have miss_iff_parity (a : ℕ) : miss a ↔ oddMiss a ∨ evenMiss a := by
    by_cases h : a%2=1
    · have eq : a=2*(a/2)+1 := by omega
      have ho := miss_odd (a/2)
      rw [← eq] at ho
      simpa only [oddMiss,evenMiss,h,one_ne_zero,false_and,or_false,true_and] using ho
    · have h' : a%2=0 := by omega
      have eq : a=2*(a/2) := by omega
      have he := miss_even (a/2)
      rw [← eq] at he
      simpa only [oddMiss,evenMiss,h',zero_ne_one,false_and,false_or,true_and] using he

  have parity_count (m : ℕ) : ((range m).filter miss).card =
      ((range m).filter oddMiss).card + ((range m).filter evenMiss).card := by
    have un : (range m).filter miss = (range m).filter oddMiss ∪ (range m).filter evenMiss := by
      ext a
      simp only [mem_union,mem_filter,miss_iff_parity]
      tauto
    have hd : Disjoint ((range m).filter oddMiss) ((range m).filter evenMiss) := by
      apply Finset.disjoint_left.mpr
      intro a ho he
      have ho' := (mem_filter.mp ho).2.1
      have he' := (mem_filter.mp he).2.1
      omega
    rw [un,card_union_of_disjoint hd]
  obtain ⟨r,hr⟩ := ho
  obtain ⟨t,ht⟩ := he
  refine ⟨r+t,(hr.add ht).congr (fun m => ?_)⟩
  rw [parity_count,Nat.cast_add,add_div]

end OMA.DecimalParity

end

section

open Filter Topology Finset OMA.S_oeis_a054465

namespace OMA.R_oeis_a054465_R1

/-- Frequency of a prescribed current digit at odd digit positions, counted per exponent. -/
def H1 : Prop :=
  let e (j : ℕ) : ℕ :=
    (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
  let digit (j : ℕ) := e j / 10 ^ (j - 1)
  ∃ r : ℝ, Tendsto (fun n : ℕ => (((range n).filter
    (fun a => a % 2 = 1 ∧ digit a = (a / 2 + 2) % 10)).card : ℝ) / n) atTop (𝓝 r)

/-- Frequency of a prescribed digit at even positions, selected by the preceding digit. -/
def H2 : Prop :=
  let e (j : ℕ) : ℕ :=
    (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
  let digit (j : ℕ) := e j / 10 ^ (j - 1)
  ∃ r : ℝ, Tendsto (fun n : ℕ => (((range n).filter
    (fun a => a % 2 = 0 ∧ digit a = (a / 2 + if 5 ≤ digit (a-1) then 1 else 2) % 10)).card : ℝ) / n)
    atTop (𝓝 r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054465.main := by
  intro ho he
  let e (j : ℕ) : ℕ :=
    (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
  let digit (j : ℕ) := e j / 10 ^ (j - 1)
  let miss (a : ℕ) : Prop :=
    let s := 2 * digit a + if 5 ≤ digit (a - 1) then 1 else 0
    s = (a+3)%20 ∨ s = (a+4)%20
  obtain ⟨f,hf⟩ := OMA.DecimalParity.frequency_from_parity digit ho he
  have freq : Tendsto (fun n : ℕ => (((range n).filter miss).card : ℝ)/n) atTop (𝓝 f) := hf
  have row (m : ℕ) (hm : 2 ≤ m) :
      count (5*10^(m+1)-1) + (if miss (m+2) then 1 else 0) =
        count (5*10^m-1) + 1 + (if (m+2)%20=7 ∨ (m+2)%20=16 then 0 else 1) := by
    rw [OMA.DecimalStructure.count_decimal_succ OMA.DecimalStructure.isTerm_iff_modEq hm,
      OMA.DecimalCRT.primitive_block_count (a := m+2) (by omega)]
    change count (5*10^m-1) + ((if (m+2)%20=7 ∨ (m+2)%20=16 then 0 else 1) +
      (if miss (m+2) then 0 else 1)) + (if miss (m+2) then 1 else 0) = _
    split_ifs <;> omega
  obtain ⟨hpos, hlim⟩ := OMA.DecimalMean.endpoint_count_from_misses count miss f row freq
  have hs := OMA.DecimalCount.endpoint_interpolation count OMA.DecimalStructure.count_monotone
    (19/10 - f) hlim
  let C := (19/10 - f)/Real.log 10
  have cpos : 0 < C := div_pos hpos (Real.log_pos (by norm_num))
  refine ⟨C,cpos,?_⟩
  have t := hs.div_const C
  rw [show ((19/10-f)/Real.log 10)/C=1 from div_self cpos.ne'] at t
  exact t.congr (fun n => by change ((count n : ℝ)/Real.log n)/C = _; rw [div_div,mul_comm])

end OMA.R_oeis_a054465_R1

end
