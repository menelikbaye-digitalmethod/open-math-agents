import OMAStatements.S_mo_118128

/-!
For positive x > 1, the continued fraction of 1/x acquires one initial zero.
Consequently x and 1/x have exactly the same eventual affine period lengths.
It suffices to exclude a positive rational exponent when 2/r is not an integer.
All admissible positive exponents follow from the identity Möbius map; negative
exponents follow by inversion. Credit: @RGerhardt-Pressmind.
-/
namespace OMA.R_mo_118128_R1

open OMA.S_mo_118128 GenContFract

private theorem inv_stream {x : ℝ} (hx : 1 < x) (t : ℕ) :
    IntFractPair.stream x⁻¹ (t + 1) = IntFractPair.stream x t := by
  have hp : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  have hf : Int.fract x⁻¹ = x⁻¹ :=
    Int.fract_eq_self.mpr ⟨hp.le, inv_lt_one_of_one_lt₀ hx⟩
  induction t with
  | zero => simp [IntFractPair.stream, IntFractPair.of, hf, hp.ne']
  | succ t ih =>
    exact congrArg (fun z : Option (IntFractPair ℝ) => z.bind fun a =>
      if a.fr = 0 then none else some (IntFractPair.of a.fr⁻¹)) ih

private theorem inverse_period {x : ℝ} (hx : 1 < x) (p : ℕ) :
    HasPeriod x⁻¹ p ↔ HasPeriod x p := by
  constructor
  · rintro ⟨base, step, hp, off, h⟩
    refine ⟨fun i => base i + (step i : ℤ), step, hp, off+p-1, ?_⟩
    intro b i
    have idx : off+p-1 + b*p + i.val + 1 = off + (b+1)*p + i.val := by
      rw [Nat.add_mul]
      omega
    have hs := inv_stream hx (off+p-1 + b*p + i.val)
    rw [idx] at hs
    rw [← hs, h]
    push_cast
    congr 1
    ring
  · rintro ⟨base, step, hp, off, h⟩
    refine ⟨base, step, hp, off+1, ?_⟩
    intro b i
    rw [show off+1+b*p+i.val = (off+b*p+i.val)+1 by omega, inv_stream hx, h]

private theorem positive_exponents (hexp : ExponentialTransforms)
    (hnecessary : ∀ r : ℚ, 0 < r → (∃ p, HasPeriod (Real.exp (r : ℝ)) p) →
      ∃ k : ℤ, 2 / r = (k : ℚ)) (r : ℚ) (hr : 0 < r) :
    (∃ p, HasPeriod (Real.exp (r : ℝ)) p) ↔ ∃ k : ℤ, 2 / r = (k : ℚ) := by
  refine ⟨hnecessary r hr, ?_⟩
  rintro ⟨k, hk⟩
  have hkpos : 0 < k := by
    exact_mod_cast (show (0 : ℚ) < k by rw [← hk]; positivity)
  have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hknq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast hkn
  have hn : 0 < k.toNat := by omega
  have hrt : (2 : ℚ) / k.toNat = r := by
    rw [hknq]
    apply (div_eq_iff (by exact_mod_cast hkpos.ne' : (k : ℚ) ≠ 0)).2
    simpa [mul_comm] using ((div_eq_iff hr.ne').1 hk)
  have hreal : (2 : ℝ) / k.toNat = (r : ℝ) := by
    simpa using congrArg (fun z : ℚ => (z : ℝ)) hrt
  obtain ⟨p, base, step, he, _⟩ := hexp k.toNat hn 1 0 0 1 (by decide)
  refine ⟨p, base, step, ?_⟩
  simpa [mobiusTransform, hreal] using he

def H1 : Prop := ExponentialTransforms
def H2 : Prop := TangentTransforms
def H3 : Prop := ∀ r : ℚ, 0 < r → (∃ p, HasPeriod (Real.exp (r : ℝ)) p) →
  ∃ k : ℤ, 2 / r = (k : ℚ)
def H4 : Prop := RationalMultiples

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118128.main := by
  intro h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  intro r hr
  rcases hr.lt_or_gt with hneg | hpos
  · have hh := positive_exponents h1 h3 (-r) (by linarith)
    have hgt : 1 < Real.exp ((-r : ℚ) : ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast neg_pos.mpr hneg)
    have hp (p : ℕ) : HasPeriod (Real.exp (r : ℝ)) p ↔ HasPeriod (Real.exp ((-r : ℚ) : ℝ)) p := by
      simpa [Real.exp_neg] using inverse_period hgt p
    have hi : (∃ k : ℤ, 2 / (-r) = (k : ℚ)) ↔ ∃ k : ℤ, 2 / r = (k : ℚ) := by
      constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k, ?_⟩
      · simpa [div_neg] using congrArg Neg.neg hk
      · simpa [div_neg] using congrArg Neg.neg hk
    exact (exists_congr hp).trans (hh.trans hi)
  · exact positive_exponents h1 h3 r hpos

end OMA.R_mo_118128_R1
