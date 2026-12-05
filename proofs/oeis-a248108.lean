import OMAStatements.S_oeis_a248108

/-!
Specialize David Rusin's parametrization of rational triangles of fixed area,
equation (3) in *Rational Triangles with Equal Area* (1998), to C = -1.
Clearing denominators gives integer sides. Choosing the parameter divisible
by six makes them primitive and yields unbounded square areas.
https://nyjm.albany.edu/j/1998/4-1.html
-/

namespace OMA.Heron248108

open OMA.S_oeis_a248108

set_option maxRecDepth 4096 in
private lemma construct (v y : ℕ) (hv : v ^ 4 = y + 1) (hvpos : 0 < v)
    (hx : 216 ∣ y + 1) :
    IsPrimHeronArea ((6 * v ^ 3 * (4 * y + 5) * (2 * y + 1)) ^ 2) := by
  let p := 12 * (y + 1) * (y + 2) * (4 * y + 5)
  let q := (2 * y + 1) ^ 2 * (16 * y + 17)
  let r := 1 + 96 * (y + 1) ^ 2 + 16 * (y + 1) ^ 3
  have h₁ : p + q = r + 24 * (y + 1) * (2 * y + 1) ^ 2 := by dsimp [p, q, r]; ring
  have h₂ : q + r = p + 2 * (2 * y + 1) ^ 2 * (4 * y + 5) := by dsimp [p, q, r]; ring
  have h₃ : p + r = q + 216 * (y + 1) ^ 2 := by dsimp [p, q, r]; ring
  have hcop : (y + 1).Coprime q := by
    have he : q = 1 + (y + 1) * (4 * (16 * y ^ 2 + 17 * y + 4)) := by dsimp [q]; ring
    rw [he, Nat.coprime_add_mul_left_right]
    simp
  let d := Nat.gcd (Nat.gcd p q) r
  have dp : d ∣ p := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have dq : d ∣ q := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have dr : d ∣ r := Nat.gcd_dvd_right _ _
  have hx₂ : d ∣ 216 * (y + 1) ^ 2 := by
    have hh := dvd_add dp dr
    rw [h₃] at hh
    exact (Nat.dvd_add_iff_right dq).mpr hh
  have hx₃ : d ∣ (y + 1) ^ 3 := by
    apply hx₂.trans
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, by rw [hw]; ring⟩
  refine ⟨by positivity, p, q, r, by dsimp [p]; positivity,
    by dsimp [q]; positivity, by dsimp [r]; positivity, ?_, ?_, ?_,
    Nat.eq_one_of_dvd_coprimes (hcop.pow_left 3) hx₃ dq, ?_⟩
  · rw [h₂]
    exact Nat.lt_add_of_pos_right (by positivity)
  · rw [h₃]
    exact Nat.lt_add_of_pos_right (by positivity)
  · rw [h₁]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have hpow : (v : ℤ) ^ 4 = (y : ℤ) + 1 := by exact_mod_cast hv
    dsimp [p, q, r]
    calc
      _ = 20736 * ((v : ℤ) ^ 4) ^ 3 * (2 * y + 1) ^ 4 * (4 * y + 5) ^ 4 := by ring
      _ = _ := by rw [hpow]; ring

end OMA.Heron248108

theorem OMA.solution : type_of% @OMA.S_oeis_a248108.main := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let v := 6 * (N + 1)
  let y := v ^ 4 - 1
  have hv : 0 < v := by dsimp [v]; positivity
  have he : v ^ 4 = y + 1 := by
    dsimp [y]
    have hp : 0 < v ^ 4 := by positivity
    omega
  have hx : 216 ∣ y + 1 := by
    rw [← he]
    exact ⟨6 * (N + 1) ^ 4, by dsimp [v]; ring⟩
  let u := 6 * v ^ 3 * (4 * y + 5) * (2 * y + 1)
  refine ⟨u ^ 2, ⟨OMA.Heron248108.construct v y he hv hx, u, by ring⟩, ?_⟩
  have hu : v ≤ u := by
    dsimp [u]
    calc
      v ≤ v ^ 3 := Nat.le_self_pow (by decide) v
      _ ≤ _ := by nlinarith only [Nat.zero_le (v ^ 3 * y), Nat.zero_le (v ^ 3 * y ^ 2),
        Nat.zero_le (v ^ 3)]
  have hN : N < v := by dsimp [v]; omega
  exact hN.trans_le (hu.trans (Nat.le_self_pow (by decide) u))
