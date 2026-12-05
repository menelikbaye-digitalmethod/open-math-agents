import OMAStatements.S_oeis_a282095
import Mathlib

/-! Proof of the A282095 conjecture (Mathar): the bases z of coprime x^2 + y^2 = z^3 are exactly A008846. -/

namespace OMA.P_a282095
open OMA.S_oeis_a282095

/-- Part G helper: every unit of the Gaussian integers satisfies u ^ 4 = 1. -/
theorem G_unit_pow_four (u : GaussianInt) (hu : IsUnit u) : u ^ 4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  obtain ⟨a, b⟩ := u
  simp only at hn
  have hn' : a ^ 2 + b ^ 2 = 1 := by linarith
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hb1 : -1 ≤ b := by nlinarith
  have hb2 : b ≤ 1 := by nlinarith
  clear hn hu
  interval_cases a <;> interval_cases b <;> (try norm_num at hn') <;> (ext <;> simp [pow_succ])

/-- Part G (Gaussian integers): a coprime sum of two squares that is an odd cube is the cube of a Gaussian integer. -/
theorem gauss_cube (x y : ℤ) (z : ℤ) (hxy : IsCoprime x y) (hz : Odd z)
    (h : x ^ 2 + y ^ 2 = z ^ 3) :
    ∃ m n : ℤ, x = m ^ 3 - 3 * m * n ^ 2 ∧ y = 3 * m ^ 2 * n - n ^ 3 := by
  set α : GaussianInt := ⟨x, y⟩ with hα
  set β : GaussianInt := ⟨x, -y⟩ with hβ
  have hprod : α * β = (z : GaussianInt) ^ 3 := by
    ext <;> simp [α, β, pow_succ] <;> nlinarith [h]
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨k, hk⟩ := hz
  have hcop : IsCoprime α β := by
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -(4*k^3+6*k^2+3*k) := ⟨_, rfl⟩
    refine ⟨(c : GaussianInt) * (⟨a, -b⟩ : GaussianInt) + β,
      (c : GaussianInt) * (⟨a, b⟩ : GaussianInt), ?_⟩
    subst hk
    ext
    · simp [α, β]
      linear_combination (2 * c) * hab + h + 2 * hc
    · simp [α, β]
      ring
  obtain ⟨d, u, hdu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have h4 : (u : GaussianInt) ^ 4 = 1 := G_unit_pow_four _ u.isUnit
  obtain ⟨w, hw⟩ : ∃ w : GaussianInt, w = u := ⟨_, rfl⟩
  rw [← hw] at hdu h4
  have hγ : (d * w ^ 3) ^ 3 = α := by
    rw [← hdu]
    calc (d * w ^ 3) ^ 3 = d ^ 3 * w * (w ^ 4) ^ 2 := by ring
      _ = d ^ 3 * w := by rw [h4]; ring
  generalize d * w ^ 3 = γ at hγ
  obtain ⟨m, n⟩ := γ
  refine ⟨m, n, ?_, ?_⟩
  · have := congrArg Zsqrtd.re hγ
    simp [α, pow_succ] at this
    linear_combination -this
  · have := congrArg Zsqrtd.im hγ
    simp [α, pow_succ] at this
    linear_combination -this

/-- Primitive odd sums of two nonzero squares. -/
def P (c : ℕ) : Prop :=
  ∃ m n : ℤ, (c : ℤ) = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧ (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
    m ≠ 0 ∧ n ≠ 0

theorem E_parity (m n : ℤ) (h : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) :
    Odd (m ^ 2 + n ^ 2) ∧ Odd (m ^ 2 - 3 * n ^ 2) ∧ Odd (3 * m ^ 2 - n ^ 2) ∧
      Odd (m ^ 2 - n ^ 2) := by
  simp only [Int.odd_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, h1, h2]

theorem E_parity_rev (m n : ℤ) (hg : Int.gcd m n = 1) (hs : Odd (m ^ 2 + n ^ 2)) :
    m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one m with h1 | h1 <;>
  rcases Int.emod_two_eq_zero_or_one n with h2 | h2
  · exfalso
    have : (2:ℤ) ∣ (Int.gcd m n : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
    rw [hg] at this; norm_num at this
  · left; exact ⟨h1, h2⟩
  · right; exact ⟨h1, h2⟩
  · exfalso
    rw [Int.odd_iff] at hs
    simp [pow_two, Int.add_emod, Int.mul_emod, h1, h2] at hs

theorem E_odd_ne_zero {a : ℤ} (h : Odd a) : a ≠ 0 := by
  rintro rfl; simp at h

/-- Part E: A008846 is P. -/
theorem A008846_iff (c : ℕ) : c ∈ A008846 ↔ P c := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    have hT : PythagoreanTriple (p:ℤ) (q:ℤ) (c:ℤ) ∧ Int.gcd (p:ℤ) (q:ℤ) = 1 := by
      refine ⟨?_, ?_⟩
      · unfold PythagoreanTriple
        have : p * p + q * q = c * c := by simpa [pow_two] using h
        exact_mod_cast this
      · rw [Int.gcd_natCast_natCast]; exact hpq
    obtain ⟨m, n, hxy, hz, hg, hpar⟩ := PythagoreanTriple.coprime_classification.mp hT
    have hpz : (0:ℤ) < p := by exact_mod_cast hp
    have hqz : (0:ℤ) < q := by exact_mod_cast hq
    have hm : m ≠ 0 := by
      rintro rfl
      rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2] at hqz; simp at hqz
      · rw [h1] at hpz; simp at hpz
    have hn : n ≠ 0 := by
      rintro rfl
      rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2] at hqz; simp at hqz
      · rw [h1] at hpz; simp at hpz
    refine ⟨m, n, ?_, hg, hpar, hm, hn⟩
    rcases hz with hz | hz
    · exact hz
    · exfalso
      have h0 : (0:ℤ) ≤ c := by positivity
      have := pow_pos (abs_pos.mpr hm) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg n]
  · rintro ⟨m, n, hc, hg, hpar, hm, hn⟩
    obtain ⟨-, hg2⟩ := (PythagoreanTriple.coprime_classification (x := m ^ 2 - n ^ 2)
      (y := 2 * m * n) (z := m ^ 2 + n ^ 2)).mpr ⟨m, n, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hg, hpar⟩
    have hx : m ^ 2 - n ^ 2 ≠ 0 := E_odd_ne_zero (E_parity m n hpar).2.2.2
    have hy : 2 * m * n ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hn
    refine ⟨(m ^ 2 - n ^ 2).natAbs, (2 * m * n).natAbs, Int.natAbs_pos.mpr hx,
      Int.natAbs_pos.mpr hy, hg2, ?_⟩
    have : (((m ^ 2 - n ^ 2).natAbs : ℤ)) ^ 2 + ((2 * m * n).natAbs : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs, hc]; ring
    exact_mod_cast this

theorem E_z_odd (x y z : ℕ) (hco : Nat.Coprime x y) (h : x ^ 2 + y ^ 2 = z ^ 3) : Odd z := by
  rcases Nat.even_or_odd z with ⟨k, hk⟩ | hz
  · exfalso
    rcases Nat.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Nat.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
    · have h2 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
      rw [hco.gcd_eq_one] at h2; omega
    all_goals subst ha hb hk; ring_nf at h; omega
  · exact hz

/-- Part E: every base is in P (uses gauss_cube). -/
theorem bases_P (z : ℕ) (hz : z ∈ bases) : P z := by
  obtain ⟨x, y, hx, hy, hz0, hco, h⟩ := hz
  have hzo : Odd z := E_z_odd x y z hco h
  have hint : (x:ℤ) ^ 2 + (y:ℤ) ^ 2 = (z:ℤ) ^ 3 := by exact_mod_cast h
  obtain ⟨m, n, hxm, hyn⟩ := gauss_cube (x:ℤ) (y:ℤ) (z:ℤ) (Nat.isCoprime_iff_coprime.mpr hco)
    ((Int.odd_coe_nat z).mpr hzo) hint
  have h3 : (z:ℤ) ^ 3 = (m ^ 2 + n ^ 2) ^ 3 := by
    rw [← hint, hxm, hyn]; ring
  have hzeq : (z:ℤ) = m ^ 2 + n ^ 2 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hcop : IsCoprime m n := by
    have h1 : IsCoprime (x:ℤ) (y:ℤ) := Nat.isCoprime_iff_coprime.mpr hco
    rw [hxm, hyn] at h1
    have h2 : IsCoprime (m * (m ^ 2 - 3 * n ^ 2)) (n * (3 * m ^ 2 - n ^ 2)) := by
      convert h1 using 1 <;> ring
    exact h2.of_mul_left_left.of_mul_right_left
  have hg : Int.gcd m n = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hm : m ≠ 0 := by
    rintro rfl
    have : (x:ℤ) = 0 := by rw [hxm]; ring
    omega
  have hn : n ≠ 0 := by
    rintro rfl
    have : (y:ℤ) = 0 := by rw [hyn]; ring
    omega
  have hso : Odd (m ^ 2 + n ^ 2) := hzeq ▸ (Int.odd_coe_nat z).mpr hzo
  exact ⟨m, n, hzeq, hg, E_parity_rev m n hg hso, hm, hn⟩

theorem E_coprime (m n A B : ℤ) (hcop : IsCoprime m n) (hm : m ≠ 0)
    (hpar : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0)
    (hA : A = m ^ 3 - 3 * m * n ^ 2) (hB : B = 3 * m ^ 2 * n - n ^ 3) :
    A ≠ 0 ∧ IsCoprime A B := by
  obtain ⟨hs, h1, -, -⟩ := E_parity m n hpar
  have hA' : A = m * (m ^ 2 - 3 * n ^ 2) := by rw [hA]; ring
  have hA0 : A ≠ 0 := by rw [hA']; exact mul_ne_zero hm (E_odd_ne_zero h1)
  have hid : A ^ 2 + B ^ 2 = (m ^ 2 + n ^ 2) ^ 3 := by rw [hA, hB]; ring
  refine ⟨hA0, isCoprime_of_prime_dvd (fun h => hA0 h.1) ?_⟩
  intro p hp hpA hpB
  have hps : p ∣ m ^ 2 + n ^ 2 := by
    apply hp.dvd_of_dvd_pow (n := 3)
    rw [← hid]
    exact dvd_add (dvd_pow hpA two_ne_zero) (dvd_pow hpB two_ne_zero)
  have hpm : ¬ p ∣ m := by
    intro hpm
    have : p ∣ n ^ 2 := by
      have := dvd_sub hps (dvd_pow hpm two_ne_zero)
      simpa using this
    exact hp.not_isUnit (hcop.isUnit_of_dvd' hpm (hp.dvd_of_dvd_pow this))
  have hpn : ¬ p ∣ n := by
    intro hpn
    have : p ∣ m ^ 2 := by
      have := dvd_sub hps (dvd_pow hpn two_ne_zero)
      simpa using this
    exact hp.not_isUnit (hcop.isUnit_of_dvd' (hp.dvd_of_dvd_pow this) hpn)
  have hp1 : p ∣ m ^ 2 - 3 * n ^ 2 := by
    rw [hA'] at hpA; exact (hp.dvd_or_dvd hpA).resolve_left hpm
  have hp4 : p ∣ 4 * n ^ 2 := by
    have := dvd_sub hps hp1
    have e : m ^ 2 + n ^ 2 - (m ^ 2 - 3 * n ^ 2) = 4 * n ^ 2 := by ring
    rwa [e] at this
  rcases hp.dvd_or_dvd hp4 with h4 | h4
  · have h2 : p ∣ 2 := by
      have e : (4:ℤ) = 2 * 2 := by norm_num
      rw [e] at h4
      exact (hp.dvd_or_dvd h4).elim id id
    obtain ⟨k, hk⟩ := hs
    have h1' : p ∣ 1 := by
      have := dvd_sub hps (dvd_mul_of_dvd_left h2 k)
      have e : m ^ 2 + n ^ 2 - 2 * k = 1 := by rw [hk]; ring
      rwa [e] at this
    exact hp.not_isUnit (isUnit_of_dvd_one h1')
  · exact hpn (hp.dvd_of_dvd_pow h4)

/-- Part E: every element of P is a base (cube m + n i). -/
theorem P_bases (z : ℕ) (hz : P z) : z ∈ bases := by
  obtain ⟨m, n, hzmn, hg, hpar, hm, hn⟩ := hz
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = m ^ 3 - 3 * m * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 3 * m ^ 2 * n - n ^ 3 := ⟨_, rfl⟩
  obtain ⟨hA0, hAB⟩ := E_coprime m n A B hcop hm hpar hA hB
  have hpar' : n % 2 = 0 ∧ m % 2 = 1 ∨ n % 2 = 1 ∧ m % 2 = 0 := by tauto
  obtain ⟨hB0, -⟩ := E_coprime n m (-B) (-A) hcop.symm hn hpar' (by rw [hB]; ring)
    (by rw [hA]; ring)
  replace hB0 : B ≠ 0 := fun h => hB0 (by rw [h]; ring)
  have hid : A ^ 2 + B ^ 2 = (m ^ 2 + n ^ 2) ^ 3 := by rw [hA, hB]; ring
  have hzpos : (0:ℤ) < z := by
    rw [hzmn]
    have := pow_pos (abs_pos.mpr hm) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg n]
  refine ⟨A.natAbs, B.natAbs, Int.natAbs_pos.mpr hA0, Int.natAbs_pos.mpr hB0, by exact_mod_cast hzpos,
    Int.isCoprime_iff_gcd_eq_one.mp hAB, ?_⟩
  have : ((A.natAbs : ℤ)) ^ 2 + ((B.natAbs : ℤ)) ^ 2 = (z : ℤ) ^ 3 := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs, hid, hzmn]
  exact_mod_cast this

theorem final : bases = A008846 := by
  ext c
  rw [A008846_iff]
  exact ⟨bases_P c, P_bases c⟩

end OMA.P_a282095

theorem OMA.solution : type_of% @OMA.S_oeis_a282095.main := OMA.P_a282095.final
