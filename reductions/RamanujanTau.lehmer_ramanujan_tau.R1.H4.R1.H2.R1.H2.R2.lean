import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1

/-!
A prime coefficient congruence and the remaining progression in Lehmer's conjecture.
The congruence follows by writing the weight-twelve Eisenstein identity in terms of
the cube of the nonconstant part of E₄. The finite calculation uses the Euler
pentagonal number theorem in the ancestor reduction.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2

open RamanujanTau OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1

/-- A prime coefficient of the discriminant, with the denominators cleared. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 3 →
  (39801600 : ℤ) ∣ 600 * τ p -
    (600 + 1382 * (p : ℤ)^7 - 691 * (p : ℤ)^3 - 91 * (p : ℤ)^11)

/-- Nonvanishing on the surviving progression. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1857407 ≤ p → p % 66336 = 66335 → τ p ≠ 0

section

set_option maxRecDepth 4096 in
lemma zero_progression (h : H1) {p : ℕ} (hp : p.Prime) (hlarge : 125000 < p)
    (h691 : p % 691 = 690) (hz : τ p = 0) : p % 66336 = 66335 := by
  obtain ⟨c, he⟩ := h p hp (by omega)
  rw [hz, mul_zero] at he
  have hdiv (m : ℕ) (hm : (m : ℤ) ∣ 39801600) :
      (m : ℤ) ∣ 600 + 1382 * (p : ℤ)^7 - 691 * (p : ℤ)^3 - 91 * (p : ℤ)^11 := by
    exact hm.trans ⟨-c, by linarith only [he]⟩
  have h256 : 600 + 1382*(p : ZMod 256)^7 - 691*(p : ZMod 256)^3 -
      91*(p : ZMod 256)^11 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdiv 256 (by decide))
  have h9 : 600 + 1382*(p : ZMod 9)^7 - 691*(p : ZMod 9)^3 - 91*(p : ZMod 9)^11 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdiv 9 (by decide))
  have t32 : ∀ x : ZMod 256, x.val % 2 = 1 →
      600+1382*x^7-691*x^3-91*x^11 = 0 → x.val % 32 = 31 := by decide +kernel
  have t3 : ∀ x : ZMod 9, 600+1382*x^7-691*x^3-91*x^11 = 0 → x.val % 3 = 2 := by decide +kernel
  have ho : (p : ZMod 256).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256)] using
      (hp.eq_two_or_odd.resolve_left (by omega))
  have h32 := t32 p ho h256
  have h3 := t3 p h9
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256)] at h32
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at h3
  change p ≡ 66335 [MOD (32*3)*691]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (32*3) 691)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3)).mp ⟨h32,h3⟩,h691⟩

lemma sparse_formula (n : ℕ) : (τ (n+1) : ZMod 23) =
    let rootIndex := fun (j : ℕ) => (Nat.sqrt (24*j+1)+1)/6
    let weight23 := fun (j : ℕ) =>
      let t : ℤ := rootIndex j
      if pentagonal t = j ∨ pentagonal (-t) = j then (-1 : ZMod 23)^(rootIndex j) else 0
    let b : ℤ := rootIndex (n/23)
    let indices := (Finset.Icc (-b) b).filter fun k => pentagonal k ≤ n/23
    ∑ k ∈ indices, weight23 (pentagonal k) * weight23 (n-23*pentagonal k) := by
  let rootIndex := fun (j : ℕ) => (Nat.sqrt (24*j+1)+1)/6
  let weight23 := fun (j : ℕ) =>
    let t : ℤ := rootIndex j
    if pentagonal t = j ∨ pentagonal (-t) = j then (-1 : ZMod 23)^(rootIndex j) else 0
  let b : ℤ := rootIndex (n/23)
  let indices := (Finset.Icc (-b) b).filter fun k => pentagonal k ≤ n/23
  change _ = ∑ k ∈ indices, weight23 (pentagonal k) * weight23 (n-23*pentagonal k)
  let term := fun j => weight23 j * weight23 (n-23*j)
  rw [tau_mod23_compute]
  change ∑ j ∈ Finset.range (n/23+1), term j = ∑ k ∈ indices, term (pentagonal k)
  rw [← Finset.sum_image pentagonal_injective.injOn]
  symm
  apply Finset.sum_subset
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by have h := (Finset.mem_filter.mp hi).2; omega)
  · intro j hj hmiss
    have hjle : j ≤ n/23 := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
    have hmono := Nat.sqrt_le_sqrt (show 24*j+1 ≤ 24*(n/23)+1 by omega)
    have bound : (rootIndex j : ℤ) ≤ b := by dsimp [rootIndex, b]; omega
    have hpos : (0 : ℤ) ≤ rootIndex j := Int.natCast_nonneg _
    have hno : ¬ (pentagonal (rootIndex j : ℤ) = j ∨ pentagonal (-(rootIndex j : ℤ)) = j) := by
      rintro (h | h)
      · exact hmiss (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, bound⟩, h.le.trans hjle⟩, h⟩)
      · exact hmiss (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h.le.trans hjle⟩, h⟩)
    change weight23 j * _ = _
    rw [show weight23 j = 0 from if_neg hno, zero_mul]

set_option maxRecDepth 8192 in
lemma five_prime_values :
    (τ 464351 : ZMod 23) = 2 ∧ (τ 663359 : ZMod 23) = -1 ∧
    (τ 928703 : ZMod 23) = -1 ∧ (τ 1194047 : ZMod 23) = -1 ∧
    (τ 1260383 : ZMod 23) = -1 := by
  rw [show 464351 = 464350+1 by rfl, show 663359 = 663358+1 by rfl,
    show 928703 = 928702+1 by rfl, show 1194047 = 1194046+1 by rfl,
    show 1260383 = 1260382+1 by rfl]
  simp only [sparse_formula]
  decide +kernel

end

set_option maxRecDepth 8192 in
lemma first_survivor {p : ℕ} (hp : p.Prime) (hr : p % 66336 = 66335)
    (hz : τ p = 0) : 1857407 ≤ p := by
  by_contra! hlt
  let j : Fin 27 := ⟨p/66336, by omega⟩
  have he : 66336 * j.val + 66335 = p := by dsimp [j]; omega
  let M : ℕ := 5*7*11*13*37*41*47*59*97*233*277*569*863
  have tab : ∀ i : Fin 27,
      (1 < (66336*i.val+66335).gcd M ∧ (66336*i.val+66335).gcd M < 66336*i.val+66335) ∨
      66336*i.val+66335 = 464351 ∨ 66336*i.val+66335 = 663359 ∨
      66336*i.val+66335 = 928703 ∨ 66336*i.val+66335 = 1194047 ∨
      66336*i.val+66335 = 1260383 := by
    decide +kernel
  have hc := tab j
  rw [he] at hc
  rcases hc with ⟨hlo,hhi⟩ | hc
  · exact (Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left p M) hlo hhi) hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := five_prime_values
  have htwo : (0 : ZMod 23) ≠ 2 := by decide
  have hneg : (0 : ZMod 23) ≠ -1 := by decide
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp_all only [Int.cast_zero]

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 p hp hlo h691 _ hz
  have hr := zero_progression h1 hp hlo h691 hz
  exact h2 p hp (first_survivor hp hr hz) hr hz

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2
