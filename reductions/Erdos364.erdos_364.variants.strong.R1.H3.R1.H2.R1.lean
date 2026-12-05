import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! In the square-adjacent case, a powerful `4*k*(k+1)` forces both smaller
consecutive factors to be powerful except when the even factor is exactly
twice an odd integer. The odd predecessor is a square times a squarefree
cube with squarefree factor congruent to 7 modulo 8, all of whose prime
factors are congruent to 1 or 7 modulo 8. -/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H2_R1

private theorem prime_sq_dvd {n p : ℕ} (hn : n.Powerful) (hp : p.Prime)
    (hd : p ∣ n) : p ^ 2 ∣ n := by
  by_cases hz : n = 0
  · simp [hz]
  · exact hn p (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩)

private theorem powerful_factor_of_scaled_mul {a b s : ℕ} (hc : a.Coprime b)
    (ha : a % 4 ≠ 2) (h : (2 ^ s * a * b).Powerful) : a.Powerful := by
  intro p hp
  obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hp2 : p = 2
  · subst p
    change 4 ∣ a
    have ha2 := Nat.dvd_iff_mod_eq_zero.mp hpa
    have ha4 : a % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have hc2 : p.Coprime 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp2
    have hc' : (p ^ 2).Coprime (2 ^ s * b) :=
      ((hc2.pow_right s).mul_right (hc.coprime_dvd_left hpa)).pow_left 2
    have hd := prime_sq_dvd h hpp ((hpa.mul_left (2 ^ s)).mul_right b)
    have hf : 2 ^ s * a * b = a * (2 ^ s * b) := by ring
    rw [hf] at hd
    exact hc'.dvd_of_dvd_mul_right hd

private theorem k_mod_nine {k : ℕ} (h : (4 * k * (k + 1)).Powerful) :
    k % 9 ∈ ({0, 1, 4, 7, 8} : Finset ℕ) := by
  have hkm : k ≡ k % 9 [MOD 9] := (Nat.mod_mod _ _).symm
  have hprod : 4 * k * (k + 1) ≡ 4 * (k % 9) * (k % 9 + 1) [MOD 9] :=
    ((Nat.ModEq.refl 4).mul hkm).mul (hkm.add_right 1)
  have hprod3 : (4 * k * (k + 1)) % 3 = (4 * (k % 9) * (k % 9 + 1)) % 3 :=
    hprod.of_dvd (by decide : 3 ∣ 9)
  change (4 * k * (k + 1)) % 9 = (4 * (k % 9) * (k % 9 + 1)) % 9 at hprod
  have h9 : (4 * k * (k + 1)) % 3 = 0 → (4 * k * (k + 1)) % 9 = 0 :=
    fun h3 ↦ Nat.dvd_iff_mod_eq_zero.mp
      (prime_sq_dvd h Nat.prime_three (Nat.dvd_of_mod_eq_zero h3))
  rw [hprod, hprod3] at h9
  have hlt := Nat.mod_lt k (by decide : 0 < 9)
  interval_cases hres : k % 9 <;> norm_num at h9 <;> norm_num

private theorem predecessor_not_square {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ x : ℕ, 4 * k * (k + 1) - 1 = x ^ 2 := by
  have hl : (2*k)^2 + 1 < 4*k*(k+1) := by nlinarith only [hk]
  have hu : 4*k*(k+1) + 1 = (2*k+1)^2 := by ring
  intro h
  obtain ⟨x, hx⟩ := h
  by_cases hle : x ≤ 2*k
  · have hxle := Nat.pow_le_pow_left hle 2
    omega
  · have hkle : 2*k+1 ≤ x := by omega
    have hxge := Nat.pow_le_pow_left hkle 2
    omega

/-- The nonsquare factorization argument from Mian and Siddique, arXiv:2609.25011,
as adapted in the parent reduction. Copyright (c) 2026 Millennium Research, Apache-2.0. -/
private theorem nonsquare_representation {n : ℕ} (hn : n.Powerful)
    (h : ¬ ∃ x : ℕ, n = x ^ 2) :
    ∃ x u : ℕ, 1 < u ∧ Squarefree u ∧ n = x ^ 2 * u ^ 3 := by
  have hn0 : n ≠ 0 := fun hz => h ⟨0, by simp [hz]⟩
  obtain ⟨u, s, hu, hs, hprod, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn0)
  have hu0 := hu.ne'
  have hs0 := hs.ne'
  have hfact : n.factorization = 2 • s.factorization + u.factorization := by
    rw [← hprod, Nat.factorization_mul (pow_ne_zero 2 hs0) hu0, Nat.factorization_pow]
  have hdiv : u ∣ s := by
    rw [← Nat.factorization_le_iff_dvd hu0 hs0, Finsupp.le_iff]
    intro p hp
    have hpu : p ∈ u.primeFactors := Nat.support_factorization u ▸ hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpu
    have hpn : p ∣ n := hprod ▸ (hpd.mul_left (s ^ 2))
    have h₂ := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).mp (prime_sq_dvd hn hpp hpn)
    have h₁ := (Nat.squarefree_iff_factorization_le_one hu0).mp hsf p
    have he : n.factorization p = 2 * s.factorization p + u.factorization p := by
      simp [hfact, Finsupp.add_apply, two_smul, two_mul]
    omega
  obtain ⟨x, hx⟩ := hdiv
  have he : n = x ^ 2 * u ^ 3 := by
    rw [← hprod, hx]
    ring
  refine ⟨x, u, ?_, hsf, he⟩
  by_contra! hle
  have hu1 : u = 1 := by omega
  exact h ⟨x, by simpa [hu1] using he⟩

private theorem mod_eight_cube_factor : ∀ a b : Fin 8,
    (a.val ^ 2 * b.val ^ 3) % 8 = 7 → b.val = 7 := by decide

private theorem predecessor_mod_eight {k : ℕ} (hk : 1 ≤ k) :
    (4 * k * (k + 1) - 1) % 8 = 7 := by
  have h2 : 2 ∣ k * (k + 1) := by
    by_cases he : 2 ∣ k
    · exact he.mul_right _
    · exact (show 2 ∣ k + 1 by omega).mul_left _
  obtain ⟨t, ht⟩ := h2
  have he : 4 * k * (k + 1) = 8 * t := by rw [mul_assoc, ht]; ring
  have hk' : 0 < k := hk
  have hp : 0 < 4 * k * (k + 1) := by positivity
  rw [he] at hp ⊢
  omega

private theorem cube_factor_mod_eight {k x u : ℕ} (hk : 1 ≤ k)
    (h : 4 * k * (k + 1) - 1 = x ^ 2 * u ^ 3) : u % 8 = 7 := by
  have hm : (x ^ 2 * u ^ 3) % 8 = 7 := h ▸ predecessor_mod_eight hk
  rw [Nat.mul_mod, Nat.pow_mod x, Nat.pow_mod u, ← Nat.mul_mod] at hm
  exact mod_eight_cube_factor ⟨x % 8, Nat.mod_lt _ (by decide)⟩
    ⟨u % 8, Nat.mod_lt _ (by decide)⟩ hm

private theorem predecessor_prime_class {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hd : p ∣ 4*k*(k+1)-1) : p % 8 = 1 ∨ p % 8 = 7 := by
  let n := 4*k*(k+1)-1
  have hm8 := predecessor_mod_eight hk
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have hform : 4*k*(k+1)+1 = (2*k+1)^2 := by ring
  have hk' : 0 < k := hk
  have hpos : 0 < 4*k*(k+1) := by positivity
  have hnat : n + 2 = (2*k+1)^2 := by dsimp [n]; omega
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) hnat
  push_cast at hcast
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [hn0, zero_add] at hcast
  have : Fact p.Prime := ⟨hp⟩
  exact (ZMod.exists_sq_eq_two_iff hp2).mp
    ⟨2*(k : ZMod p)+1, by simpa only [pow_two] using hcast⟩

/-- The two consecutive factors are themselves powerful. -/
def H1 : Prop := ¬ ∃ k x u : ℕ, 1 ≤ k ∧
  k % 9 ∈ ({0, 1, 4, 7, 8} : Finset ℕ) ∧ k % 4 ≠ 2 ∧ (k + 1) % 4 ≠ 2 ∧
  k.Powerful ∧ (k+1).Powerful ∧ 1 < u ∧ Squarefree u ∧ u % 8 = 7 ∧
  (∀ p ∈ u.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
  4 * k * (k + 1) - 1 = x ^ 2 * u ^ 3

/-- The first factor is twice an odd powerful integer. -/
def H2 : Prop := ¬ ∃ t x u : ℕ, 1 ≤ t ∧ Odd t ∧
  (2*t) % 9 ∈ ({0, 1, 4, 7, 8} : Finset ℕ) ∧ t.Powerful ∧ (2*t+1).Powerful ∧
  1 < u ∧ Squarefree u ∧ u % 8 = 7 ∧
  (∀ p ∈ u.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
  8 * t * (2*t+1) - 1 = x ^ 2 * u ^ 3

/-- The second factor is twice an odd powerful integer. -/
def H3 : Prop := ¬ ∃ t x u : ℕ, 1 ≤ t ∧ Odd t ∧
  (2*t-1) % 9 ∈ ({0, 1, 4, 7, 8} : Finset ℕ) ∧ t.Powerful ∧ (2*t-1).Powerful ∧
  1 < u ∧ Squarefree u ∧ u % 8 = 7 ∧
  (∀ p ∈ u.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
  8 * t * (2*t-1) - 1 = x ^ 2 * u ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨k, hk, hlo, hhi⟩
  have hcop : k.Coprime (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have h9 := k_mod_nine hhi
  obtain ⟨x, u, hu, hus, hrep⟩ := nonsquare_representation hlo (predecessor_not_square hk)
  have hu8 := cube_factor_mod_eight hk hrep
  have hup : ∀ p ∈ u.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    apply predecessor_prime_class hk hprime
    rw [hrep]
    exact (hdiv.trans (dvd_pow_self _ (by decide : 3 ≠ 0))).mul_left _
  by_cases hfirst : k % 4 = 2
  · let t := k / 2
    have hkt : k = 2*t := by dsimp [t]; omega
    have ht : 1 ≤ t := by omega
    have hto : Odd t := by rw [Nat.odd_iff]; dsimp [t]; omega
    have htom := Nat.odd_iff.mp hto
    have hform : 4 * k * (k+1) = 8*t*(2*t+1) := by rw [hkt]; ring
    have hcop' : t.Coprime (2*t+1) := by
      have htd : t ∣ k := by rw [hkt]; exact dvd_mul_left t 2
      have h := hcop.coprime_dvd_left htd
      rwa [hkt] at h
    rw [hform] at hhi hrep
    have htPow := powerful_factor_of_scaled_mul (s := 3) hcop' (by omega) hhi
    have hqForm : 2^3*(2*t+1)*t = 8*t*(2*t+1) := by ring
    have hqPow := powerful_factor_of_scaled_mul (s := 3) hcop'.symm (by omega)
      (by rw [hqForm]; exact hhi)
    exact h2 ⟨t, x, u, ht, hto, hkt ▸ h9, htPow, hqPow, hu, hus, hu8, hup, hrep⟩
  by_cases hsecond : (k + 1) % 4 = 2
  · let t := (k + 1) / 2
    have hkt' : k + 1 = 2*t := by dsimp [t]; omega
    have hkt : k = 2*t-1 := by omega
    have ht : 1 ≤ t := by omega
    have hto : Odd t := by rw [Nat.odd_iff]; dsimp [t]; omega
    have htom := Nat.odd_iff.mp hto
    have hform : 4 * k * (k+1) = 8*t*(2*t-1) := by
      rw [hkt', show 2*t-1 = k by omega]
      ring
    have hcop' : t.Coprime (2*t-1) := by
      have htd : t ∣ k+1 := by rw [hkt']; exact dvd_mul_left t 2
      have h := hcop.symm.coprime_dvd_left htd
      rwa [← hkt]
    rw [hform] at hhi hrep
    have htPow := powerful_factor_of_scaled_mul (s := 3) hcop' (by omega) hhi
    have hqForm : 2^3*(2*t-1)*t = 8*t*(2*t-1) := by ring
    have hqPow := powerful_factor_of_scaled_mul (s := 3) hcop'.symm (by omega)
      (by rw [hqForm]; exact hhi)
    exact h3 ⟨t, x, u, ht, hto, hkt ▸ h9, htPow, hqPow, hu, hus, hu8, hup, hrep⟩
  have hp1 := powerful_factor_of_scaled_mul (s := 2) hcop hfirst hhi
  have hflip : 2 ^ 2 * (k+1) * k = 4*k*(k+1) := by ring
  have hp2 := powerful_factor_of_scaled_mul (s := 2) hcop.symm hsecond (by rw [hflip]; exact hhi)
  exact h1 ⟨k, x, u, hk, h9, hfirst, hsecond, hp1, hp2, hu, hus, hu8, hup, hrep⟩

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H2_R1
