import OMAReductions.R_OeisA231830_conjecture_R1
import Mathlib

/-!
# Restricting squared prime divisors in A231830

Credit: @pRizz

A hit of minus one modulo p^2 must project to the unique hit of minus one
modulo p. All earlier residues are distinct nonzero squares, so the search
ends within the first (p-1)/2 positions. Every residue also avoids the
critical equation 3*x+1=0 when p=2 modulo 3. Otherwise a square root of x
would produce a nontrivial cube root of unity modulo p.
-/

namespace OMA.R_OeisA231830_conjecture_R1_H2_R2

open Finset

private lemma square_mem_half {m r : ℕ} (hm : 1 < m) (hr : r ≠ 0)
    (hs : ∃ s : ℕ, s ^ 2 % m = r) :
    r ∈ (Icc 1 (m / 2)).image (fun t => t ^ 2 % m) := by
  obtain ⟨s, hs⟩ := hs
  let t := s % m
  have htm : t < m := Nat.mod_lt _ (by omega)
  have htr : t ^ 2 % m = r := (Nat.pow_mod s 2 m).symm.trans hs
  have ht0 : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    exact hr (by simpa [hz] using htr.symm)
  by_cases hh : t ≤ m / 2
  · exact mem_image.mpr ⟨t, mem_Icc.mpr ⟨ht0, hh⟩, htr⟩
  · have hneg : (m - t) ^ 2 % m = t ^ 2 % m := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast [Nat.cast_sub htm.le]
      simp
    exact mem_image.mpr ⟨m-t, mem_Icc.mpr ⟨by omega, by omega⟩, hneg.trans htr⟩

private lemma eq_after_shift {m : ℕ} {r : ℕ → ℕ}
    (hstep : ∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % m)
    {i j : ℕ} (h : r i = r j) (k : ℕ) :
    r (i + k) = r (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc i k 1, ← Nat.add_assoc j k 1, hstep (i+k), hstep (j+k), ih]

private lemma zero_absorbing {m : ℕ} {r : ℕ → ℕ}
    (hstep : ∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % m)
    {i : ℕ} (hi : r i = 0) (k : ℕ) :
    r (i + k) = 0 := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [← Nat.add_assoc, hstep, ih]
    simp

private lemma orbit_is_square {m : ℕ} {r : ℕ → ℕ} (h₀ : r 0 = 4 % m)
    (hstep : ∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % m) (i : ℕ) :
    ∃ s : ℕ, s ^ 2 % m = r i := by
  induction i with
  | zero => exact ⟨2, by rw [h₀]; rfl⟩
  | succ i ih =>
    obtain ⟨s, hs⟩ := ih
    have hmod : s ^ 2 ≡ r i [MOD m] := by
      rw [← hs]
      exact (Nat.mod_modEq _ _).symm
    refine ⟨s * (r i + 1), ?_⟩
    rw [mul_pow, hstep]
    exact hmod.mul (Nat.ModEq.refl _)

/-- Including its hit of minus one, the orbit uses at most floor(m/2) nonzero squares. -/
theorem hit_bound {m n : ℕ} {r : ℕ → ℕ} (hm : 1 < m) (h₀ : r 0 = 4 % m)
    (hstep : ∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % m)
    (hhit : r n = m - 1) : n + 1 ≤ m / 2 := by
  have nonzero {i : ℕ} (hi : i ≤ n) : r i ≠ 0 := by
    intro h
    have hz := zero_absorbing hstep h (n-i)
    rw [Nat.add_sub_of_le hi, hhit] at hz
    omega
  have no_earlier {i : ℕ} (hi : i < n) : r i ≠ m - 1 := by
    intro h
    apply nonzero (show i + 1 ≤ n by omega)
    rw [hstep, h, Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_left _ _)
  have different {i j : ℕ} (hij : i < j) (hj : j ≤ n) : r i ≠ r j := by
    intro h
    have hs := eq_after_shift hstep h (n-j)
    rw [Nat.add_sub_of_le hj, hhit] at hs
    exact no_earlier (by omega) hs
  let f (i : Fin (n + 1)) := r i.val
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hj := j.isLt
      exact different hlt (by omega) h
    · have hi := i.isLt
      exact different hgt (by omega) h.symm
  have hsub : (univ.image f) ⊆ (Icc 1 (m / 2)).image (fun t => t ^ 2 % m) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hi := i.isLt
    exact square_mem_half hm (nonzero (by omega)) (orbit_is_square h₀ hstep i)
  have hcard := (card_le_card hsub).trans
    (card_image_le (s := Icc 1 (m / 2)) (f := fun t : ℕ => t ^ 2 % m))
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, Nat.card_Icc] at hcard
  omega

/-- A hit modulo the square of an odd prime already lies in the first half of the orbit. -/
theorem squared_hit_bound {p n : ℕ} (hp : 2 < p) (hodd : p % 2 = 1) :
    let orbit (m i : ℕ) :=
      Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) i
    (orbit (p ^ 2) n + 1) % (p ^ 2) = 0 →
      orbit p n = p - 1 ∧ 2 * (n + 1) ≤ p - 1 := by
  dsimp only
  let orbit (m i : ℕ) :=
    Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) i
  change (orbit (p ^ 2) n + 1) % (p ^ 2) = 0 → _
  intro hwide
  have hd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have hcompat (i : ℕ) : orbit (p ^ 2) i ≡ orbit p i [MOD p] := by
    induction i with
    | zero =>
      exact ((Nat.mod_modEq 4 (p ^ 2)).of_dvd hd).trans (Nat.mod_modEq 4 p).symm
    | succ i ih =>
      exact (((Nat.mod_modEq _ (p ^ 2)).of_dvd hd).trans
        (ih.mul ((ih.add_right 1).pow 2))).trans (Nat.mod_modEq _ p).symm
  have hzero : orbit (p ^ 2) n + 1 ≡ 0 [MOD p ^ 2] := by simpa [Nat.ModEq] using hwide
  have hsmall := ((hcompat n).add_right 1).symm.trans (hzero.of_dvd hd)
  have hlt : orbit p n < p := by
    cases n <;> exact Nat.mod_lt _ (by omega)
  have hge : p ≤ orbit p n + 1 :=
    Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp hsmall)
  have hh : orbit p n = p - 1 := by omega
  have h := hit_bound (m := p) (r := orbit p) (n := n) (by omega) rfl (fun _ => rfl) hh
  exact ⟨hh, by omega⟩

/-- A critical square residue can occur only when the prime is 1 modulo 3. -/
theorem critical_square_prime_mod_three {p : ℕ} (hp : p.Prime) (hbig : 3 < p)
    {t : ZMod p} (ht : 3 * t ^ 2 + 1 = 0) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3 : ℕ)) hbig
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  let u : ZMod p := (3 * t - 1) / 2
  have hden : 4 * (u ^ 2 + u + 1) = 3 * (3 * t ^ 2 + 1) := by
    dsimp [u]
    field_simp
    ring
  rw [ht, mul_zero] at hden
  have hu : u ^ 2 + u + 1 = 0 := by
    have hfour : (4 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 2 htwo using 1
      ring
    exact (mul_eq_zero.mp hden).resolve_left hfour
  have hu1 : u ≠ 1 := by
    intro h
    apply hthree
    rw [h] at hu
    linear_combination hu
  have hu3 : u ^ 3 = 1 := by
    linear_combination (u - 1) * hu
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu3
  have hord : orderOf u = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hu3)).resolve_left
      (fun h => hu1 (orderOf_eq_one_iff.mp h))
  have hdiv : 3 ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hu0)
  omega

/-- The orbit has no critical square residue when the prime is 2 modulo 3. -/
theorem orbit_noncritical {p : ℕ} (hp : p.Prime) (hbig : 3 < p) (hmod : p % 3 = 2)
    {r : ℕ → ℕ} (h₀ : r 0 = 4 % p)
    (hstep : ∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % p) (i : ℕ) :
    (3 * r i + 1) % p ≠ 0 := by
  intro hzero
  obtain ⟨s, hs⟩ := orbit_is_square h₀ hstep i
  have hs' : (s : ZMod p)^2 = (r i : ZMod p) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.ModEq, ← hs, Nat.mod_mod]
  have hz := (ZMod.natCast_eq_zero_iff (3 * r i + 1) p).mpr
    (Nat.dvd_iff_mod_eq_zero.mpr hzero)
  have h : 3 * (s : ZMod p)^2 + 1 = 0 := by
    simpa only [hs', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hz
  have hh := critical_square_prime_mod_three hp hbig h
  omega

/-- Primes 2 modulo 3, where every derivative factor before the hit is nonzero. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 1000 < p → p % 3 = 2 →
    ∀ n : ℕ, 2 * (n + 1) ≤ p - 1 →
      let orbit (m i : ℕ) :=
        Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) i
      orbit p n = p - 1 → (∀ i < n, (3 * orbit p i + 1) % p ≠ 0) →
      (orbit (p ^ 2) n + 1) % (p ^ 2) ≠ 0

/-- Primes 1 modulo 3, where critical residues are possible. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 1000 < p → p % 3 = 1 →
    ∀ n : ℕ, 2 * (n + 1) ≤ p - 1 →
      let orbit (m i : ℕ) :=
        Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) i
      orbit p n = p - 1 → (orbit (p ^ 2) n + 1) % (p ^ 2) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA231830_conjecture_R1.H2 := by
  intro h1 h2 p hp h4 hbig n _
  dsimp only
  intro hzero
  have hodd : p % 2 = 1 := by omega
  obtain ⟨hhit, hhalf⟩ := squared_hit_bound (p := p) (n := n) (by omega) hodd hzero
  have hthree : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ (3 : ℕ))).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  by_cases hclass : p % 3 = 2
  · exact h1 p hp h4 hbig hclass n hhalf hhit
      (fun i _ => orbit_noncritical hp (by omega) hclass rfl (fun _ => rfl) i) hzero
  · exact h2 p hp h4 hbig (by omega) n hhalf hhit hzero

end OMA.R_OeisA231830_conjecture_R1_H2_R2
