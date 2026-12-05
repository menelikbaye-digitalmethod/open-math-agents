import OMAStatements.S_mo_201935
import Mathlib

-- Problem: A question on Pythagorean triples (MathOverflow 201935)
-- Upstream: formal-conjectures statements/mo-201935.lean (declaration OMA.S_mo_201935.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- (a + b)^2 = c^2 + 2ab gives 2ab as a square mod c^2; for a primitive triple a, b, a + b and 2
-- are prime to c, so dividing by a + b and by the square roots moves between ab and 2.

namespace OMA.P201935

private theorem sq_two {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) ^ 2 =
      2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) := by
  have h0 : ((c ^ 2 : ℕ) : ZMod (c ^ 2)) = 0 := ZMod.natCast_self _
  have e : ((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) ^ 2 =
      ((a ^ 2 + b ^ 2 : ℕ) : ZMod (c ^ 2)) + 2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) := by
    push_cast; ring
  rw [e, h, h0, zero_add]

private theorem not_two_dvd {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    ¬ 2 ∣ c := by
  intro hc
  have nb : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨x, y⟩ => by
    have := Nat.eq_one_of_dvd_coprimes hab x y
    omega
  have h4 : (a ^ 2 + b ^ 2) % 4 = c ^ 2 % 4 := by rw [h]
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, Nat.pow_mod c] at h4
  obtain ⟨r, hr⟩ : ∃ r, r = a % 4 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = b % 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = c % 4 := ⟨_, rfl⟩
  rw [← hr, ← hs, ← ht] at h4
  have r4 : r < 4 := hr ▸ Nat.mod_lt _ (by norm_num)
  have s4 : s < 4 := hs ▸ Nat.mod_lt _ (by norm_num)
  have t4 : t < 4 := ht ▸ Nat.mod_lt _ (by norm_num)
  interval_cases r <;> interval_cases s <;> interval_cases t <;> simp at h4 <;> omega

private theorem cop_left {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    Nat.Coprime a c := by
  refine Nat.coprime_of_dvd fun p hp hpa hpc => ?_
  have h1 : p ∣ a ^ 2 + b ^ 2 := h ▸ dvd_pow hpc two_ne_zero
  have h2 : p ∣ b ^ 2 := (Nat.dvd_add_right (dvd_pow hpa two_ne_zero)).1 h1
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hpa (hp.dvd_of_dvd_pow h2))

private theorem cop_sum {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    Nat.Coprime (a + b) c := by
  have hac := cop_left h hab
  have hbc := cop_left (by rw [← h]; ring) hab.symm
  refine Nat.coprime_of_dvd fun p hp hps hpc => ?_
  have e : (a + b) ^ 2 = c ^ 2 + 2 * (a * b) := by rw [← h]; ring
  have h1 : p ∣ c ^ 2 + 2 * (a * b) := e ▸ dvd_pow hps two_ne_zero
  have h2 : p ∣ 2 * (a * b) := (Nat.dvd_add_right (dvd_pow hpc two_ne_zero)).1 h1
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3
    subst this
    exact not_two_dvd h hab hpc
  · rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
    · exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hac h4 hpc)
    · exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hbc h4 hpc)

private theorem unit_of {m c : ℕ} (hm : Nat.Coprime m c) : IsUnit (m : ZMod (c ^ 2)) :=
  (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right 2 hm)

end OMA.P201935

open OMA.P201935 in
theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  refine ⟨fun a b c h => ⟨_, sq_two h⟩, fun a b c h hab => ?_⟩
  have hac := cop_left h hab
  have hbc := cop_left (by rw [← h]; ring) hab.symm
  have hu := sq_two h
  have uab : IsUnit ((a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) := by
    have := unit_of (Nat.Coprime.mul_left hac hbc)
    push_cast at this
    exact this
  have u2 : IsUnit (2 : ZMod (c ^ 2)) := by
    have h2 : Nat.Coprime 2 c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (not_two_dvd h hab)
    exact_mod_cast unit_of h2
  constructor
  · rintro ⟨x, hx⟩
    have ux : IsUnit x := (isUnit_pow_iff two_ne_zero).1 (hx ▸ uab)
    refine ⟨((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) * x⁻¹, ?_⟩
    calc (((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) * x⁻¹) ^ 2
          = (2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) * x⁻¹ ^ 2 := by
          rw [mul_pow, hu]
      _ = 2 * (x * x⁻¹) ^ 2 := by rw [mul_pow, hx]; ring
      _ = 2 := by rw [ZMod.mul_inv_of_unit _ ux]; ring
  · rintro ⟨y, hy⟩
    have uy : IsUnit y := (isUnit_pow_iff two_ne_zero).1 (hy ▸ u2)
    refine ⟨((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) * y⁻¹, ?_⟩
    calc (((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) * y⁻¹) ^ 2
          = (2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) * y⁻¹ ^ 2 := by
          rw [mul_pow, hu]
      _ = (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) * (y * y⁻¹) ^ 2 := by rw [mul_pow, hy]; ring
      _ = (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) := by rw [ZMod.mul_inv_of_unit _ uy]; ring
