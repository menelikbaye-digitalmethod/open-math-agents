import OMAStatements.S_oeis_a157218
import Mathlib

-- Counterexample: 445466268731. Every candidate prime p = m - 2^x - 7*2^y with p % 6 = 1
-- has a factor in the list below.

def F : List ℕ := [5, 7, 11, 13, 31, 17, 23, 19, 29, 73, 89, 37, 151, 109, 101, 61, 229, 71, 83, 496187, 3061, 141403, 461, 113, 2711, 79, 2143, 2027, 59, 38791, 599, 97, 227, 727, 3167, 136501, 271517, 183487, 41983, 45161, 773, 184231, 349, 251, 41, 297833, 476849, 223, 331, 157477, 2753, 103, 157, 53, 661, 421, 397, 32801, 199, 24439, 269, 566999, 2113, 197, 360907, 311, 2417, 283, 80147, 90001, 809, 131, 21019, 271, 171679, 1831, 87037, 2267, 3643, 191, 88969, 532489, 4943, 1061, 1051, 149]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157218.main) := fun h => by
  obtain ⟨p, x, y, hp, hr, hx, hy, he⟩ := h 445466268731 ⟨222733134365, rfl⟩ (by decide)
  have bx : x < 39 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at this
    omega
  have bY : y < 36 := by
    by_contra! h
    have := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have : 7 * 2 ^ y ≤ 445466268731 := he ▸ Nat.le_add_left _ _
    omega
  obtain rfl : p = 445466268731 - 2 ^ x - 7 * 2 ^ y := by omega
  obtain ⟨d, -, hd⟩ := List.any_eq_true.1 ((by decide +kernel : ∀ x < 39, ∀ y < 36, 0 < x → 0 < y →
    (445466268731 - 2 ^ x - 7 * 2 ^ y) % 6 = 1 → F.any (fun d => decide (1 < d ∧
      d < 445466268731 - 2 ^ x - 7 * 2 ^ y ∧ (445466268731 - 2 ^ x - 7 * 2 ^ y) % d = 0)) = true)
    x bx y bY hx hy hr)
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hd
  exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3)).elim (by omega) (by omega)
