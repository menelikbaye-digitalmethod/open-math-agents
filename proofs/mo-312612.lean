import OMAStatements.S_mo_312612
import Mathlib

-- Problem: covering F_3^n by translates of {0,1}^n (MathOverflow 312612), 2 ≤ n ≤ 20
-- Three translates (0,0), (1,2), (2,1) of {0,1}^2 cover F_3^2, and two translates 0, 2 of {0,1}
-- cover F_3. Pairing coordinates gives a cover with 3^(n/2) · 2^(n mod 2) translates, which is at
-- most n (3/2)^n for 2 ≤ n ≤ 20 (checked numerically for each n).

namespace OMA.P312612

open OMA.S_mo_312612

def u : Fin 3 → ZMod 3 := ![0, 1, 2]
def v : Fin 3 → ZMod 3 := ![0, 2, 1]
def w : Fin 2 → ZMod 3 := ![0, 2]

theorem pair_cover : ∀ a b : ZMod 3, ∃ s : Fin 3,
    (a - u s = 0 ∨ a - u s = 1) ∧ (b - v s = 0 ∨ b - v s = 1) := by
  unfold u v; decide

theorem last_cover : ∀ a : ZMod 3, ∃ e : Fin 2, a - w e = 0 ∨ a - w e = 1 := by
  unfold w; decide

def g (n : ℕ) (p : (Fin (n / 2) → Fin 3) × (Fin (n % 2) → Fin 2)) : Fin n → ZMod 3 :=
  fun i => if h : i.val / 2 < n / 2 then
      (if i.val % 2 = 0 then u (p.1 ⟨i.val / 2, h⟩) else v (p.1 ⟨i.val / 2, h⟩))
    else if h2 : 0 < n % 2 then w (p.2 ⟨0, h2⟩) else 0

theorem covers (n : ℕ) : Covers n (Finset.univ.image (g n)) := by
  intro x
  let s : Fin (n / 2) → Fin 3 := fun q =>
    Classical.choose (pair_cover (x ⟨2 * q.val, by omega⟩) (x ⟨2 * q.val + 1, by omega⟩))
  let e : Fin (n % 2) → Fin 2 := fun j =>
    Classical.choose (last_cover (x ⟨n - 1, by have := j.2; omega⟩))
  refine ⟨g n (s, e), Finset.mem_image_of_mem _ (Finset.mem_univ _), fun i => ?_⟩
  unfold g
  by_cases h : i.val / 2 < n / 2
  · rw [dif_pos h]
    have hsp := Classical.choose_spec
      (pair_cover (x ⟨2 * (i.val / 2), by omega⟩) (x ⟨2 * (i.val / 2) + 1, by omega⟩))
    by_cases hpar : i.val % 2 = 0
    · rw [if_pos hpar]
      have hx : x i = x ⟨2 * (i.val / 2), by omega⟩ := congrArg x (Fin.ext (by simp; omega))
      rw [hx]
      exact hsp.1
    · rw [if_neg hpar]
      have hx : x i = x ⟨2 * (i.val / 2) + 1, by omega⟩ := congrArg x (Fin.ext (by simp; omega))
      rw [hx]
      exact hsp.2
  · rw [dif_neg h]
    have h2 : 0 < n % 2 := by omega
    rw [dif_pos h2]
    have hx : x i = x ⟨n - 1, by omega⟩ := congrArg x (Fin.ext (by simp; omega))
    rw [hx]
    exact Classical.choose_spec (last_cover (x ⟨n - 1, by omega⟩))

end OMA.P312612

open OMA.S_mo_312612 OMA.P312612 in
theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  refine ⟨Finset.univ.image (g n), covers n, ?_⟩
  have hcard : (Finset.univ.image (g n)).card ≤ 3 ^ (n / 2) * 2 ^ (n % 2) := by
    refine (Finset.card_image_le).trans ?_
    simp [Fintype.card_prod, Fintype.card_fun]
  have hcard' : ((Finset.univ.image (g n)).card : ℝ) ≤ ((3 ^ (n / 2) * 2 ^ (n % 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  refine hcard'.trans ?_
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> norm_num
