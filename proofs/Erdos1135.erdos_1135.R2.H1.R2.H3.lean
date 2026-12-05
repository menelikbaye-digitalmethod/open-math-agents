import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2
import Mathlib

/-! Per class `n = 256 q + r`: while the coefficient of `q` is even, `T` acts on `(x, c)` alone, so the
first `k` iterates, their parities and hence `s` are explicit, and the inequality is linear in `q`. -/

theorem OMA.E1135T.p {x q c : ℕ} (hx : x % 2 = 0) : (x * q + c) % 2 = c % 2 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  rw [mul_assoc]; omega

theorem OMA.E1135T.s {T : ℕ → ℕ} (hT : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T)
    (x q c : ℕ) (hx : x % 2 = 0) :
    T (x * q + c) = if c % 2 = 0 then x / 2 * q + c / 2 else 3 * (x / 2) * q + (3 * c + 1) / 2 := by
  subst hT
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  have e : 2 * y / 2 = y := by omega
  simp only [e, mul_assoc]
  generalize y * q = t
  split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H3 := by
  intro n hn _ h
  generalize hT : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T
  have e := Nat.div_add_mod n 256
  generalize n / 256 = q at e
  generalize n % 256 = r at e h
  subst e
  refine ⟨if r ∈ [39, 79, 95, 123, 175, 199, 219] then 8 else 7, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp [Finset.card_filter, Finset.sum_range_succ, Function.iterate_succ_apply', OMA.E1135T.s hT, OMA.E1135T.p, -Finset.sum_boole] <;>
  omega

