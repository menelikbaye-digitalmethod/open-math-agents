import FormalConjectures.ErdosProblems.«1074»

/-!
Shorter proof by WZMStudio with codex, derived from the existing proof
credited to Slayzkami. Apache-2.0; original authorship is preserved.
-/

namespace OMA.E1074

open Nat Erdos1074

def P : ℕ → Prop := (· ∈ EHSNumbers)

-- A single prime power is the default case; a second factor is optional.
lemma N (m q a : ℕ) (r : ℕ := q) (b : ℕ := 0)
    (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num)
    (h : m ! + 1 = q ^ a * r ^ b := by norm_num [Nat.factorial])
    (e : q % m = 1 % m := by norm_num) (f : r % m = 1 % m := by norm_num) : ¬P m := by
  rintro ⟨-, p, hp, hne, hd⟩
  apply hne
  rcases hp.dvd_mul.1 (h ▸ hd) with d | d <;>
    rw [prime_eq_prime_of_dvd_pow hp (by assumption) d] <;>
    assumption

lemma M (m p : ℕ) (hm : 1 ≤ m := by norm_num) (hp : p.Prime := by norm_num)
    (hne : p % m ≠ 1 % m := by norm_num) (hd : p ∣ m ! + 1 := by norm_num [Nat.factorial]) : P m :=
  ⟨hm, p, hp, hne, hd⟩

lemma C [DecidablePred P] : let c := count P; c 8 = 0 ∧ c 9 = 1 ∧ c 13 = 2 ∧
    c 14 = 3 ∧ c 15 = 4 ∧ c 16 = 5 ∧ c 17 = 6 := by
  simp [count_succ, show ¬P 0 from fun h => absurd h.1 (by decide),
    N 1 2 1, N 2 3 1, N 3 7 1, N 4 5 2, N 5 11 2, N 6 7 1 103 1, N 7 71 2,
    M 8 61, M 9 71, N 10 11 1 329891 1, N 11 39916801 1, N 12 13 2 2834329 1,
    M 13 83, M 14 23, M 15 59, M 16 61]

end OMA.E1074

open Nat OMA.E1074 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  classical
  obtain ⟨a, b, c, d, e, f, g⟩ := C
  change nth P '' _ = _
  rw [show Set.Icc 0 6 = {0, 1, 2, 3, 4, 5, 6} by ext; simp; omega]
  simp only [Set.image_insert_eq, Set.image_singleton, ← a, ← b, ← c, ← d, ← e, ← f, ← g,
    nth_count, M 8 61, M 9 71, M 13 83, M 14 23, M 15 59, M 16 61, M 17 661]
