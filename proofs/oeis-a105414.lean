import OMAStatements.S_oeis_a105414
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105414.main) := by
  intro h
  apply h 2 (by decide)
  apply (Set.finite_Iic 3).subset
  intro i hi
  change i ≤ 3
  by_contra! hbig
  let p := Nat.nth Nat.Prime
  have sm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOf_prime
  have pr : ∀ n, Nat.Prime (p n) := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime
  change (p i + 2).Prime ∧ (p (i + 2) - 2).Prime at hi
  obtain ⟨ha,hb⟩ := hi
  have h0 : i ≤ p i := sm.id_le i
  have h1 : p i < p (i+1) := sm (by omega)
  have h2 : p (i+1) < p (i+2) := sm (by omega)
  have hex {a : ℕ} (hp : a.Prime) : ∃ j, p j = a := ⟨_, Nat.nth_count hp⟩
  obtain ⟨j,hj⟩ := hex ha
  obtain ⟨k,hk⟩ := hex hb
  have hij : i < j := sm.lt_iff_lt.mp (by omega)
  have hki : k < i+2 := sm.lt_iff_lt.mp (by omega)
  have hu : p (i+1) ≤ p j := sm.monotone (by omega)
  have hl : p k ≤ p (i+1) := sm.monotone (by omega)
  have o0 := (pr i).eq_two_or_odd
  have o1 := (pr (i+1)).eq_two_or_odd
  have o2 := (pr (i+2)).eq_two_or_odd
  have e1 : p (i+1) = p i + 2 := by omega
  have e2 : p (i+2) = p i + 4 := by omega
  have nd (n : ℕ) (hn : 3 < p n) : ¬ 3 ∣ p n := by
    intro hd
    have := (pr n).eq_one_or_self_of_dvd 3 hd
    omega
  have d0 := nd i (by omega)
  have d1 := nd (i+1) (by omega)
  have d2 := nd (i+2) (by omega)
  omega
