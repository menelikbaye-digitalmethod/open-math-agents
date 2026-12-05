import OMAStatements.S_oeis_a065105

-- Problem: A065105: Numbers not expressible as a product of Fibonacci numbers.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! 62 and 66 are not products of Fibonacci numbers (31 resp. 11 divides them but no Fibonacci
divisor of them), while 63 = 3 * 21, 64 = 8 * 8 and 65 = 5 * 13 are. So 62 and 66 are consecutive
terms, a(c + 1) = 62 and a(c + 2) = 66 where c is the number of terms below 62, and c >= 7 since
7, 11, 14, 17, 19, 22, 23 are terms. The second bound fails at n = c + 1 >= 8. -/

namespace OMA.P_oeis_a065105

open OMA.S_oeis_a065105

/-- If a prime q divides m but no Fibonacci divisor of m, then m is not a product of Fibonacci
numbers. -/
theorem not_prod_of_prime {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m)
    (h : ∀ k : ℕ, Nat.fib k ∣ m → ¬ q ∣ Nat.fib k) : ¬ IsFibProduct m := by
  rintro ⟨l, hl, rfl⟩
  obtain ⟨f, hf, hqf⟩ := (Prime.dvd_prod_iff hq.prime).mp hqm
  obtain ⟨k, rfl⟩ := hl f hf
  exact h k (List.dvd_prod hf) hqf

/-- Only Fibonacci numbers below 144 can divide a positive m < 144. -/
theorem fib_small {m k : ℕ} (hm : 0 < m) (hm144 : m < 144) (hk : Nat.fib k ∣ m) : k < 12 := by
  by_contra h
  have h12 : Nat.fib 12 ≤ Nat.fib k := Nat.fib_mono (by omega)
  have hle : Nat.fib k ≤ m := Nat.le_of_dvd hm hk
  have : Nat.fib 12 = 144 := by decide
  omega

theorem not_prod_check {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) (hm : 0 < m) (hm144 : m < 144)
    (h : ∀ k < 12, Nat.fib k ∣ m → ¬ q ∣ Nat.fib k) : ¬ IsFibProduct m :=
  not_prod_of_prime hq hqm fun k hk => h k (fib_small hm hm144 hk) hk

theorem term_of (m q : ℕ) (hq : q.Prime) (hqm : q ∣ m) (hm : 0 < m) (hm144 : m < 144)
    (h : ∀ k < 12, Nat.fib k ∣ m → ¬ q ∣ Nat.fib k) : 0 < m ∧ ¬ IsFibProduct m :=
  ⟨hm, not_prod_check hq hqm hm hm144 h⟩

theorem prod_63 : IsFibProduct 63 := by
  refine ⟨[Nat.fib 4, Nat.fib 8], ?_, by decide⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem prod_64 : IsFibProduct 64 := by
  refine ⟨[Nat.fib 6, Nat.fib 6], ?_, by decide⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem prod_65 : IsFibProduct 65 := by
  refine ⟨[Nat.fib 5, Nat.fib 7], ?_, by decide⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end OMA.P_oeis_a065105

open OMA.S_oeis_a065105 OMA.P_oeis_a065105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065105.main) := by
  classical
  rintro ⟨_, h2⟩
  set p : ℕ → Prop := fun m => 0 < m ∧ ¬ IsFibProduct m with hp
  have t62 : p 62 := term_of 62 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t66 : p 66 := term_of 66 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have n63 : ¬ p 63 := fun h => h.2 prod_63
  have n64 : ¬ p 64 := fun h => h.2 prod_64
  have n65 : ¬ p 65 := fun h => h.2 prod_65
  have t7 : p 7 := term_of 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t11 : p 11 := term_of 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t14 : p 14 := term_of 14 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t17 : p 17 := term_of 17 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t19 : p 19 := term_of 19 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t22 : p 22 := term_of 22 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  have t23 : p 23 := term_of 23 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
  set c := Nat.count p 62 with hc
  have hc7 : 7 ≤ c := by
    rw [hc, Nat.count_eq_card_filter_range]
    have hsub : ({7, 11, 14, 17, 19, 22, 23} : Finset ℕ) ⊆ (Finset.range 62).filter p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact ⟨by norm_num, t7⟩ | exact ⟨by norm_num, t11⟩ | exact ⟨by norm_num, t14⟩
        | exact ⟨by norm_num, t17⟩ | exact ⟨by norm_num, t19⟩ | exact ⟨by norm_num, t22⟩
        | exact ⟨by norm_num, t23⟩
    have := Finset.card_le_card hsub
    rwa [show ({7, 11, 14, 17, 19, 22, 23} : Finset ℕ).card = 7 by decide] at this
  have e63 : Nat.count p 63 = Nat.count p 62 + 1 := by rw [Nat.count_succ, if_pos t62]
  have e64 : Nat.count p 64 = Nat.count p 63 := by rw [Nat.count_succ, if_neg n63, add_zero]
  have e65 : Nat.count p 65 = Nat.count p 64 := by rw [Nat.count_succ, if_neg n64, add_zero]
  have e66 : Nat.count p 66 = Nat.count p 65 := by rw [Nat.count_succ, if_neg n65, add_zero]
  have hc66 : Nat.count p 66 = c + 1 := by rw [hc]; omega
  have ha62 : a (c + 1) = 62 := by
    show Nat.nth p (c + 1 - 1) = 62
    rw [show c + 1 - 1 = c by omega, hc]
    exact Nat.nth_count t62
  have ha66 : a (c + 1 + 1) = 66 := by
    show Nat.nth p (c + 1 + 1 - 1) = 66
    rw [show c + 1 + 1 - 1 = c + 1 by omega, ← hc66]
    exact Nat.nth_count t66
  have := h2 (c + 1) (by omega)
  rw [ha66, ha62] at this
  omega
