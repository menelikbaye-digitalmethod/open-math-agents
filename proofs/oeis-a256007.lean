import OMAStatements.S_oeis_a256007

open OMA.S_oeis_a256007 Nat

def g (n : ℕ) : ℕ := if n < 4 then n else 2 * fib ((n - 4) / 3 + 4) - 2 + (n - 4) % 3

lemma D (n) : ∃ k, (n - 4) / 3 = k ∧ 3 * k + 6 + g n = 2 * fib (k + 4) + n :=
  ⟨_, rfl, by have := @fib_pos ((n - 4) / 3 + 4); rw [g]; split; interval_cases n <;> rfl; omega⟩

lemma M : StrictMono g := strictMono_nat_of_lt_succ fun n => by
  obtain ⟨k, _⟩ := D n
  obtain ⟨l, _⟩ := D (n + 1)
  have := @fib_pos (k + 1)
  obtain rfl | rfl : l = k ∨ l = k + 1 := by omega
  all_goals simp only [fib_add_two] at *; omega

lemma I (m) : good m ↔ ∃ n, g n = m := ⟨fun ⟨_, ⟨i, _, rfl⟩, _⟩ => by
    have := @fib_pos i
    by_cases i < 4
    · have : fib i ≤ 2 := fib_mono (by omega : i ≤ 3)
      exact ⟨m, by have : m ≤ 4 := by omega
                   interval_cases m <;> decide⟩
    · obtain ⟨k, _, h⟩ := D (m + 3 * i - 6 - 2 * fib i)
      obtain rfl : i = k + 4 := by omega
      exact ⟨_, Nat.add_left_cancel (h.trans (by omega))⟩,
  by
    rintro ⟨n, rfl⟩
    by_cases n < 4
    · exact ⟨_, ⟨n ⊔ 1, by omega, rfl⟩, by interval_cases n <;> decide⟩
    · obtain ⟨k, _⟩ := D n
      exact ⟨_, ⟨k + 4, by omega, rfl⟩, by omega⟩⟩

lemma E (j) : nth good j = g j := by
  rw [← nth_comp_of_strictMono M (fun _ => (I _).1) fun h =>
    absurd h ((Set.infinite_range_of_injective M.injective).mono fun x => (I x).2)]
  simp [I]

theorem OMA.solution : type_of% @OMA.S_oeis_a256007.main := fun n _ => by
  obtain ⟨a, _⟩ := D n
  obtain ⟨b, _⟩ := D (n - 3)
  obtain ⟨c, _⟩ := D (n - 9)
  obtain ⟨rfl, rfl⟩ : a = c + 3 ∧ b = c + 2 := by omega
  simp only [term, E, fib_add_two] at *
  omega
