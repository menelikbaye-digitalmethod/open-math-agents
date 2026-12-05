import OMAStatements.S_oeis_a229086

open OMA.S_oeis_a229086

private theorem witness_divisors : (297883 : ℕ).divisors = {1, 89, 3347, 297883} := by
  have prime89 : Nat.Prime 89 := by decide
  have prime3347 : Nat.Prime 3347 := by norm_num
  have factorization : 297883 = 89 * 3347 := by decide
  ext d
  rw [Nat.mem_divisors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hd' : d ∣ (89 : ℕ) * 3347 := factorization ▸ hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
    rcases (Nat.dvd_prime prime89).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime prime3347).mp hb with rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem witness_mem : 297883 ∈ a229086 := by
  change 0 < 297883 ∧ divisorWord 297883 = (divisorWord 297883).reverse
  refine ⟨by decide, ?_⟩
  let divisors : List ℕ := [1, 89, 3347, 297883]
  have toFinset_divisors : divisors.toFinset = {1, 89, 3347, 297883} := by
    ext
    simp [divisors]
  have sorted_divisors : divisors.toFinset.sort = divisors :=
    (List.toFinset_sort (· ≤ ·) (show divisors.Nodup by decide)).2 (by decide)
  unfold divisorWord
  rw [witness_divisors, ← toFinset_divisors, sorted_divisors]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a229086.main := by
  have greater_than_one : 1 < 297883 := by decide
  have not_prime : ¬ Nat.Prime 297883 := by
    intro prime
    have proper_divisor : 89 ∣ (297883 : ℕ) := by decide
    rcases (Nat.dvd_prime prime).mp proper_divisor with h | h <;> omega
  refine ⟨?_, ⟨297883, witness_mem, greater_than_one, not_prime⟩⟩
  intro equal_terms
  have in_tail : 297883 ∈ a229086Tail := ⟨greater_than_one, witness_mem⟩
  have in_a161387 : 297883 ∈ a161387 := equal_terms ▸ in_tail
  exact not_prime in_a161387.1
