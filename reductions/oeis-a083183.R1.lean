import OMAStatements.S_oeis_a083183

-- Reduction oeis-a083183.R1 of A083183: Smallest palindromic prime using only prime digits (2,3,5,7) and having a sum of digits = prime(n), or 0 if no such number exists.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a083183_R1

-- The four choices of outer and middle digit cover the prime residues modulo ten.
-- Each mirrored block contributes ten to the digit sum, whichever order is chosen.
def H1 : Prop :=
  ∀ m d c : ℕ,
    (d = 3 ∧ (c = 3 ∨ c = 5 ∨ c = 7) ∨ d = 7 ∧ c = 3) →
    (10 * m + 2 * d + c).Prime → 41 < 10 * m + 2 * d + c →
    ∃ blocks : List Bool, blocks.length = m ∧
      let half := d :: blocks.flatMap (fun b => if b then [2, 3] else [3, 2])
      (Nat.ofDigits 10 (half ++ [c] ++ half.reverse)).Prime

-- The finite witness table covers all prime digit sums through 41.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 41 →
    ∃ q ∈ ([2, 3, 5, 7, 353, 373, 33533, 757, 35753, 75557, 77377, 3773773,
      377232773] : List ℕ), q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
      (∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 q).sum = p

lemma prime_as_block_sum {p : ℕ} (hp : p.Prime) (hlarge : 41 < p) :
    ∃ m d c : ℕ, (d = 3 ∧ (c = 3 ∨ c = 5 ∨ c = 7) ∨ d = 7 ∧ c = 3) ∧
      10 * m + 2 * d + c = p := by
  have htwo : p % 2 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hfive : p % 5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  rcases hr with h | h | h | h
  · exact ⟨(p - 11) / 10, 3, 5, by simp, by omega⟩
  · exact ⟨(p - 13) / 10, 3, 7, by simp, by omega⟩
  · exact ⟨(p - 17) / 10, 7, 3, by simp, by omega⟩
  · exact ⟨(p - 9) / 10, 3, 3, by simp, by omega⟩

private lemma block_digit_sum (blocks : List Bool) :
    (blocks.flatMap (fun b => if b then [2, 3] else [3, 2]) : List ℕ).sum =
      5 * blocks.length := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    cases b <;> simp [List.flatMap_cons, ih] <;> omega

private lemma block_witness (h : H1) {p : ℕ} (hp : p.Prime) (hlarge : 41 < p) :
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
      (∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 q).sum = p := by
  obtain ⟨m, d, c, hdc, heq⟩ := prime_as_block_sum hp hlarge
  obtain ⟨blocks, hlen, hprime⟩ := h m d c hdc (heq ▸ hp) (heq ▸ hlarge)
  let half : List ℕ := d :: blocks.flatMap (fun b => if b then [2, 3] else [3, 2])
  let word := half ++ [c] ++ half.reverse
  have hd : d = 3 ∨ d = 7 := hdc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hc : c = 3 ∨ c = 5 ∨ c = 7 := hdc.elim And.right (fun h => Or.inl h.2)
  have hhalf : ∀ a ∈ half, a ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    intro a ha
    simp only [half, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rcases hd with h | h <;> simp [h]
    · obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      cases b <;> simp at hb <;> rcases hb with rfl | rfl <;> simp
  have hword : ∀ a ∈ word, a ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    intro a ha
    simp only [word, List.append_assoc, List.mem_append, List.mem_singleton, List.mem_reverse] at ha
    rcases ha with ha | (rfl | ha)
    · exact hhalf a ha
    · rcases hc with h | h | h <;> simp [h]
    · exact hhalf a ha
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 word) = word := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro a ha
      have := hword a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    · intro hne
      have hlast : word.getLast hne = d := by
        simp [word, half, List.reverse_cons, List.append_assoc]
      rw [hlast]
      omega
  refine ⟨Nat.ofDigits 10 word, hprime, ?_⟩
  rw [hdigits]
  refine ⟨List.Palindrome.of_reverse_eq ?_, hword, ?_⟩
  · simp [word, List.append_assoc]
  · have hsum : half.sum = d + 5 * m := by simp [half, block_digit_sum, hlen]
    simp [word, List.sum_append, hsum]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083183.main := by
  intro h1 h2 n _
  let p := OMA.S_oeis_a083183.nthPrime n
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  have hex : ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
      (∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 q).sum = p := by
    by_cases hsmall : p ≤ 41
    · obtain ⟨q, _, hq⟩ := h2 p hp hsmall
      exact ⟨q, hq⟩
    · exact block_witness h1 hp (Nat.lt_of_not_ge hsmall)
  obtain ⟨q, hq⟩ := hex
  have hne : ({r : ℕ | r.Prime ∧ (Nat.digits 10 r).Palindrome ∧
      (∀ d ∈ Nat.digits 10 r, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 r).sum = p}).Nonempty :=
    ⟨q, hq⟩
  exact (Nat.sInf_mem hne).1.pos

end OMA.R_oeis_a083183_R1
