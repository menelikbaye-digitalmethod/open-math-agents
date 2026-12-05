import OMAStatements.S_oeis_a161942

-- Reduction oeis-a161942.R1 of A161942 (iterating the odd part of sigma reaches 1).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A161942 to odd squares and odd abundant numbers.

Proved here: every value of `a` is odd, so after one step the orbit stays among odd numbers.
For odd `m`, `σ m` is odd only when `m` is a square (multiplicativity, and
`σ (p ^ e) = 1 + p + ... + p ^ e` has `e + 1` odd terms). So for an odd non-square `m`
with `σ m < 2 m` we get `a m ≤ σ m / 2 < m`. Strong induction on odd numbers then reduces
the conjecture to a descent property for the two remaining classes of odd `m > 1`:

`H1`: odd non-squares with `2 m ≤ σ m` (odd abundant or perfect numbers);
`H2`: odd squares. -/

namespace OMA.R_oeis_a161942_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

/-- Odd abundant non-squares eventually drop below their start. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬ IsSquare m → 2 * m ≤ σ 1 m → ∃ k, a^[k] m < m

/-- Odd squares eventually drop below their start. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → IsSquare m → ∃ k, a^[k] m < m

lemma a_odd (x : ℕ) (hx : 1 ≤ x) : Odd (a x) := by
  have h0 : σ 1 x ≠ 0 := (sigma_pos 1 x (by omega)).ne'
  have := Nat.coprime_ordCompl Nat.prime_two h0
  exact Nat.coprime_two_left.mp this

lemma a_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ a x := by
  obtain ⟨j, hj⟩ := a_odd x hx
  omega

lemma iter_pos (k x : ℕ) (hx : 1 ≤ x) : 1 ≤ a^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_pos _ ih

lemma sigma_prime_pow_odd {p n : ℕ} (hp : p.Prime) (hpo : Odd p)
    (h : Odd (σ 1 (p ^ n))) : Even n := by
  rw [sigma_one_apply_prime_pow hp] at h
  rw [← Nat.not_even_iff_odd, Finset.even_sum_iff_even_card_odd] at h
  have hf : (Finset.range (n + 1)).filter (fun i => Odd (p ^ i)) = Finset.range (n + 1) :=
    Finset.filter_true_of_mem (fun i _ => hpo.pow)
  rw [hf, Finset.card_range] at h
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · exact absurd (ho.add_one) h

/-- For odd `m`, an odd value of `σ m` forces `m` to be a square. -/
lemma square_of_sigma_odd (m : ℕ) (hm : Odd m) (hs : Odd (σ 1 m)) : IsSquare m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    have hpo : Odd p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h
        exfalso
        obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [hk, pow_succ] at hm
        exact (Nat.not_even_iff_odd.mpr hm) (even_two.mul_left _)
      · exact h
    obtain ⟨j, hj⟩ := sigma_prime_pow_odd hp hpo hs
    exact ⟨p ^ j, by rw [hj, pow_add]⟩
  | zero => exact absurd hm (by decide)
  | one => exact ⟨1, rfl⟩
  | coprime x y hx hy hxy ihx ihy =>
    have hσ : σ 1 (x * y) = σ 1 x * σ 1 y := isMultiplicative_sigma.map_mul_of_coprime hxy
    rw [hσ, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at hm
    obtain ⟨u, hu⟩ := ihx hm.1 hs.1
    obtain ⟨v, hv⟩ := ihy hm.2 hs.2
    exact ⟨u * v, by rw [hu, hv]; ring⟩

/-- Odd deficient non-squares descend in one step. -/
lemma descent (m : ℕ) (hm1 : 1 < m) (hm : Odd m) (hsq : ¬ IsSquare m)
    (hlt : σ 1 m < 2 * m) : a m < m := by
  have hev : Even (σ 1 m) := by
    rcases Nat.even_or_odd (σ 1 m) with h | h
    · exact h
    · exact absurd (square_of_sigma_odd m hm h) hsq
  have h0 : σ 1 m ≠ 0 := (sigma_pos 1 m (by omega)).ne'
  have hv : 1 ≤ (σ 1 m).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd h0 (even_iff_two_dvd.mp hev)
  show σ 1 m / 2 ^ (σ 1 m).factorization 2 < m
  have h2 : 2 ≤ 2 ^ (σ 1 m).factorization 2 := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hv
  have : σ 1 m / 2 ^ (σ 1 m).factorization 2 ≤ σ 1 m / 2 := Nat.div_le_div_left h2 (by norm_num)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161942.main := by
  intro h1 h2
  have hodd : ∀ m, Odd m → ∃ k, a^[k] m = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.lt_or_ge m 2 with h | h
      · refine ⟨0, ?_⟩
        obtain ⟨j, hj⟩ := hm
        simp only [Function.iterate_zero, id_eq]
        omega
      · obtain ⟨k, hk⟩ : ∃ k, a^[k] m < m := by
          by_cases hsq : IsSquare m
          · exact h2 m h hm hsq
          · by_cases hab : 2 * m ≤ σ 1 m
            · exact h1 m h hm hsq hab
            · exact ⟨1, descent m h hm hsq (by omega)⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
          rcases k with _ | k'
          · simp at hk
          · exact ⟨k', rfl⟩
        have hodd' : Odd (a^[k' + 1] m) := by
          rw [Function.iterate_succ_apply']
          exact a_odd _ (iter_pos k' m (by omega))
        obtain ⟨j, hj⟩ := ih _ hk hodd'
        exact ⟨j + (k' + 1), by rw [Function.iterate_add_apply, hj]⟩
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := hodd (a n) (a_odd n hn)
    exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩
  · exact hodd n ho

end OMA.R_oeis_a161942_R1
