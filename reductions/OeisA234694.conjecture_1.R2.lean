import FormalConjectures.OEIS.«234694»

-- Credit: @perturbedmuffin

/-!
Write the candidate as n + (p_t − t), where p_t is the t-th prime and t = n − k.
Limit candidates to (n, 5n] and separate the supply of primes satisfying the
second primality condition from their dispersion along the admissible offsets.
-/

namespace OMA.R_OeisA234694_conjecture_1_R2

/-- Finite cases through the cutoff for the uniform estimates. -/
def H1 : Prop := ∀ n : ℕ, 9 < n → n ≤ 60 → 0 < OeisA234694.a n

/-- Each interval (n, 5n] has a prime whose prime-index difference is prime. -/
def H2 : Prop := ∀ n : ℕ, 60 < n →
  ((Finset.Ioc n (5 * n)).filter fun p =>
    p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)).Nonempty

/-- At least one quarter of the intersection count suggested by uniform
dispersion over the interval. This bound allows empty prime sets. -/
def H3 : Prop := ∀ n : ℕ, 60 < n →
  let d := fun t : ℕ => Nat.nth Nat.Prime (t - 1) - t
  let D := (Finset.Ico 1 n).filter fun t => d t ≤ 4 * n
  let G := (Finset.Ioc n (5 * n)).filter fun p =>
    p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)
  let W := D.filter fun t => n + d t ∈ G
  D.card * G.card ≤ 16 * n * W.card

theorem main : H1 → H2 → H3 → type_of% @OeisA234694.conjecture_1 := by
  intro initial supply dispersion n hn
  by_cases hsmall : n ≤ 60
  · exact initial n hn hsmall
  have hlarge : 60 < n := by omega
  let d := fun t : ℕ => Nat.nth Nat.Prime (t - 1) - t
  let D := (Finset.Ico 1 n).filter fun t => d t ≤ 4 * n
  let G := (Finset.Ioc n (5 * n)).filter fun p =>
    p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)
  let W := D.filter fun t => n + d t ∈ G
  have hD : D.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
    simp [d, Nat.nth_prime_zero_eq_two]
    omega
  have hG : G.Nonempty := supply n hlarge
  have hp := Nat.mul_pos (Finset.card_pos.mpr hD) (Finset.card_pos.mpr hG)
  have hdisp : D.card * G.card ≤ 16 * n * W.card := dispersion n hlarge
  have hW : W.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have hz : W.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hdisp
    omega
  obtain ⟨t, ht⟩ := hW
  obtain ⟨htD, hpG⟩ := Finset.mem_filter.mp ht
  obtain ⟨htIco, _⟩ := Finset.mem_filter.mp htD
  obtain ⟨htlo, hthi⟩ := Finset.mem_Ico.mp htIco
  obtain ⟨hpIoc, hprime, hprime'⟩ := Finset.mem_filter.mp hpG
  have hnp : n < n + d t := (Finset.mem_Ioc.mp hpIoc).1
  have hpEq : n - t + Nat.nth Nat.Prime (t - 1) = n + d t := by
    dsimp [d] at hnp ⊢
    omega
  have hk : n - t ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have htEq : n - (n - t) - 1 = t - 1 := by omega
  unfold OeisA234694.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n - t, hk, ?_⟩
  dsimp only
  rw [htEq, hpEq, if_pos ⟨hprime, hprime'⟩]
  norm_num

end OMA.R_OeisA234694_conjecture_1_R2
