import OMAStatements.S_oeis_a088647

namespace ConcatPositive

private lemma powerBits (a m e : ℕ) :
    e.bits.foldr (fun b r => if b then (r*r*a)%m else (r*r)%m) (1%m) =
      a^e%m := by
  induction e using Nat.binaryRec' with
  | zero => simp
  | bit b e h ih =>
    rw [Nat.bits_append_bit e b h, List.foldr_cons, ih]
    cases b <;> simp [Nat.bit, two_mul, pow_add, pow_succ, Nat.mul_mod]

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => e.bits.foldr
        (fun b r => if b then (r*r*a)%p else (r*r)%p) (1%p)
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (powerBits a p _).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((powerBits a p _).trans one)


private theorem pc2549 : Nat.Prime 2549 := by
  apply prime_of_binary_lucas_certificate 2549 2 [(2,2), (7,2), (13,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2617 : Nat.Prime 2617 := by
  apply prime_of_binary_lucas_certificate 2617 5 [(2,3), (3,1), (109,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2683 : Nat.Prime 2683 := by
  apply prime_of_binary_lucas_certificate 2683 2 [(2,1), (3,2), (149,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2693 : Nat.Prime 2693 := by
  apply prime_of_binary_lucas_certificate 2693 2 [(2,2), (673,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2741 : Nat.Prime 2741 := by
  apply prime_of_binary_lucas_certificate 2741 2 [(2,2), (5,1), (137,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2903 : Nat.Prime 2903 := by
  apply prime_of_binary_lucas_certificate 2903 5 [(2,1), (1451,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc3313 : Nat.Prime 3313 := by
  apply prime_of_binary_lucas_certificate 3313 10 [(2,4), (3,2), (23,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc3433 : Nat.Prime 3433 := by
  apply prime_of_binary_lucas_certificate 3433 5 [(2,3), (3,1), (11,1), (13,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc3607 : Nat.Prime 3607 := by
  apply prime_of_binary_lucas_certificate 3607 5 [(2,1), (3,1), (601,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc3803 : Nat.Prime 3803 := by
  apply prime_of_binary_lucas_certificate 3803 2 [(2,1), (1901,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc4093 : Nat.Prime 4093 := by
  apply prime_of_binary_lucas_certificate 4093 2 [(2,2), (3,1), (11,1), (31,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc4153 : Nat.Prime 4153 := by
  apply prime_of_binary_lucas_certificate 4153 5 [(2,3), (3,1), (173,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc4241 : Nat.Prime 4241 := by
  apply prime_of_binary_lucas_certificate 4241 3 [(2,4), (5,1), (53,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc4337 : Nat.Prime 4337 := by
  apply prime_of_binary_lucas_certificate 4337 3 [(2,4), (271,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5099 : Nat.Prime 5099 := by
  apply prime_of_binary_lucas_certificate 5099 2 [(2,1), (2549,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc2549
  · decide +kernel

private theorem pc5237 : Nat.Prime 5237 := by
  apply prime_of_binary_lucas_certificate 5237 3 [(2,2), (7,1), (11,1), (17,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5297 : Nat.Prime 5297 := by
  apply prime_of_binary_lucas_certificate 5297 3 [(2,4), (331,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5387 : Nat.Prime 5387 := by
  apply prime_of_binary_lucas_certificate 5387 2 [(2,1), (2693,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc2693
  · decide +kernel

private theorem pc5483 : Nat.Prime 5483 := by
  apply prime_of_binary_lucas_certificate 5483 2 [(2,1), (2741,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc2741
  · decide +kernel

private theorem pc5531 : Nat.Prime 5531 := by
  apply prime_of_binary_lucas_certificate 5531 10 [(2,1), (5,1), (7,1), (79,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5669 : Nat.Prime 5669 := by
  apply prime_of_binary_lucas_certificate 5669 3 [(2,2), (13,1), (109,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5807 : Nat.Prime 5807 := by
  apply prime_of_binary_lucas_certificate 5807 5 [(2,1), (2903,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc2903
  · decide +kernel

private theorem pc5839 : Nat.Prime 5839 := by
  apply prime_of_binary_lucas_certificate 5839 6 [(2,1), (3,1), (7,1), (139,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5857 : Nat.Prime 5857 := by
  apply prime_of_binary_lucas_certificate 5857 7 [(2,5), (3,1), (61,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6199 : Nat.Prime 6199 := by
  apply prime_of_binary_lucas_certificate 6199 3 [(2,1), (3,1), (1033,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6379 : Nat.Prime 6379 := by
  apply prime_of_binary_lucas_certificate 6379 2 [(2,1), (3,1), (1063,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6449 : Nat.Prime 6449 := by
  apply prime_of_binary_lucas_certificate 6449 3 [(2,4), (13,1), (31,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6469 : Nat.Prime 6469 := by
  apply prime_of_binary_lucas_certificate 6469 2 [(2,2), (3,1), (7,2), (11,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6679 : Nat.Prime 6679 := by
  apply prime_of_binary_lucas_certificate 6679 7 [(2,1), (3,2), (7,1), (53,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6883 : Nat.Prime 6883 := by
  apply prime_of_binary_lucas_certificate 6883 2 [(2,1), (3,1), (31,1), (37,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc7309 : Nat.Prime 7309 := by
  apply prime_of_binary_lucas_certificate 7309 6 [(2,2), (3,2), (7,1), (29,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc7417 : Nat.Prime 7417 := by
  apply prime_of_binary_lucas_certificate 7417 5 [(2,3), (3,2), (103,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc7433 : Nat.Prime 7433 := by
  apply prime_of_binary_lucas_certificate 7433 3 [(2,3), (929,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc7607 : Nat.Prime 7607 := by
  apply prime_of_binary_lucas_certificate 7607 5 [(2,1), (3803,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc3803
  · decide +kernel

private theorem pc7649 : Nat.Prime 7649 := by
  apply prime_of_binary_lucas_certificate 7649 3 [(2,5), (239,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc8573 : Nat.Prime 8573 := by
  apply prime_of_binary_lucas_certificate 8573 2 [(2,2), (2143,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc9277 : Nat.Prime 9277 := by
  apply prime_of_binary_lucas_certificate 9277 5 [(2,2), (3,1), (773,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc9283 : Nat.Prime 9283 := by
  apply prime_of_binary_lucas_certificate 9283 2 [(2,1), (3,1), (7,1), (13,1), (17,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc9719 : Nat.Prime 9719 := by
  apply prime_of_binary_lucas_certificate 9719 17 [(2,1), (43,1), (113,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc10987 : Nat.Prime 10987 := by
  apply prime_of_binary_lucas_certificate 10987 2 [(2,1), (3,1), (1831,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc11251 : Nat.Prime 11251 := by
  apply prime_of_binary_lucas_certificate 11251 13 [(2,1), (3,2), (5,4)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc11909 : Nat.Prime 11909 := by
  apply prime_of_binary_lucas_certificate 11909 2 [(2,2), (13,1), (229,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc12289 : Nat.Prime 12289 := by
  apply prime_of_binary_lucas_certificate 12289 11 [(2,12), (3,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc12641 : Nat.Prime 12641 := by
  apply prime_of_binary_lucas_certificate 12641 3 [(2,5), (5,1), (79,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc13187 : Nat.Prime 13187 := by
  apply prime_of_binary_lucas_certificate 13187 2 [(2,1), (19,1), (347,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc15073 : Nat.Prime 15073 := by
  apply prime_of_binary_lucas_certificate 15073 5 [(2,5), (3,1), (157,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc15331 : Nat.Prime 15331 := by
  apply prime_of_binary_lucas_certificate 15331 2 [(2,1), (3,1), (5,1), (7,1), (73,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc16193 : Nat.Prime 16193 := by
  apply prime_of_binary_lucas_certificate 16193 5 [(2,6), (11,1), (23,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc16693 : Nat.Prime 16693 := by
  apply prime_of_binary_lucas_certificate 16693 2 [(2,2), (3,1), (13,1), (107,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc17159 : Nat.Prime 17159 := by
  apply prime_of_binary_lucas_certificate 17159 7 [(2,1), (23,1), (373,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc17477 : Nat.Prime 17477 := by
  apply prime_of_binary_lucas_certificate 17477 2 [(2,2), (17,1), (257,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc17747 : Nat.Prime 17747 := by
  apply prime_of_binary_lucas_certificate 17747 2 [(2,1), (19,1), (467,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc17749 : Nat.Prime 17749 := by
  apply prime_of_binary_lucas_certificate 17749 2 [(2,2), (3,2), (17,1), (29,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc19991 : Nat.Prime 19991 := by
  apply prime_of_binary_lucas_certificate 19991 11 [(2,1), (5,1), (1999,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc23279 : Nat.Prime 23279 := by
  apply prime_of_binary_lucas_certificate 23279 7 [(2,1), (103,1), (113,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc24919 : Nat.Prime 24919 := by
  apply prime_of_binary_lucas_certificate 24919 3 [(2,1), (3,1), (4153,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc4153
  · decide +kernel

private theorem pc25717 : Nat.Prime 25717 := by
  apply prime_of_binary_lucas_certificate 25717 2 [(2,2), (3,1), (2143,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc27653 : Nat.Prime 27653 := by
  apply prime_of_binary_lucas_certificate 27653 2 [(2,2), (31,1), (223,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc29669 : Nat.Prime 29669 := by
  apply prime_of_binary_lucas_certificate 29669 2 [(2,2), (7417,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc7417
  · decide +kernel

private theorem pc32297 : Nat.Prime 32297 := by
  apply prime_of_binary_lucas_certificate 32297 3 [(2,3), (11,1), (367,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc32401 : Nat.Prime 32401 := by
  apply prime_of_binary_lucas_certificate 32401 7 [(2,4), (3,4), (5,2)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc32569 : Nat.Prime 32569 := by
  apply prime_of_binary_lucas_certificate 32569 7 [(2,3), (3,1), (23,1), (59,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc33359 : Nat.Prime 33359 := by
  apply prime_of_binary_lucas_certificate 33359 7 [(2,1), (13,1), (1283,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc34319 : Nat.Prime 34319 := by
  apply prime_of_binary_lucas_certificate 34319 19 [(2,1), (17159,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc17159
  · decide +kernel

private theorem pc36943 : Nat.Prime 36943 := by
  apply prime_of_binary_lucas_certificate 36943 3 [(2,1), (3,1), (47,1), (131,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc37057 : Nat.Prime 37057 := by
  apply prime_of_binary_lucas_certificate 37057 5 [(2,6), (3,1), (193,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc39019 : Nat.Prime 39019 := by
  apply prime_of_binary_lucas_certificate 39019 2 [(2,1), (3,1), (7,1), (929,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc39659 : Nat.Prime 39659 := by
  apply prime_of_binary_lucas_certificate 39659 2 [(2,1), (79,1), (251,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc40487 : Nat.Prime 40487 := by
  apply prime_of_binary_lucas_certificate 40487 5 [(2,1), (31,1), (653,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc42571 : Nat.Prime 42571 := by
  apply prime_of_binary_lucas_certificate 42571 2 [(2,1), (3,2), (5,1), (11,1), (43,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc42899 : Nat.Prime 42899 := by
  apply prime_of_binary_lucas_certificate 42899 2 [(2,1), (89,1), (241,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc43321 : Nat.Prime 43321 := by
  apply prime_of_binary_lucas_certificate 43321 13 [(2,3), (3,1), (5,1), (19,2)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc46171 : Nat.Prime 46171 := by
  apply prime_of_binary_lucas_certificate 46171 3 [(2,1), (3,5), (5,1), (19,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc51593 : Nat.Prime 51593 := by
  apply prime_of_binary_lucas_certificate 51593 3 [(2,3), (6449,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc6449
  · decide +kernel

private theorem pc55763 : Nat.Prime 55763 := by
  apply prime_of_binary_lucas_certificate 55763 2 [(2,1), (7,2), (569,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc63313 : Nat.Prime 63313 := by
  apply prime_of_binary_lucas_certificate 63313 5 [(2,4), (3,1), (1319,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc64153 : Nat.Prime 64153 := by
  apply prime_of_binary_lucas_certificate 64153 5 [(2,3), (3,6), (11,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc66569 : Nat.Prime 66569 := by
  apply prime_of_binary_lucas_certificate 66569 3 [(2,3), (53,1), (157,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc68639 : Nat.Prime 68639 := by
  apply prime_of_binary_lucas_certificate 68639 7 [(2,1), (34319,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc34319
  · decide +kernel

private theorem pc73433 : Nat.Prime 73433 := by
  apply prime_of_binary_lucas_certificate 73433 3 [(2,3), (67,1), (137,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc73607 : Nat.Prime 73607 := by
  apply prime_of_binary_lucas_certificate 73607 5 [(2,1), (13,1), (19,1), (149,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc74929 : Nat.Prime 74929 := by
  apply prime_of_binary_lucas_certificate 74929 17 [(2,4), (3,1), (7,1), (223,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc79319 : Nat.Prime 79319 := by
  apply prime_of_binary_lucas_certificate 79319 7 [(2,1), (39659,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc39659
  · decide +kernel

private theorem pc83023 : Nat.Prime 83023 := by
  apply prime_of_binary_lucas_certificate 83023 3 [(2,1), (3,1), (101,1), (137,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc86951 : Nat.Prime 86951 := by
  apply prime_of_binary_lucas_certificate 86951 7 [(2,1), (5,2), (37,1), (47,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc90439 : Nat.Prime 90439 := by
  apply prime_of_binary_lucas_certificate 90439 13 [(2,1), (3,1), (15073,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc15073
  · decide +kernel

private theorem pc92593 : Nat.Prime 92593 := by
  apply prime_of_binary_lucas_certificate 92593 5 [(2,4), (3,2), (643,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc104281 : Nat.Prime 104281 := by
  apply prime_of_binary_lucas_certificate 104281 26 [(2,3), (3,1), (5,1), (11,1), (79,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc107741 : Nat.Prime 107741 := by
  apply prime_of_binary_lucas_certificate 107741 3 [(2,2), (5,1), (5387,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc5387
  · decide +kernel

private theorem pc108401 : Nat.Prime 108401 := by
  apply prime_of_binary_lucas_certificate 108401 3 [(2,4), (5,2), (271,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc112213 : Nat.Prime 112213 := by
  apply prime_of_binary_lucas_certificate 112213 2 [(2,2), (3,3), (1039,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc113209 : Nat.Prime 113209 := by
  apply prime_of_binary_lucas_certificate 113209 7 [(2,3), (3,1), (53,1), (89,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc113381 : Nat.Prime 113381 := by
  apply prime_of_binary_lucas_certificate 113381 2 [(2,2), (5,1), (5669,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc5669
  · decide +kernel

private theorem pc122891 : Nat.Prime 122891 := by
  apply prime_of_binary_lucas_certificate 122891 10 [(2,1), (5,1), (12289,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc12289
  · decide +kernel

private theorem pc130003 : Nat.Prime 130003 := by
  apply prime_of_binary_lucas_certificate 130003 3 [(2,1), (3,1), (47,1), (461,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc133963 : Nat.Prime 133963 := by
  apply prime_of_binary_lucas_certificate 133963 2 [(2,1), (3,1), (83,1), (269,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc137279 : Nat.Prime 137279 := by
  apply prime_of_binary_lucas_certificate 137279 7 [(2,1), (68639,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc68639
  · decide +kernel

private theorem pc151693 : Nat.Prime 151693 := by
  apply prime_of_binary_lucas_certificate 151693 2 [(2,2), (3,1), (12641,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc12641
  · decide +kernel

private theorem pc155747 : Nat.Prime 155747 := by
  apply prime_of_binary_lucas_certificate 155747 2 [(2,1), (43,1), (1811,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc196879 : Nat.Prime 196879 := by
  apply prime_of_binary_lucas_certificate 196879 6 [(2,1), (3,1), (11,1), (19,1), (157,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc212437 : Nat.Prime 212437 := by
  apply prime_of_binary_lucas_certificate 212437 2 [(2,2), (3,3), (7,1), (281,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc216803 : Nat.Prime 216803 := by
  apply prime_of_binary_lucas_certificate 216803 2 [(2,1), (108401,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc108401
  · decide +kernel

private theorem pc245783 : Nat.Prime 245783 := by
  apply prime_of_binary_lucas_certificate 245783 5 [(2,1), (122891,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc122891
  · decide +kernel

private theorem pc254257 : Nat.Prime 254257 := by
  apply prime_of_binary_lucas_certificate 254257 5 [(2,4), (3,1), (5297,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc5297
  · decide +kernel

private theorem pc290999 : Nat.Prime 290999 := by
  apply prime_of_binary_lucas_certificate 290999 7 [(2,1), (83,1), (1753,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc313381 : Nat.Prime 313381 := by
  apply prime_of_binary_lucas_certificate 313381 2 [(2,2), (3,2), (5,1), (1741,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc337279 : Nat.Prime 337279 := by
  apply prime_of_binary_lucas_certificate 337279 3 [(2,1), (3,1), (67,1), (839,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc343193 : Nat.Prime 343193 := by
  apply prime_of_binary_lucas_certificate 343193 3 [(2,3), (42899,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc42899
  · decide +kernel

private theorem pc365669 : Nat.Prime 365669 := by
  apply prime_of_binary_lucas_certificate 365669 2 [(2,2), (113,1), (809,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc370679 : Nat.Prime 370679 := by
  apply prime_of_binary_lucas_certificate 370679 7 [(2,1), (7,1), (11,1), (29,1), (83,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc390829 : Nat.Prime 390829 := by
  apply prime_of_binary_lucas_certificate 390829 6 [(2,2), (3,1), (32569,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc32569
  · decide +kernel

private theorem pc429719 : Nat.Prime 429719 := by
  apply prime_of_binary_lucas_certificate 429719 11 [(2,1), (37,1), (5807,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc5807
  · decide +kernel

private theorem pc433607 : Nat.Prime 433607 := by
  apply prime_of_binary_lucas_certificate 433607 5 [(2,1), (216803,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc216803
  · decide +kernel

private theorem pc448853 : Nat.Prime 448853 := by
  apply prime_of_binary_lucas_certificate 448853 2 [(2,2), (112213,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc112213
  · decide +kernel

private theorem pc461183 : Nat.Prime 461183 := by
  apply prime_of_binary_lucas_certificate 461183 5 [(2,1), (293,1), (787,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc483061 : Nat.Prime 483061 := by
  apply prime_of_binary_lucas_certificate 483061 2 [(2,2), (3,1), (5,1), (83,1), (97,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc518447 : Nat.Prime 518447 := by
  apply prime_of_binary_lucas_certificate 518447 5 [(2,1), (53,1), (67,1), (73,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc653197 : Nat.Prime 653197 := by
  apply prime_of_binary_lucas_certificate 653197 2 [(2,2), (3,1), (29,1), (1877,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc693137 : Nat.Prime 693137 := by
  apply prime_of_binary_lucas_certificate 693137 3 [(2,4), (43321,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc43321
  · decide +kernel

private theorem pc713381 : Nat.Prime 713381 := by
  apply prime_of_binary_lucas_certificate 713381 2 [(2,2), (5,1), (53,1), (673,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc737279 : Nat.Prime 737279 := by
  apply prime_of_binary_lucas_certificate 737279 7 [(2,1), (43,1), (8573,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc8573
  · decide +kernel

private theorem pc894511 : Nat.Prime 894511 := by
  apply prime_of_binary_lucas_certificate 894511 12 [(2,1), (3,3), (5,1), (3313,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc3313
  · decide +kernel

private theorem pc897707 : Nat.Prime 897707 := by
  apply prime_of_binary_lucas_certificate 897707 2 [(2,1), (448853,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc448853
  · decide +kernel

private theorem pc922367 : Nat.Prime 922367 := by
  apply prime_of_binary_lucas_certificate 922367 5 [(2,1), (461183,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc461183
  · decide +kernel

private theorem pc925019 : Nat.Prime 925019 := by
  apply prime_of_binary_lucas_certificate 925019 2 [(2,1), (113,1), (4093,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc4093
  · decide +kernel

private theorem pc933671 : Nat.Prime 933671 := by
  apply prime_of_binary_lucas_certificate 933671 7 [(2,1), (5,1), (73,1), (1279,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc972031 : Nat.Prime 972031 := by
  apply prime_of_binary_lucas_certificate 972031 13 [(2,1), (3,1), (5,1), (32401,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc32401
  · decide +kernel

private theorem pc1081919 : Nat.Prime 1081919 := by
  apply prime_of_binary_lucas_certificate 1081919 11 [(2,1), (269,1), (2011,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc1132091 : Nat.Prime 1132091 := by
  apply prime_of_binary_lucas_certificate 1132091 2 [(2,1), (5,1), (113209,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc113209
  · decide +kernel

private theorem pc1318441 : Nat.Prime 1318441 := by
  apply prime_of_binary_lucas_certificate 1318441 7 [(2,3), (3,1), (5,1), (10987,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc10987
  · decide +kernel

private theorem pc1382651 : Nat.Prime 1382651 := by
  apply prime_of_binary_lucas_certificate 1382651 6 [(2,1), (5,2), (27653,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc27653
  · decide +kernel

private theorem pc1518203 : Nat.Prime 1518203 := by
  apply prime_of_binary_lucas_certificate 1518203 2 [(2,1), (7,1), (17,1), (6379,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6379
  · decide +kernel

private theorem pc1805497 : Nat.Prime 1805497 := by
  apply prime_of_binary_lucas_certificate 1805497 15 [(2,3), (3,1), (7,1), (11,1), (977,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc1867343 : Nat.Prime 1867343 := by
  apply prime_of_binary_lucas_certificate 1867343 5 [(2,1), (933671,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc933671
  · decide +kernel

private theorem pc2470417 : Nat.Prime 2470417 := by
  apply prime_of_binary_lucas_certificate 2470417 7 [(2,4), (3,1), (13,1), (37,1), (107,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc2654881 : Nat.Prime 2654881 := by
  apply prime_of_binary_lucas_certificate 2654881 7 [(2,5), (3,1), (5,1), (5531,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5531
  · decide +kernel

private theorem pc2765303 : Nat.Prime 2765303 := by
  apply prime_of_binary_lucas_certificate 2765303 5 [(2,1), (1382651,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc1382651
  · decide +kernel

private theorem pc3110683 : Nat.Prime 3110683 := by
  apply prime_of_binary_lucas_certificate 3110683 2 [(2,1), (3,1), (518447,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc518447
  · decide +kernel

private theorem pc4573883 : Nat.Prime 4573883 := by
  apply prime_of_binary_lucas_certificate 4573883 2 [(2,1), (137,1), (16693,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc16693
  · decide +kernel

private theorem pc4830611 : Nat.Prime 4830611 := by
  apply prime_of_binary_lucas_certificate 4830611 2 [(2,1), (5,1), (483061,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc483061
  · decide +kernel

private theorem pc5268257 : Nat.Prime 5268257 := by
  apply prime_of_binary_lucas_certificate 5268257 3 [(2,5), (7,1), (29,1), (811,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc5544659 : Nat.Prime 5544659 := by
  apply prime_of_binary_lucas_certificate 5544659 6 [(2,1), (7,1), (211,1), (1877,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc6149797 : Nat.Prime 6149797 := by
  apply prime_of_binary_lucas_certificate 6149797 5 [(2,2), (3,1), (67,1), (7649,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc7649
  · decide +kernel

private theorem pc6560717 : Nat.Prime 6560717 := by
  apply prime_of_binary_lucas_certificate 6560717 2 [(2,2), (31,1), (157,1), (337,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc7313381 : Nat.Prime 7313381 := by
  apply prime_of_binary_lucas_certificate 7313381 2 [(2,2), (5,1), (365669,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc365669
  · decide +kernel

private theorem pc7337279 : Nat.Prime 7337279 := by
  apply prime_of_binary_lucas_certificate 7337279 11 [(2,1), (13,1), (41,1), (6883,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6883
  · decide +kernel

private theorem pc7400153 : Nat.Prime 7400153 := by
  apply prime_of_binary_lucas_certificate 7400153 3 [(2,3), (925019,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc925019
  · decide +kernel

private theorem pc7804163 : Nat.Prime 7804163 := by
  apply prime_of_binary_lucas_certificate 7804163 2 [(2,1), (47,1), (83023,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc83023
  · decide +kernel

private theorem pc8037781 : Nat.Prime 8037781 := by
  apply prime_of_binary_lucas_certificate 8037781 2 [(2,2), (3,1), (5,1), (133963,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc133963
  · decide +kernel

private theorem pc8358253 : Nat.Prime 8358253 := by
  apply prime_of_binary_lucas_certificate 8358253 2 [(2,2), (3,1), (7,1), (19,1), (5237,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5237
  · decide +kernel

private theorem pc14800307 : Nat.Prime 14800307 := by
  apply prime_of_binary_lucas_certificate 14800307 2 [(2,1), (7400153,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc7400153
  · decide +kernel

private theorem pc17302231 : Nat.Prime 17302231 := by
  apply prime_of_binary_lucas_certificate 17302231 13 [(2,1), (3,2), (5,1), (11,1), (17477,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc17477
  · decide +kernel

private theorem pc26205833 : Nat.Prime 26205833 := by
  apply prime_of_binary_lucas_certificate 26205833 3 [(2,3), (23,1), (73,1), (1951,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem pc31440677 : Nat.Prime 31440677 := by
  apply prime_of_binary_lucas_certificate 31440677 2 [(2,2), (37,1), (212437,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc212437
  · decide +kernel

private theorem pc34800307 : Nat.Prime 34800307 := by
  apply prime_of_binary_lucas_certificate 34800307 3 [(2,1), (3,1), (157,1), (36943,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc36943
  · decide +kernel

private theorem pc37379281 : Nat.Prime 37379281 := by
  apply prime_of_binary_lucas_certificate 37379281 29 [(2,4), (3,1), (5,1), (155747,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc155747
  · decide +kernel

private theorem pc40354519 : Nat.Prime 40354519 := by
  apply prime_of_binary_lucas_certificate 40354519 3 [(2,1), (3,1), (19,1), (53,1), (6679,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6679
  · decide +kernel

private theorem pc43313381 : Nat.Prime 43313381 := by
  apply prime_of_binary_lucas_certificate 43313381 3 [(2,2), (5,1), (11,1), (196879,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc196879
  · decide +kernel

private theorem pc43337279 : Nat.Prime 43337279 := by
  apply prime_of_binary_lucas_certificate 43337279 13 [(2,1), (509,1), (42571,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc42571
  · decide +kernel

private theorem pc45808937 : Nat.Prime 45808937 := by
  apply prime_of_binary_lucas_certificate 45808937 3 [(2,3), (193,1), (29669,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc29669
  · decide +kernel

private theorem pc60713381 : Nat.Prime 60713381 := by
  apply prime_of_binary_lucas_certificate 60713381 2 [(2,2), (5,1), (7,1), (13,1), (33359,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc33359
  · decide +kernel

private theorem pc60737279 : Nat.Prime 60737279 := by
  apply prime_of_binary_lucas_certificate 60737279 7 [(2,1), (7,1), (743,1), (5839,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5839
  · decide +kernel

private theorem pc74800307 : Nat.Prime 74800307 := by
  apply prime_of_binary_lucas_certificate 74800307 2 [(2,1), (7,1), (17,1), (43,1), (7309,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc7309
  · decide +kernel

private theorem pc101839321 : Nat.Prime 101839321 := by
  apply prime_of_binary_lucas_certificate 101839321 7 [(2,3), (3,2), (5,1), (11,1), (25717,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc25717
  · decide +kernel

private theorem pc160591499 : Nat.Prime 160591499 := by
  apply prime_of_binary_lucas_certificate 160591499 2 [(2,1), (43,1), (1867343,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc1867343
  · decide +kernel

private theorem pc169301809 : Nat.Prime 169301809 := by
  apply prime_of_binary_lucas_certificate 169301809 7 [(2,4), (3,2), (13,1), (90439,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc90439
  · decide +kernel

private theorem pc187299913 : Nat.Prime 187299913 := by
  apply prime_of_binary_lucas_certificate 187299913 5 [(2,3), (3,1), (7804163,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc7804163
  · decide +kernel

private theorem pc198138167 : Nat.Prime 198138167 := by
  apply prime_of_binary_lucas_certificate 198138167 5 [(2,1), (59,1), (181,1), (9277,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc9277
  · decide +kernel

private theorem pc224275687 : Nat.Prime 224275687 := by
  apply prime_of_binary_lucas_certificate 224275687 3 [(2,1), (3,1), (37379281,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc37379281
  · decide +kernel

private theorem pc277302043 : Nat.Prime 277302043 := by
  apply prime_of_binary_lucas_certificate 277302043 3 [(2,1), (3,4), (53,1), (32297,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc32297
  · decide +kernel

private theorem pc302038367 : Nat.Prime 302038367 := by
  apply prime_of_binary_lucas_certificate 302038367 7 [(2,1), (7,1), (233,1), (92593,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc92593
  · decide +kernel

private theorem pc367400153 : Nat.Prime 367400153 := by
  apply prime_of_binary_lucas_certificate 367400153 3 [(2,3), (7,1), (6560717,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc6560717
  · decide +kernel

private theorem pc396756709 : Nat.Prime 396756709 := by
  apply prime_of_binary_lucas_certificate 396756709 6 [(2,2), (3,1), (19,1), (269,1), (6469,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6469
  · decide +kernel

private theorem pc475683833 : Nat.Prime 475683833 := by
  apply prime_of_binary_lucas_certificate 475683833 3 [(2,3), (13,1), (4573883,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc4573883
  · decide +kernel

private theorem pc521547617 : Nat.Prime 521547617 := by
  apply prime_of_binary_lucas_certificate 521547617 3 [(2,5), (353,1), (46171,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc46171
  · decide +kernel

private theorem pc523840297 : Nat.Prime 523840297 := by
  apply prime_of_binary_lucas_certificate 523840297 13 [(2,3), (3,1), (7,1), (503,1), (6199,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6199
  · decide +kernel

private theorem pc734800307 : Nat.Prime 734800307 := by
  apply prime_of_binary_lucas_certificate 734800307 2 [(2,1), (367400153,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc367400153
  · decide +kernel

private theorem pc1204607431 : Nat.Prime 1204607431 := by
  apply prime_of_binary_lucas_certificate 1204607431 3 [(2,1), (3,3), (5,1), (13,1), (343193,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc343193
  · decide +kernel

private theorem pc1338137279 : Nat.Prime 1338137279 := by
  apply prime_of_binary_lucas_certificate 1338137279 13 [(2,1), (127,1), (5268257,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc5268257
  · decide +kernel

private theorem pc1927097989 : Nat.Prime 1927097989 := by
  apply prime_of_binary_lucas_certificate 1927097989 6 [(2,2), (3,1), (160591499,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc160591499
  · decide +kernel

private theorem pc2659529927 : Nat.Prime 2659529927 := by
  apply prime_of_binary_lucas_certificate 2659529927 5 [(2,1), (17747,1), (74929,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc17747
    · exact pc74929
  · decide +kernel

private theorem pc4334800307 : Nat.Prime 4334800307 := by
  apply prime_of_binary_lucas_certificate 4334800307 2 [(2,1), (2423,1), (894511,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc894511
  · decide +kernel

private theorem pc6074800307 : Nat.Prime 6074800307 := by
  apply prime_of_binary_lucas_certificate 6074800307 2 [(2,1), (2683,1), (1132091,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc2683
    · exact pc1132091
  · decide +kernel

private theorem pc6602562583 : Nat.Prime 6602562583 := by
  apply prime_of_binary_lucas_certificate 6602562583 3 [(2,1), (3,1), (7,1), (11,1), (277,1), (51593,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc51593
  · decide +kernel

private theorem pc7527351529 : Nat.Prime 7527351529 := by
  apply prime_of_binary_lucas_certificate 7527351529 7 [(2,3), (3,2), (17,1), (6149797,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc6149797
  · decide +kernel

private theorem pc8385747313 : Nat.Prime 8385747313 := by
  apply prime_of_binary_lucas_certificate 8385747313 5 [(2,4), (3,1), (241,1), (277,1), (2617,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc2617
  · decide +kernel

private theorem pc11281054613 : Nat.Prime 11281054613 := by
  apply prime_of_binary_lucas_certificate 11281054613 2 [(2,2), (163,1), (17302231,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc17302231
  · decide +kernel

private theorem pc13931431169 : Nat.Prime 13931431169 := by
  apply prime_of_binary_lucas_certificate 13931431169 3 [(2,8), (59,1), (922367,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc922367
  · decide +kernel

private theorem pc18775714213 : Nat.Prime 18775714213 := by
  apply prime_of_binary_lucas_certificate 18775714213 14 [(2,2), (3,2), (521547617,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc521547617
  · decide +kernel

private theorem pc19083455407 : Nat.Prime 19083455407 := by
  apply prime_of_binary_lucas_certificate 19083455407 5 [(2,1), (3,2), (1181,1), (897707,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc897707
  · decide +kernel

private theorem pc24009620189 : Nat.Prime 24009620189 := by
  apply prime_of_binary_lucas_certificate 24009620189 2 [(2,2), (16193,1), (370679,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc16193
    · exact pc370679
  · decide +kernel

private theorem pc26410250333 : Nat.Prime 26410250333 := by
  apply prime_of_binary_lucas_certificate 26410250333 2 [(2,2), (6602562583,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc6602562583
  · decide +kernel

private theorem pc31281054613 : Nat.Prime 31281054613 := by
  apply prime_of_binary_lucas_certificate 31281054613 6 [(2,2), (3,1), (17,1), (101,1), (1518203,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc1518203
  · decide +kernel

private theorem pc34329494743 : Nat.Prime 34329494743 := by
  apply prime_of_binary_lucas_certificate 34329494743 5 [(2,1), (3,1), (23279,1), (245783,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc23279
    · exact pc245783
  · decide +kernel

private theorem pc67583626007 : Nat.Prime 67583626007 := by
  apply prime_of_binary_lucas_certificate 67583626007 5 [(2,1), (13,1), (23,1), (263,1), (429719,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc429719
  · decide +kernel

private theorem pc71281054613 : Nat.Prime 71281054613 := by
  apply prime_of_binary_lucas_certificate 71281054613 2 [(2,2), (59,1), (302038367,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc302038367
  · decide +kernel

private theorem pc75157418899 : Nat.Prime 75157418899 := by
  apply prime_of_binary_lucas_certificate 75157418899 3 [(2,1), (3,2), (41,1), (101839321,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc101839321
  · decide +kernel

private theorem pc87286475981 : Nat.Prime 87286475981 := by
  apply prime_of_binary_lucas_certificate 87286475981 2 [(2,2), (5,1), (11,1), (396756709,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc396756709
  · decide +kernel

private theorem pc133814800307 : Nat.Prime 133814800307 := by
  apply prime_of_binary_lucas_certificate 133814800307 2 [(2,1), (11,1), (1097,1), (5544659,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5544659
  · decide +kernel

private theorem pc142775200643 : Nat.Prime 142775200643 := by
  apply prime_of_binary_lucas_certificate 142775200643 2 [(2,1), (557,1), (9719,1), (13187,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc9719
    · exact pc13187
  · decide +kernel

private theorem pc163338216281 : Nat.Prime 163338216281 := by
  apply prime_of_binary_lucas_certificate 163338216281 3 [(2,3), (5,1), (229,1), (457,1), (39019,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc39019
  · decide +kernel

private theorem pc177773350817 : Nat.Prime 177773350817 := by
  apply prime_of_binary_lucas_certificate 177773350817 3 [(2,5), (929,1), (1021,1), (5857,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5857
  · decide +kernel

private theorem pc217011922201 : Nat.Prime 217011922201 := by
  apply prime_of_binary_lucas_certificate 217011922201 11 [(2,3), (3,3), (5,2), (373,1), (107741,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc107741
  · decide +kernel

private theorem pc230769822253 : Nat.Prime 230769822253 := by
  apply prime_of_binary_lucas_certificate 230769822253 2 [(2,2), (3,1), (199,1), (1733,1), (55763,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc55763
  · decide +kernel

private theorem pc285550401287 : Nat.Prime 285550401287 := by
  apply prime_of_binary_lucas_certificate 285550401287 5 [(2,1), (142775200643,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc142775200643
  · decide +kernel

private theorem pc363338216281 : Nat.Prime 363338216281 := by
  apply prime_of_binary_lucas_certificate 363338216281 7 [(2,3), (3,2), (5,1), (13,1), (43,1), (1805497,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc1805497
  · decide +kernel

private theorem pc372794800307 : Nat.Prime 372794800307 := by
  apply prime_of_binary_lucas_certificate 372794800307 2 [(2,1), (29,1), (769,1), (8358253,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc8358253
  · decide +kernel

private theorem pc619520063989 : Nat.Prime 619520063989 := by
  apply prime_of_binary_lucas_certificate 619520063989 2 [(2,2), (3,1), (7,2), (23,1), (45808937,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc45808937
  · decide +kernel

private theorem pc731281054613 : Nat.Prime 731281054613 := by
  apply prime_of_binary_lucas_certificate 731281054613 2 [(2,2), (349,1), (523840297,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc523840297
  · decide +kernel

private theorem pc763338216281 : Nat.Prime 763338216281 := by
  apply prime_of_binary_lucas_certificate 763338216281 6 [(2,3), (5,1), (19083455407,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc19083455407
  · decide +kernel

private theorem pc1066640104903 : Nat.Prime 1066640104903 := by
  apply prime_of_binary_lucas_certificate 1066640104903 3 [(2,1), (3,1), (177773350817,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc177773350817
  · decide +kernel

private theorem pc1510720654589 : Nat.Prime 1510720654589 := by
  apply prime_of_binary_lucas_certificate 1510720654589 2 [(2,2), (409,1), (24919,1), (37057,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc24919
    · exact pc37057
  · decide +kernel

private theorem pc2632083147257 : Nat.Prime 2632083147257 := by
  apply prime_of_binary_lucas_certificate 2632083147257 3 [(2,3), (31,1), (263,1), (40354519,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc40354519
  · decide +kernel

private theorem pc3510720654589 : Nat.Prime 3510720654589 := by
  apply prime_of_binary_lucas_certificate 3510720654589 6 [(2,2), (3,2), (7,1), (13931431169,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc13931431169
  · decide +kernel

private theorem pc4331281054613 : Nat.Prime 4331281054613 := by
  apply prime_of_binary_lucas_certificate 4331281054613 2 [(2,2), (41,1), (26410250333,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc26410250333
  · decide +kernel

private theorem pc6071281054613 : Nat.Prime 6071281054613 := by
  apply prime_of_binary_lucas_certificate 6071281054613 2 [(2,2), (181,1), (8385747313,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc8385747313
  · decide +kernel

private theorem pc7363338216281 : Nat.Prime 7363338216281 := by
  apply prime_of_binary_lucas_certificate 7363338216281 3 [(2,3), (5,1), (66569,1), (2765303,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc66569
    · exact pc2765303
  · decide +kernel

private theorem pc7510720654589 : Nat.Prime 7510720654589 := by
  apply prime_of_binary_lucas_certificate 7510720654589 2 [(2,2), (37,1), (61,1), (631,1), (1318441,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc1318441
  · decide +kernel

private theorem pc33454083455407 : Nat.Prime 33454083455407 := by
  apply prime_of_binary_lucas_certificate 33454083455407 3 [(2,1), (3,3), (619520063989,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc619520063989
  · decide +kernel

private theorem pc43363338216281 : Nat.Prime 43363338216281 := by
  apply prime_of_binary_lucas_certificate 43363338216281 3 [(2,3), (5,1), (43,1), (53,1), (475683833,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc475683833
  · decide +kernel

private theorem pc60763338216281 : Nat.Prime 60763338216281 := by
  apply prime_of_binary_lucas_certificate 60763338216281 3 [(2,3), (5,1), (7,1), (217011922201,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc217011922201
  · decide +kernel

private theorem pc68616225101387 : Nat.Prime 68616225101387 := by
  apply prime_of_binary_lucas_certificate 68616225101387 2 [(2,1), (19,1), (29,1), (181,1), (4337,1), (79319,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc4337
    · exact pc79319
  · decide +kernel

private theorem pc73510720654589 : Nat.Prime 73510720654589 := by
  apply prime_of_binary_lucas_certificate 73510720654589 2 [(2,2), (7,1), (107,1), (131,1), (187299913,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc187299913
  · decide +kernel

private theorem pc93199083455407 : Nat.Prime 93199083455407 := by
  apply prime_of_binary_lucas_certificate 93199083455407 3 [(2,1), (3,1), (379,1), (5099,1), (8037781,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5099
    · exact pc8037781
  · decide +kernel

private theorem pc133811281054613 : Nat.Prime 133811281054613 := by
  apply prime_of_binary_lucas_certificate 133811281054613 2 [(2,2), (7,1), (43,1), (4241,1), (26205833,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc4241
    · exact pc26205833
  · decide +kernel

private theorem pc372791281054613 : Nat.Prime 372791281054613 := by
  apply prime_of_binary_lucas_certificate 372791281054613 2 [(2,2), (7,1), (197,1), (67583626007,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc67583626007
  · decide +kernel

private theorem pc433510720654589 : Nat.Prime 433510720654589 := by
  apply prime_of_binary_lucas_certificate 433510720654589 2 [(2,2), (390829,1), (277302043,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc390829
    · exact pc277302043
  · decide +kernel

private theorem pc607510720654589 : Nat.Prime 607510720654589 := by
  apply prime_of_binary_lucas_certificate 607510720654589 2 [(2,2), (4830611,1), (31440677,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc4830611
    · exact pc31440677
  · decide +kernel

private theorem pc1275659575059647 : Nat.Prime 1275659575059647 := by
  apply prime_of_binary_lucas_certificate 1275659575059647 5 [(2,1), (7,1), (23,1), (211,1), (18775714213,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc18775714213
  · decide +kernel

private theorem pc1338163338216281 : Nat.Prime 1338163338216281 := by
  apply prime_of_binary_lucas_certificate 1338163338216281 3 [(2,3), (5,1), (33454083455407,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc33454083455407
  · decide +kernel

private theorem pc1348553200574777 : Nat.Prime 1348553200574777 := by
  apply prime_of_binary_lucas_certificate 1348553200574777 3 [(2,3), (7,1), (19991,1), (1204607431,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc19991
    · exact pc1204607431
  · decide +kernel

private theorem pc3275659575059647 : Nat.Prime 3275659575059647 := by
  apply prime_of_binary_lucas_certificate 3275659575059647 3 [(2,1), (3,1), (223,1), (1061,1), (17749,1), (130003,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc17749
    · exact pc130003
  · decide +kernel

private theorem pc3727963338216281 : Nat.Prime 3727963338216281 := by
  apply prime_of_binary_lucas_certificate 3727963338216281 6 [(2,3), (5,1), (93199083455407,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc93199083455407
  · decide +kernel

private theorem pc7275659575059647 : Nat.Prime 7275659575059647 := by
  apply prime_of_binary_lucas_certificate 7275659575059647 5 [(2,1), (31,1), (693137,1), (169301809,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc693137
    · exact pc169301809
  · decide +kernel

private theorem pc9690874933900411 : Nat.Prime 9690874933900411 := by
  apply prime_of_binary_lucas_certificate 9690874933900411 2 [(2,1), (3,2), (5,1), (40487,1), (2659529927,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc40487
    · exact pc2659529927
  · decide +kernel

private theorem pc11215671754020221 : Nat.Prime 11215671754020221 := by
  apply prime_of_binary_lucas_certificate 11215671754020221 2 [(2,2), (5,1), (290999,1), (1927097989,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc290999
    · exact pc1927097989
  · decide +kernel

private theorem pc13381510720654589 : Nat.Prime 13381510720654589 := by
  apply prime_of_binary_lucas_certificate 13381510720654589 2 [(2,2), (31,1), (41,1), (2632083147257,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc2632083147257
  · decide +kernel

private theorem pc36637829787529823 : Nat.Prime 36637829787529823 := by
  apply prime_of_binary_lucas_certificate 36637829787529823 5 [(2,1), (64153,1), (285550401287,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc64153
    · exact pc285550401287
  · decide +kernel

private theorem pc37279510720654589 : Nat.Prime 37279510720654589 := by
  apply prime_of_binary_lucas_certificate 37279510720654589 2 [(2,2), (67,1), (193,1), (401,1), (677,1), (2654881,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc2654881
  · decide +kernel

private theorem pc48003071281054613 : Nat.Prime 48003071281054613 := by
  apply prime_of_binary_lucas_certificate 48003071281054613 2 [(2,2), (11251,1), (1066640104903,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc11251
    · exact pc1066640104903
  · decide +kernel

private theorem pc73275659575059647 : Nat.Prime 73275659575059647 := by
  apply prime_of_binary_lucas_certificate 73275659575059647 5 [(2,1), (36637829787529823,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc36637829787529823
  · decide +kernel

private theorem pc216637829787529823 : Nat.Prime 216637829787529823 := by
  apply prime_of_binary_lucas_certificate 216637829787529823 5 [(2,1), (7,1), (19,1), (197,1), (5483,1), (11909,1), (63313,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc5483
    · exact pc11909
    · exact pc63313
  · decide +kernel

private theorem pc433275659575059647 : Nat.Prime 433275659575059647 := by
  apply prime_of_binary_lucas_certificate 433275659575059647 5 [(2,1), (216637829787529823,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc216637829787529823
  · decide +kernel

private theorem pc480030763338216281 : Nat.Prime 480030763338216281 := by
  apply prime_of_binary_lucas_certificate 480030763338216281 3 [(2,3), (5,1), (41,1), (461,1), (653197,1), (972031,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc653197
    · exact pc972031
  · decide +kernel

private theorem pc607275659575059647 : Nat.Prime 607275659575059647 := by
  apply prime_of_binary_lucas_certificate 607275659575059647 5 [(2,1), (109,1), (157,1), (739,1), (24009620189,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc24009620189
  · decide +kernel

private theorem pc766101604837083563 : Nat.Prime 766101604837083563 := by
  apply prime_of_binary_lucas_certificate 766101604837083563 2 [(2,1), (107,1), (104281,1), (34329494743,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc104281
    · exact pc34329494743
  · decide +kernel

private theorem pc4222523825343488411 : Nat.Prime 4222523825343488411 := by
  apply prime_of_binary_lucas_certificate 4222523825343488411 6 [(2,1), (5,1), (1201,1), (9283,1), (15331,1), (2470417,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc9283
    · exact pc15331
    · exact pc2470417
  · decide +kernel

private theorem pc4800307510720654589 : Nat.Prime 4800307510720654589 := by
  apply prime_of_binary_lucas_certificate 4800307510720654589 2 [(2,2), (107,1), (11215671754020221,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc11215671754020221
  · decide +kernel

private theorem pc13381275659575059647 : Nat.Prime 13381275659575059647 := by
  apply prime_of_binary_lucas_certificate 13381275659575059647 5 [(2,1), (107,1), (491,1), (1459,1), (87286475981,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc87286475981
  · decide +kernel

private theorem pc37279275659575059647 : Nat.Prime 37279275659575059647 := by
  apply prime_of_binary_lucas_certificate 37279275659575059647 5 [(2,1), (86951,1), (1081919,1), (198138167,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · exact pc86951
    · exact pc1081919
    · exact pc198138167
  · decide +kernel

private theorem pc128105461363338216281 : Nat.Prime 128105461363338216281 := by
  apply prime_of_binary_lucas_certificate 128105461363338216281 3 [(2,3), (5,1), (113,1), (1297,1), (2903,1), (7527351529,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc2903
    · exact pc7527351529
  · decide +kernel

private theorem pc1281054613510720654589 : Nat.Prime 1281054613510720654589 := by
  apply prime_of_binary_lucas_certificate 1281054613510720654589 2 [(2,2), (19,1), (224275687,1), (75157418899,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc224275687
    · exact pc75157418899
  · decide +kernel

private theorem pc4800307275659575059647 : Nat.Prime 4800307275659575059647 := by
  apply prime_of_binary_lucas_certificate 4800307275659575059647 5 [(2,1), (7,1), (254257,1), (1348553200574777,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact pc254257
    · exact pc1348553200574777
  · decide +kernel

private theorem pc63338216281510720654589 : Nat.Prime 63338216281510720654589 := by
  apply prime_of_binary_lucas_certificate 63338216281510720654589 2 [(2,2), (11,1), (1879,1), (766101604837083563,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc766101604837083563
  · decide +kernel

private theorem pc1281054613275659575059647 : Nat.Prime 1281054613275659575059647 := by
  apply prime_of_binary_lucas_certificate 1281054613275659575059647 5 [(2,1), (151693,1), (4222523825343488411,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc151693
    · exact pc4222523825343488411
  · decide +kernel

private theorem pc31669108140637829787529823 : Nat.Prime 31669108140637829787529823 := by
  apply prime_of_binary_lucas_certificate 31669108140637829787529823 5 [(2,1), (230769822253,1), (68616225101387,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact pc230769822253
    · exact pc68616225101387
  · decide +kernel

private theorem pc63338216281275659575059647 : Nat.Prime 63338216281275659575059647 := by
  apply prime_of_binary_lucas_certificate 63338216281275659575059647 5 [(2,1), (31669108140637829787529823,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact pc31669108140637829787529823
  · decide +kernel

private theorem pc510720654589275659575059647 : Nat.Prime 510720654589275659575059647 := by
  apply prime_of_binary_lucas_certificate 510720654589275659575059647 5 [(2,1), (43,1), (197,1), (3110683,1), (9690874933900411,1)] (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pc3110683
    · exact pc9690874933900411
  · decide +kernel

open OMA.S_oeis_a088647

theorem nextPrime1 (x : ℕ) (h : x ∈ ([1] : List ℕ)) : (concatenate x 3).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [show concatenate 1 3 = 13 by decide +kernel]
    decide +kernel

theorem nextPrime2 (x : ℕ) (h : x ∈ ([1, 3] : List ℕ)) : (concatenate x 7).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [show concatenate 1 7 = 17 by decide +kernel]
    decide +kernel
  · rw [show concatenate 3 7 = 37 by decide +kernel]
    decide +kernel

theorem nextPrime3 (x : ℕ) (h : x ∈ ([1, 3, 7] : List ℕ)) : (concatenate x 73).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [show concatenate 1 73 = 173 by decide +kernel]
    decide +kernel
  · rw [show concatenate 3 73 = 373 by decide +kernel]
    decide +kernel
  · rw [show concatenate 7 73 = 773 by decide +kernel]
    decide +kernel

theorem nextPrime4 (x : ℕ) (h : x ∈ ([1, 3, 7, 73] : List ℕ)) : (concatenate x 433).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [show concatenate 1 433 = 1433 by decide +kernel]
    decide +kernel
  · rw [show concatenate 3 433 = 3433 by decide +kernel]
    exact pc3433
  · rw [show concatenate 7 433 = 7433 by decide +kernel]
    exact pc7433
  · rw [show concatenate 73 433 = 73433 by decide +kernel]
    exact pc73433

theorem nextPrime5 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433] : List ℕ)) : (concatenate x 607).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 607 = 1607 by decide +kernel]
    decide +kernel
  · rw [show concatenate 3 607 = 3607 by decide +kernel]
    exact pc3607
  · rw [show concatenate 7 607 = 7607 by decide +kernel]
    exact pc7607
  · rw [show concatenate 73 607 = 73607 by decide +kernel]
    exact pc73607
  · rw [show concatenate 433 607 = 433607 by decide +kernel]
    exact pc433607

theorem nextPrime6 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607] : List ℕ)) : (concatenate x 13381).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 13381 = 113381 by decide +kernel]
    exact pc113381
  · rw [show concatenate 3 13381 = 313381 by decide +kernel]
    exact pc313381
  · rw [show concatenate 7 13381 = 713381 by decide +kernel]
    exact pc713381
  · rw [show concatenate 73 13381 = 7313381 by decide +kernel]
    exact pc7313381
  · rw [show concatenate 433 13381 = 43313381 by decide +kernel]
    exact pc43313381
  · rw [show concatenate 607 13381 = 60713381 by decide +kernel]
    exact pc60713381

theorem nextPrime7 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381] : List ℕ)) : (concatenate x 37279).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 37279 = 137279 by decide +kernel]
    exact pc137279
  · rw [show concatenate 3 37279 = 337279 by decide +kernel]
    exact pc337279
  · rw [show concatenate 7 37279 = 737279 by decide +kernel]
    exact pc737279
  · rw [show concatenate 73 37279 = 7337279 by decide +kernel]
    exact pc7337279
  · rw [show concatenate 433 37279 = 43337279 by decide +kernel]
    exact pc43337279
  · rw [show concatenate 607 37279 = 60737279 by decide +kernel]
    exact pc60737279
  · rw [show concatenate 13381 37279 = 1338137279 by decide +kernel]
    exact pc1338137279

theorem nextPrime8 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279] : List ℕ)) : (concatenate x 4800307).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 4800307 = 14800307 by decide +kernel]
    exact pc14800307
  · rw [show concatenate 3 4800307 = 34800307 by decide +kernel]
    exact pc34800307
  · rw [show concatenate 7 4800307 = 74800307 by decide +kernel]
    exact pc74800307
  · rw [show concatenate 73 4800307 = 734800307 by decide +kernel]
    exact pc734800307
  · rw [show concatenate 433 4800307 = 4334800307 by decide +kernel]
    exact pc4334800307
  · rw [show concatenate 607 4800307 = 6074800307 by decide +kernel]
    exact pc6074800307
  · rw [show concatenate 13381 4800307 = 133814800307 by decide +kernel]
    exact pc133814800307
  · rw [show concatenate 37279 4800307 = 372794800307 by decide +kernel]
    exact pc372794800307

theorem nextPrime9 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307] : List ℕ)) : (concatenate x 1281054613).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 1281054613 = 11281054613 by decide +kernel]
    exact pc11281054613
  · rw [show concatenate 3 1281054613 = 31281054613 by decide +kernel]
    exact pc31281054613
  · rw [show concatenate 7 1281054613 = 71281054613 by decide +kernel]
    exact pc71281054613
  · rw [show concatenate 73 1281054613 = 731281054613 by decide +kernel]
    exact pc731281054613
  · rw [show concatenate 433 1281054613 = 4331281054613 by decide +kernel]
    exact pc4331281054613
  · rw [show concatenate 607 1281054613 = 6071281054613 by decide +kernel]
    exact pc6071281054613
  · rw [show concatenate 13381 1281054613 = 133811281054613 by decide +kernel]
    exact pc133811281054613
  · rw [show concatenate 37279 1281054613 = 372791281054613 by decide +kernel]
    exact pc372791281054613
  · rw [show concatenate 4800307 1281054613 = 48003071281054613 by decide +kernel]
    exact pc48003071281054613

theorem nextPrime10 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613] : List ℕ)) : (concatenate x 63338216281).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 63338216281 = 163338216281 by decide +kernel]
    exact pc163338216281
  · rw [show concatenate 3 63338216281 = 363338216281 by decide +kernel]
    exact pc363338216281
  · rw [show concatenate 7 63338216281 = 763338216281 by decide +kernel]
    exact pc763338216281
  · rw [show concatenate 73 63338216281 = 7363338216281 by decide +kernel]
    exact pc7363338216281
  · rw [show concatenate 433 63338216281 = 43363338216281 by decide +kernel]
    exact pc43363338216281
  · rw [show concatenate 607 63338216281 = 60763338216281 by decide +kernel]
    exact pc60763338216281
  · rw [show concatenate 13381 63338216281 = 1338163338216281 by decide +kernel]
    exact pc1338163338216281
  · rw [show concatenate 37279 63338216281 = 3727963338216281 by decide +kernel]
    exact pc3727963338216281
  · rw [show concatenate 4800307 63338216281 = 480030763338216281 by decide +kernel]
    exact pc480030763338216281
  · rw [show concatenate 1281054613 63338216281 = 128105461363338216281 by decide +kernel]
    exact pc128105461363338216281

theorem nextPrime11 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281] : List ℕ)) : (concatenate x 510720654589).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 510720654589 = 1510720654589 by decide +kernel]
    exact pc1510720654589
  · rw [show concatenate 3 510720654589 = 3510720654589 by decide +kernel]
    exact pc3510720654589
  · rw [show concatenate 7 510720654589 = 7510720654589 by decide +kernel]
    exact pc7510720654589
  · rw [show concatenate 73 510720654589 = 73510720654589 by decide +kernel]
    exact pc73510720654589
  · rw [show concatenate 433 510720654589 = 433510720654589 by decide +kernel]
    exact pc433510720654589
  · rw [show concatenate 607 510720654589 = 607510720654589 by decide +kernel]
    exact pc607510720654589
  · rw [show concatenate 13381 510720654589 = 13381510720654589 by decide +kernel]
    exact pc13381510720654589
  · rw [show concatenate 37279 510720654589 = 37279510720654589 by decide +kernel]
    exact pc37279510720654589
  · rw [show concatenate 4800307 510720654589 = 4800307510720654589 by decide +kernel]
    exact pc4800307510720654589
  · rw [show concatenate 1281054613 510720654589 = 1281054613510720654589 by decide +kernel]
    exact pc1281054613510720654589
  · rw [show concatenate 63338216281 510720654589 = 63338216281510720654589 by decide +kernel]
    exact pc63338216281510720654589

theorem nextPrime12 (x : ℕ) (h : x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ)) : (concatenate x 275659575059647).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show concatenate 1 275659575059647 = 1275659575059647 by decide +kernel]
    exact pc1275659575059647
  · rw [show concatenate 3 275659575059647 = 3275659575059647 by decide +kernel]
    exact pc3275659575059647
  · rw [show concatenate 7 275659575059647 = 7275659575059647 by decide +kernel]
    exact pc7275659575059647
  · rw [show concatenate 73 275659575059647 = 73275659575059647 by decide +kernel]
    exact pc73275659575059647
  · rw [show concatenate 433 275659575059647 = 433275659575059647 by decide +kernel]
    exact pc433275659575059647
  · rw [show concatenate 607 275659575059647 = 607275659575059647 by decide +kernel]
    exact pc607275659575059647
  · rw [show concatenate 13381 275659575059647 = 13381275659575059647 by decide +kernel]
    exact pc13381275659575059647
  · rw [show concatenate 37279 275659575059647 = 37279275659575059647 by decide +kernel]
    exact pc37279275659575059647
  · rw [show concatenate 4800307 275659575059647 = 4800307275659575059647 by decide +kernel]
    exact pc4800307275659575059647
  · rw [show concatenate 1281054613 275659575059647 = 1281054613275659575059647 by decide +kernel]
    exact pc1281054613275659575059647
  · rw [show concatenate 63338216281 275659575059647 = 63338216281275659575059647 by decide +kernel]
    exact pc63338216281275659575059647
  · rw [show concatenate 510720654589 275659575059647 = 510720654589275659575059647 by decide +kernel]
    exact pc510720654589275659575059647

end ConcatPositive

namespace ConcatObstruction

open OMA.S_oeis_a088647

/-- Once the prefix covers a whole residue system modulo q, the decimal shift
permutes it when 10 is invertible. Some concatenation then vanishes modulo q. -/
theorem blockedSuffix {a : ℕ → ℕ} {q k m : ℕ} (hq : 1 < q)
    (hcop : Nat.Coprime 10 q) (hm : q < m)
    (cover : ∀ r : ZMod q, ∃ i < k, (a i : ZMod q) = r) :
    ∃ i < k, ¬ (concatenate (a i) m).Prime := by
  let u := (ZMod.unitOfCoprime 10 hcop) ^ (Nat.digits 10 m).length
  obtain ⟨i, hi, he⟩ := cover (-(m : ZMod q) * ↑(u⁻¹))
  refine ⟨i, hi, fun hp => ?_⟩
  have hz : ((concatenate (a i) m : ℕ) : ZMod q) = 0 := by
    simp only [concatenate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (a i : ZMod q) * ↑u + m = 0
    rw [he]
    simp [mul_assoc]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hl : q < concatenate (a i) m := by unfold concatenate; omega
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

/-- A finite prefix covering every residue prevents an infinite greedy sequence. -/
theorem coveredStops {a : ℕ → ℕ} {q k : ℕ} (hq : 1 < q)
    (hcop : Nat.Coprime 10 q)
    (cover : ∀ r : ZMod q, ∃ i < k, (a i : ZMod q) = r) :
    ¬ FollowsRule a := by
  intro ha
  have growth (n : ℕ) : n + 1 ≤ a (n + 1) := by
    induction n with
    | zero => simp [ha.2.1]
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha.2.2 n).1.1)
  let n := q + k
  have hm : q < a (n + 2) := (show q < n + 1 + 1 by dsimp [n]; omega).trans_le (growth (n + 1))
  obtain ⟨i, hi, hnp⟩ := blockedSuffix hq hcop hm cover
  exact hnp ((ha.2.2 n).1.2 i (by dsimp [n]; omega))

theorem fifteenDigitsStops {a : ℕ → ℕ} {k : ℕ}
    (values : ∀ x ∈ ([1, 3, 7, 433, 607, 13381] : List ℕ), ∃ i < k + 2, a i = x)
    (hd : (Nat.digits 10 (a (k + 2))).length = 15) :
    ¬ FollowsRule a := by
  intro ha
  let m := a (k + 2)
  have hm : 7 < m := by
    by_contra! h
    change (Nat.digits 10 m).length = 15 at hd
    have short : ∀ t : Fin 8, (Nat.digits 10 t.val).length ≠ 15 := by decide +kernel
    exact short ⟨m, by omega⟩ hd
  have six : ∀ r : ZMod 7, r ≠ 2 →
      ([1, 3, 7, 433, 607, 13381] : List ℕ).any (fun x => decide ((x : ZMod 7) = r)) = true := by decide
  have old (r : ZMod 7) (hr : r ≠ 2) : ∃ i < k + 2, (a i : ZMod 7) = r := by
    obtain ⟨x, hx, he⟩ := List.any_eq_true.mp (six r hr)
    obtain ⟨i, hi, hxi⟩ := values x hx
    exact ⟨i, hi, by rw [hxi]; exact of_decide_eq_true he⟩
  have fresh : (m : ZMod 7) = 2 := by
    by_contra hn
    obtain ⟨i, hi, he⟩ := old _ hn
    have shift : (10 : ZMod 7) ^ 15 = -1 := by decide
    have hz : ((concatenate (a i) m : ℕ) : ZMod 7) = 0 := by
      simp only [concatenate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      change (a i : ZMod 7) * 10 ^ (Nat.digits 10 (a (k + 2))).length + m = 0
      rw [hd, shift, he]
      ring
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hp : (concatenate (a i) m).Prime := (ha.2.2 k).1.2 i hi
    have hgt : 7 < concatenate (a i) m := by unfold concatenate; omega
    rcases hp.eq_one_or_self_of_dvd 7 hdiv with h | h <;> omega
  apply coveredStops (q := 7) (k := k + 3) (by decide) (by decide) _ ha
  intro r
  by_cases h : r = 2
  · exact ⟨k + 2, by omega, fresh.trans h.symm⟩
  · obtain ⟨i, hi, he⟩ := old r h
    exact ⟨i, by omega, he⟩



end ConcatObstruction

namespace OMA.R_oeis_a088647_R1

open OMA.S_oeis_a088647

/-- For each of the first ten transitions, exclude every strictly earlier suffix. -/
def H1 : Prop :=
  let terms : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281]
  ∀ j : Fin 10, ∀ m : ℕ, terms.getD j 0 < m → m < terms.getD (j.val + 1) 0 →
    ∃ x ∈ terms.take (j.val + 1), ¬ (concatenate x m).Prime

/-- The eleven-term prefix has no successor before 510720654589. -/
def H2 : Prop :=
  ∀ m : ℕ, 63338216281 < m → m < 510720654589 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281] : List ℕ), ¬ (concatenate x m).Prime

/-- Exclude the 12- and 13-digit candidates after the twelfth distinct term. -/
def H3 : Prop :=
  ∀ m : ℕ, 510720654589 < m → m < 10000000000000 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime

/-- Exclude all the 14-digit candidates for that same prefix. -/
def H4 : Prop :=
  ∀ m : ℕ, 10000000000000 ≤ m → m < 100000000000000 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime

open ConcatPositive

private theorem extendHistory {a : ℕ → ℕ} {n y : ℕ} {xs : List ℕ}
    (history : ∀ x, x ∈ xs ↔ ∃ i < n, a i = x) (eqn : a n = y) :
    ∀ x, x ∈ xs ++ [y] ↔ ∃ i < n + 1, a i = x := by
  intro x
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro (hx | rfl)
    · obtain ⟨i, hi, e⟩ := (history x).mp hx
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, eqn⟩
  · rintro ⟨i, hi, e⟩
    by_cases h : i < n
    · exact Or.inl ((history x).mpr ⟨i, h, e⟩)
    · have : i = n := by omega
      subst i
      exact Or.inr (e.symm.trans eqn)

private theorem bracketStep {a : ℕ → ℕ} (rule : FollowsRule a)
    {n lo upper bound : ℕ} {xs : List ℕ}
    (history : ∀ x, x ∈ xs ↔ ∃ i < n + 2, a i = x)
    (prev : a (n + 1) = lo) (rise : lo < upper)
    (pos : ∀ x ∈ xs, (concatenate x upper).Prime)
    (gap : ∀ m : ℕ, lo < m → m < bound → ∃ x ∈ xs, ¬ (concatenate x m).Prime) :
    bound ≤ a (n + 2) ∧ a (n + 2) ≤ upper := by
  have least := rule.2.2 n
  constructor
  · by_contra! less
    obtain ⟨x, hx, bad⟩ := gap _ (prev ▸ least.1.1) less
    obtain ⟨i, hi, he⟩ := (history x).mp hx
    exact bad (he ▸ least.1.2 i hi)
  · apply least.2
    refine ⟨prev ▸ rise, ?_⟩
    exact fun i hi => pos _ ((history _).mpr ⟨i, hi, rfl⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a088647.main := by
  rintro h1 h2 h3 h4 ⟨a, rule⟩
  have e1 : a 1 = 1 := rule.2.1
  have hist0 : ∀ x, x ∈ ([1] : List ℕ) ↔ ∃ i < 2, a i = x := by
    intro x
    constructor
    · intro hx
      exact ⟨1, by decide, e1.trans (List.mem_singleton.mp hx).symm⟩
    · rintro ⟨i, hi, he⟩
      interval_cases i <;> simp_all [rule.1]
  have b0 := bracketStep rule (n := 0) (bound := 3) hist0 e1
    (by decide : 1 < 3) nextPrime1 (h1 ⟨0, by decide⟩)
  have e2 : a 2 = 3 := le_antisymm b0.2 b0.1
  have hist1 := extendHistory hist0 e2
  have b1 := bracketStep rule (n := 1) (bound := 7) hist1 e2
    (by decide : 3 < 7) nextPrime2 (h1 ⟨1, by decide⟩)
  have e3 : a 3 = 7 := le_antisymm b1.2 b1.1
  have hist2 := extendHistory hist1 e3
  have b2 := bracketStep rule (n := 2) (bound := 73) hist2 e3
    (by decide : 7 < 73) nextPrime3 (h1 ⟨2, by decide⟩)
  have e4 : a 4 = 73 := le_antisymm b2.2 b2.1
  have hist3 := extendHistory hist2 e4
  have b3 := bracketStep rule (n := 3) (bound := 433) hist3 e4
    (by decide : 73 < 433) nextPrime4 (h1 ⟨3, by decide⟩)
  have e5 : a 5 = 433 := le_antisymm b3.2 b3.1
  have hist4 := extendHistory hist3 e5
  have b4 := bracketStep rule (n := 4) (bound := 607) hist4 e5
    (by decide : 433 < 607) nextPrime5 (h1 ⟨4, by decide⟩)
  have e6 : a 6 = 607 := le_antisymm b4.2 b4.1
  have hist5 := extendHistory hist4 e6
  have b5 := bracketStep rule (n := 5) (bound := 13381) hist5 e6
    (by decide : 607 < 13381) nextPrime6 (h1 ⟨5, by decide⟩)
  have e7 : a 7 = 13381 := le_antisymm b5.2 b5.1
  have hist6 := extendHistory hist5 e7
  have b6 := bracketStep rule (n := 6) (bound := 37279) hist6 e7
    (by decide : 13381 < 37279) nextPrime7 (h1 ⟨6, by decide⟩)
  have e8 : a 8 = 37279 := le_antisymm b6.2 b6.1
  have hist7 := extendHistory hist6 e8
  have b7 := bracketStep rule (n := 7) (bound := 4800307) hist7 e8
    (by decide : 37279 < 4800307) nextPrime8 (h1 ⟨7, by decide⟩)
  have e9 : a 9 = 4800307 := le_antisymm b7.2 b7.1
  have hist8 := extendHistory hist7 e9
  have b8 := bracketStep rule (n := 8) (bound := 1281054613) hist8 e9
    (by decide : 4800307 < 1281054613) nextPrime9 (h1 ⟨8, by decide⟩)
  have e10 : a 10 = 1281054613 := le_antisymm b8.2 b8.1
  have hist9 := extendHistory hist8 e10
  have b9 := bracketStep rule (n := 9) (bound := 63338216281) hist9 e10
    (by decide : 1281054613 < 63338216281) nextPrime10 (h1 ⟨9, by decide⟩)
  have e11 : a 11 = 63338216281 := le_antisymm b9.2 b9.1
  have hist10 := extendHistory hist9 e11
  have b10 := bracketStep rule (n := 10) (bound := 510720654589) hist10 e11
    (by decide : 63338216281 < 510720654589) nextPrime11 h2
  have e12 : a 12 = 510720654589 := le_antisymm b10.2 b10.1
  have hist11 := extendHistory hist10 e12
  have lastGap (m : ℕ) (lo : 510720654589 < m) (hi : m < 100000000000000) :
      ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime := by
    by_cases h : m < 10000000000000
    · exact h3 m lo h
    · exact h4 m (by omega) hi
  have bounds := bracketStep rule (n := 11) hist11 e12
    (by decide : 510720654589 < 275659575059647) nextPrime12 lastGap
  change 100000000000000 ≤ a 13 ∧ a 13 ≤ 275659575059647 at bounds
  have width : (Nat.digits 10 (a 13)).length = 15 := by
    have lo := (Nat.lt_digits_length_iff (by decide : 1 < 10) (a 13) (k := 14)).mpr
      (by norm_num; omega)
    have hi := (Nat.digits_length_le_iff (by decide : 1 < 10) (a 13) (k := 15)).mpr
      (by norm_num; omega)
    omega
  apply ConcatObstruction.fifteenDigitsStops (a := a) (k := 11) _ width rule
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, e1⟩
  · exact ⟨2, by decide, e2⟩
  · exact ⟨3, by decide, e3⟩
  · exact ⟨5, by decide, e5⟩
  · exact ⟨6, by decide, e6⟩
  · exact ⟨7, by decide, e7⟩

end OMA.R_oeis_a088647_R1
