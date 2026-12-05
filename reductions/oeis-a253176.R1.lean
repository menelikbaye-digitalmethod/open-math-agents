import OMAStatements.S_oeis_a253176

/-!
# Twin-prime witnesses for A253176

Check explicit exponents where both primes are known. The larger primes are checked
with Lucas certificates. Modular squaring and certificate verification follow the
merged reduction for MSE 4756846.
-/

namespace OMA.R_oeis_a253176_R1

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

private theorem prime_2586051348529153 : Nat.Prime 2586051348529153 := by
  refine prime_from_factors 2586051348529153 10 (List.replicate 44 2 ++ List.replicate 2 7 ++ [3])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2832476833 : Nat.Prime 2832476833 := by
  refine prime_from_factors 2832476833 23 (List.replicate 5 2 ++ List.replicate 2 3 ++ [19, 431, 1201])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 431 ∨ q = 1201 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 431 ∨ q = 1201 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_25860513485291 : Nat.Prime 25860513485291 := by
  refine prime_from_factors 25860513485291 2 ([2, 5, 11, 83, 2832476833])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 83 ∨ q = 2832476833 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2832476833
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 83 ∨ q = 2832476833 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_51721026970583 : Nat.Prime 51721026970583 := by
  refine prime_from_factors 51721026970583 5 ([2, 25860513485291])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 25860513485291 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl
    · norm_num
    · exact prime_25860513485291
  · intro q hq
    have hcases : q = 2 ∨ q = 25860513485291 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl <;> decide +kernel

private theorem prime_2586051348529151 : Nat.Prime 2586051348529151 := by
  refine prime_from_factors 2586051348529151 19 (List.replicate 2 5 ++ [2, 51721026970583])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 51721026970583 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_51721026970583
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 51721026970583 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel

private theorem prime_14637248544769 : Nat.Prime 14637248544769 := by
  refine prime_from_factors 14637248544769 31 (List.replicate 36 2 ++ [3, 71])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 71 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 71 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel

private theorem prime_318201055321 : Nat.Prime 318201055321 := by
  refine prime_from_factors 318201055321 11 (List.replicate 3 2 ++ [3, 5, 15227, 174143])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 15227 ∨ q = 174143 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 15227 ∨ q = 174143 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_14637248544767 : Nat.Prime 14637248544767 := by
  refine prime_from_factors 14637248544767 5 ([2, 23, 318201055321])
    (by decide) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q hq
    have hcases : q = 2 ∨ q = 23 ∨ q = 318201055321 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_318201055321
  · intro q hq
    have hcases : q = 2 ∨ q = 23 ∨ q = 318201055321 := by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel

/-- The outstanding inputs divisible by three. -/
def H1 : Prop :=
  ∀ n ∈ ({51, 57, 63, 75} : Finset ℕ),
    ∃ k : ℕ, (3 * n * 2 ^ k + 1).Prime ∧ (3 * n * 2 ^ k - 1).Prime

/-- The outstanding inputs coprime to three. -/
def H2 : Prop :=
  ∀ n ∈ ({37, 41, 53, 61, 73} : Finset ℕ),
    ∃ k : ℕ, (3 * n * 2 ^ k + 1).Prime ∧ (3 * n * 2 ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253176.main := by
  intro h1 h2 n hn hn'
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact h2 37 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact h2 41 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨44, prime_2586051348529153, prime_2586051348529151⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact h1 51 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact h2 53 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact h1 57 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact h2 61 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact h1 63 (by decide)
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨36, prime_14637248544769, prime_14637248544767⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact h2 73 (by decide)
  · obtain ⟨k, hp, hm⟩ := h2 37 (by decide)
    cases k with
    | zero => norm_num at hp
    | succ k =>
      have he : 3 * 37 * 2 ^ (k + 1) = 3 * 74 * 2 ^ k := by rw [pow_succ]; ring
      rw [he] at hp hm
      exact ⟨k, hp, hm⟩
  · exact h1 75 (by decide)
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩

end OMA.R_oeis_a253176_R1
