import OMAReductions.R_oeis_a065069_R1

/-!
# Which proper divisors in A065069 still need a Fibonacci squarefreeness proof?

The 41 inputs have 156 different proper divisors and 77 divisibility-maximal
ones. Certificates below prove 46 of the maximal values squarefree. The 31
remaining indices are split according to the public factor records: 13 partial
factorizations and 18 complete factorizations still needing Lean certificates.
Both hypotheses are exact Fibonacci statements with explicit lists of indices.

Factors were obtained from https://factordb.com/api on 2026-12-03 and checked
in Lean. The modular exponentiation and Lucas primality verifier are adapted
from @muhuuh's accepted proof of `oeis-a086558.R1.H2`. The divisor table and
Fibonacci certificates are by @laurilehtinen for https://oeis.org/A065069.
-/


namespace SquarefreeFibonacci

private def indices : List ℕ := [6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979, 1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378, 4556, 4753, 4970, 5513, 6394, 7868, 8841, 9453, 10712, 12403, 13508, 13546, 15051, 16256, 17030, 17267, 18023, 18721, 19503, 20827, 21206]

private def maximal : List ℕ := [15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51, 55, 58, 68, 69, 70, 73, 79, 87, 89, 99, 104, 113, 118, 128, 130, 149, 157, 164, 172, 183, 193, 203, 233, 268, 269, 278, 305, 353, 376, 398, 410, 411, 477, 519, 557, 679, 710, 824, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1711, 1773, 2189, 2278, 2485, 2947, 3151, 3197, 3406, 3934, 5017, 5356, 6501, 6754, 6773, 8128, 8515, 10603]

private theorem index_pos : indices.all (fun n => decide (0 < n)) = true := by decide +kernel

private theorem forward_cover : maximal.all (fun m => indices.any (fun n =>
    n % m == 0 && m != n)) = true := by decide +kernel

private theorem reverse_cover : indices.all (fun n => n.primeFactorsList.all (fun p =>
    maximal.any (fun m => m % (n / p) == 0))) = true := by decide +kernel

private theorem published : OMA.R_oeis_a065069_R1.H2 ↔
    ∀ n ∈ indices, ∀ k : ℕ, k ∣ n → k ≠ n → Squarefree (Nat.fib k) := by
  simp [OMA.R_oeis_a065069_R1.H2, indices]

/-- The 156 different proper divisors reduce to these 77 incomparable indices. -/
theorem maximal_iff : OMA.R_oeis_a065069_R1.H2 ↔ ∀ m ∈ maximal, Squarefree (Nat.fib m) := by
  rw [published]
  constructor
  · intro h m hm
    obtain ⟨n, hn, test⟩ := List.any_eq_true.mp (List.all_eq_true.mp forward_cover m hm)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at test
    exact h n hn m (Nat.dvd_of_mod_eq_zero test.1) test.2
  · intro h n hn k hkn hne
    have hn0 : 0 < n := of_decide_eq_true (List.all_eq_true.mp index_pos n hn)
    obtain ⟨t, ht⟩ := hkn
    have ht1 : t ≠ 1 := fun e => hne (by simpa [e] using ht.symm)
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨d, hd⟩ := hpt
    have he : n = (k * d) * p := by rw [ht, hd]; ring
    have hpn : p ∣ n := by rw [he]; exact dvd_mul_left _ _
    have hpL := (Nat.mem_primeFactorsList_iff_dvd hn0.ne' hp).2 hpn
    obtain ⟨m, hm, test⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp reverse_cover n hn) p hpL)
    have hkm : n / p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp test)
    have hq : n / p = k * d := by rw [he, Nat.mul_div_cancel _ hp.pos]
    have hdiv : k ∣ m := (show k ∣ n / p by rw [hq]; exact dvd_mul_right _ _).trans hkm
    exact (h m hm).squarefree_of_dvd (Nat.fib_dvd _ _ hdiv)

end SquarefreeFibonacci


namespace SquarefreeFibonacci.Certificates


/-- `pm m f b e` is `b ^ e % m` when `e < 2 ^ f` (binary exponentiation with fuel `f`). -/
private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m else (if e % 2 = 1 then b else 1) * pm m f (b * b % m) (e / 2) % m

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → (pm m f b e : ZMod m) = (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, ZMod.natCast_mod]
  | succ f ih =>
    intro b e he
    have hlt : e / 2 < 2 ^ f := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
    have hsplit : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h1,
        pow_one]
    · have h2 : e % 2 = 0 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h2,
        pow_zero, Nat.cast_one]

/-- Lucas's criterion with the factorization of `p - 1` given as a list of primes. -/
theorem cert (p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p - 1 ∧ p < 2 ^ 128)
    (hfs : ∀ q ∈ fs, q.Prime)
    (hc : pm p 128 a (p - 1) = 1 % p ∧
      fs.all (fun q => pm p 128 a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  have hpow : ∀ e, e < 2 ^ 128 → (pm p 128 a e : ZMod p) = (a : ZMod p) ^ e :=
    fun e he => pm_eq p 128 a e he
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow _ (by omega), hc.1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hfs b hb)) (hprod.1 ▸ hd)
    have hv := List.all_eq_true.mp hc.2 q hmem
    rw [bne_iff_ne] at hv
    rw [← hpow _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro h1
    apply hv
    have h1' : ((pm p 128 a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [h1, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'

private theorem P100769 : Nat.Prime 100769 := by
  refine cert 100769 3 [2, 2, 2, 2, 2, 47, 67] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P102013 : Nat.Prime 102013 := by
  refine cert 102013 5 [2, 2, 3, 8501] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P103681 : Nat.Prime 103681 := by
  refine cert 103681 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P110557 : Nat.Prime 110557 := by
  refine cert 110557 2 [2, 2, 3, 3, 37, 83] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P112951 : Nat.Prime 112951 := by
  refine cert 112951 3 [2, 3, 3, 5, 5, 251] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P116849 : Nat.Prime 116849 := by
  refine cert 116849 3 [2, 2, 2, 2, 67, 109] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P119069 : Nat.Prime 119069 := by
  refine cert 119069 3 [2, 2, 17, 17, 103] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P135281 : Nat.Prime 135281 := by
  refine cert 135281 6 [2, 2, 2, 2, 5, 19, 89] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P139801 : Nat.Prime 139801 := by
  refine cert 139801 19 [2, 2, 2, 3, 5, 5, 233] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P141961 : Nat.Prime 141961 := by
  refine cert 141961 31 [2, 2, 2, 3, 5, 7, 13, 13] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P144481 : Nat.Prime 144481 := by
  refine cert 144481 11 [2, 2, 2, 2, 2, 3, 5, 7, 43] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P152519 : Nat.Prime 152519 := by
  refine cert 152519 11 [2, 76259] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem P162709 : Nat.Prime 162709 := by
  refine cert 162709 2 [2, 2, 3, 7, 13, 149] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P179407 : Nat.Prime 179407 := by
  refine cert 179407 3 [2, 3, 3, 9967] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P188707 : Nat.Prime 188707 := by
  refine cert 188707 3 [2, 3, 7, 4493] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P196499 : Nat.Prime 196499 := by
  refine cert 196499 2 [2, 19, 5171] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P200033 : Nat.Prime 200033 := by
  refine cert 200033 3 [2, 2, 2, 2, 2, 7, 19, 47] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P244243 : Nat.Prime 244243 := by
  refine cert 244243 2 [2, 3, 3, 3, 4523] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P296831 : Nat.Prime 296831 := by
  refine cert 296831 13 [2, 5, 29683] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P327401 : Nat.Prime 327401 := by
  refine cert 327401 3 [2, 2, 2, 5, 5, 1637] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P336419 : Nat.Prime 336419 := by
  refine cert 336419 2 [2, 59, 2851] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P339257 : Nat.Prime 339257 := by
  refine cert 339257 3 [2, 2, 2, 42407] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P413951 : Nat.Prime 413951 := by
  refine cert 413951 13 [2, 5, 5, 17, 487] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P474541 : Nat.Prime 474541 := by
  refine cert 474541 13 [2, 2, 3, 5, 11, 719] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P493147 : Nat.Prime 493147 := by
  refine cert 493147 3 [2, 3, 3, 27397] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P514229 : Nat.Prime 514229 := by
  refine cert 514229 2 [2, 2, 11, 13, 29, 31] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P677231 : Nat.Prime 677231 := by
  refine cert 677231 7 [2, 5, 67723] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P717317 : Nat.Prime 717317 := by
  refine cert 717317 2 [2, 2, 389, 461] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P754829 : Nat.Prime 754829 := by
  refine cert 754829 2 [2, 2, 188707] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P188707

private theorem P776563 : Nat.Prime 776563 := by
  refine cert 776563 3 [2, 3, 29, 4463] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P800483 : Nat.Prime 800483 := by
  refine cert 800483 2 [2, 31, 12911] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P826883 : Nat.Prime 826883 := by
  refine cert 826883 2 [2, 7, 59063] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P959873 : Nat.Prime 959873 := by
  refine cert 959873 3 [2, 2, 2, 2, 2, 2, 2, 7499] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P993589 : Nat.Prime 993589 := by
  refine cert 993589 6 [2, 2, 3, 82799] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1101091 : Nat.Prime 1101091 := by
  refine cert 1101091 2 [2, 3, 5, 17, 17, 127] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1184081 : Nat.Prime 1184081 := by
  refine cert 1184081 3 [2, 2, 2, 2, 5, 19, 19, 41] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1328539 : Nat.Prime 1328539 := by
  refine cert 1328539 2 [2, 3, 179, 1237] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1429913 : Nat.Prime 1429913 := by
  refine cert 1429913 3 [2, 2, 2, 11, 16249] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1485571 : Nat.Prime 1485571 := by
  refine cert 1485571 3 [2, 3, 5, 23, 2153] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1536349 : Nat.Prime 1536349 := by
  refine cert 1536349 2 [2, 2, 3, 11, 103, 113] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1653767 : Nat.Prime 1653767 := by
  refine cert 1653767 5 [2, 826883] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact P826883

private theorem P2297741 : Nat.Prime 2297741 := by
  refine cert 2297741 3 [2, 2, 5, 131, 877] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3761963 : Nat.Prime 3761963 := by
  refine cert 3761963 2 [2, 19, 98999] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P4000949 : Nat.Prime 4000949 := by
  refine cert 4000949 2 [2, 2, 7, 7, 137, 149] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P5449861 : Nat.Prime 5449861 := by
  refine cert 5449861 2 [2, 2, 3, 3, 5, 13, 17, 137] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P6168709 : Nat.Prime 6168709 := by
  refine cert 6168709 6 [2, 2, 3, 3, 7, 7, 13, 269] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P6376021 : Nat.Prime 6376021 := by
  refine cert 6376021 2 [2, 2, 3, 5, 7, 17, 19, 47] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P7636481 : Nat.Prime 7636481 := by
  refine cert 7636481 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 157] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P7743217 : Nat.Prime 7743217 := by
  refine cert 7743217 5 [2, 2, 2, 2, 3, 13, 12409] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P9375829 : Nat.Prime 9375829 := by
  refine cert 9375829 2 [2, 2, 3, 7, 11, 73, 139] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P13051873 : Nat.Prime 13051873 := by
  refine cert 13051873 5 [2, 2, 2, 2, 2, 3, 3, 45319] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P17032201 : Nat.Prime 17032201 := by
  refine cert 17032201 17 [2, 2, 2, 3, 5, 5, 28387] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P19084321 : Nat.Prime 19084321 := by
  refine cert 19084321 37 [2, 2, 2, 2, 2, 3, 3, 5, 29, 457] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P24003961 : Nat.Prime 24003961 := by
  refine cert 24003961 13 [2, 2, 2, 3, 5, 200033] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P200033

private theorem P38144203 : Nat.Prime 38144203 := by
  refine cert 38144203 2 [2, 3, 79, 80473] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P56470541 : Nat.Prime 56470541 := by
  refine cert 56470541 11 [2, 2, 5, 7, 7, 29, 1987] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P69375437 : Nat.Prime 69375437 := by
  refine cert 69375437 2 [2, 2, 13, 17, 78479] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P75309701 : Nat.Prime 75309701 := by
  refine cert 75309701 2 [2, 2, 5, 5, 71, 10607] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P86020717 : Nat.Prime 86020717 := by
  refine cert 86020717 6 [2, 2, 3, 47, 152519] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P152519

private theorem P102193207 : Nat.Prime 102193207 := by
  refine cert 102193207 3 [2, 3, 17032201] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P17032201

private theorem P103854299 : Nat.Prime 103854299 := by
  refine cert 103854299 2 [2, 1583, 32803] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P110991193 : Nat.Prime 110991193 := by
  refine cert 110991193 5 [2, 2, 2, 3, 13, 23, 15467] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P125598581 : Nat.Prime 125598581 := by
  refine cert 125598581 2 [2, 2, 5, 41, 89, 1721] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P253279129 : Nat.Prime 253279129 := by
  refine cert 253279129 17 [2, 2, 2, 3, 23, 139, 3301] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P309273161 : Nat.Prime 309273161 := by
  refine cert 309273161 6 [2, 2, 2, 5, 7, 47, 71, 331] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P350207569 : Nat.Prime 350207569 := by
  refine cert 350207569 7 [2, 2, 2, 2, 3, 3, 23, 41, 2579] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P370248451 : Nat.Prime 370248451 := by
  refine cert 370248451 3 [2, 3, 5, 5, 11, 13, 41, 421] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P433494437 : Nat.Prime 433494437 := by
  refine cert 433494437 2 [2, 2, 29, 89, 199, 211] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P469064767 : Nat.Prime 469064767 := by
  refine cert 469064767 5 [2, 3, 71, 1101091] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P1101091

private theorem P475542271 : Nat.Prime 475542271 := by
  refine cert 475542271 3 [2, 3, 3, 5, 7, 754829] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P754829

private theorem P511052323 : Nat.Prime 511052323 := by
  refine cert 511052323 2 [2, 3, 11, 7743217] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P7743217

private theorem P555003497 : Nat.Prime 555003497 := by
  refine cert 555003497 3 [2, 2, 2, 69375437] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P69375437

private theorem P890370683 : Nat.Prime 890370683 := by
  refine cert 890370683 2 [2, 17, 601, 43573] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1699794067 : Nat.Prime 1699794067 := by
  refine cert 1699794067 2 [2, 3, 2969, 95419] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P2114537501 : Nat.Prime 2114537501 := by
  refine cert 2114537501 2 [2, 2, 5, 5, 5, 5, 5, 139, 1217] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P2710260697 : Nat.Prime 2710260697 := by
  refine cert 2710260697 5 [2, 2, 2, 3, 11, 13, 181, 4363] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P2971215073 : Nat.Prime 2971215073 := by
  refine cert 2971215073 5 [2, 2, 2, 2, 2, 3, 3, 7, 23, 139, 461] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3821263937 : Nat.Prime 3821263937 := by
  refine cert 3821263937 3 [2, 2, 2, 2, 2, 2, 7, 47, 347, 523] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P4129219151 : Nat.Prime 4129219151 := by
  refine cert 4129219151 7 [2, 5, 5, 7, 1601, 7369] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P4636701283 : Nat.Prime 4636701283 := by
  refine cert 4636701283 2 [2, 3, 503, 1536349] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P1536349

private theorem P6643838879 : Nat.Prime 6643838879 := by
  refine cert 6643838879 13 [2, 47, 139, 461, 1103] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P6674542219 : Nat.Prime 6674542219 := by
  refine cert 6674542219 2 [2, 3, 3, 1093, 339257] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P339257

private theorem P9465278929 : Nat.Prime 9465278929 := by
  refine cert 9465278929 11 [2, 2, 2, 2, 3, 7, 193, 227, 643] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P10059602591 : Nat.Prime 10059602591 := by
  refine cert 10059602591 11 [2, 5, 3389, 296831] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P296831

private theorem P14736206161 : Nat.Prime 14736206161 := by
  refine cert 14736206161 7 [2, 2, 2, 2, 3, 3, 5, 13, 29, 233, 233] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P15814123103 : Nat.Prime 15814123103 := by
  refine cert 15814123103 5 [2, 24151, 327401] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P327401

private theorem P18546805133 : Nat.Prime 18546805133 := by
  refine cert 18546805133 2 [2, 2, 4636701283] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P4636701283

private theorem P24994118449 : Nat.Prime 24994118449 := by
  refine cert 24994118449 7 [2, 2, 2, 2, 3, 3, 13, 13, 67, 15329] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P42631034737 : Nat.Prime 42631034737 := by
  refine cert 42631034737 10 [2, 2, 2, 2, 3, 37, 24003961] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P24003961

private theorem P46165371073 : Nat.Prime 46165371073 := by
  refine cert 46165371073 7 [2, 2, 2, 2, 2, 2, 3, 2357, 102013] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P102013

private theorem P153646615783 : Nat.Prime 153646615783 := by
  refine cert 153646615783 3 [2, 3, 3, 11, 11, 71, 993589] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P993589

private theorem P186812208641 : Nat.Prime 186812208641 := by
  refine cert 186812208641 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 67, 773, 1409] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P201912469249 : Nat.Prime 201912469249 := by
  refine cert 201912469249 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 47, 67, 11927] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P255803965237 : Nat.Prime 255803965237 := by
  refine cert 255803965237 2 [2, 2, 3, 3, 23, 137, 1237, 1823] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P371152295141 : Nat.Prime 371152295141 := by
  refine cert 371152295141 2 [2, 2, 5, 11, 11, 311, 493147] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P493147

private theorem P435949040143 : Nat.Prime 435949040143 := by
  refine cert 435949040143 3 [2, 3, 3, 3, 7, 11, 83, 179, 7057] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P548589927547 : Nat.Prime 548589927547 := by
  refine cert 548589927547 2 [2, 3, 3, 17, 47, 38144203] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P38144203

private theorem P972663078773 : Nat.Prime 972663078773 := by
  refine cert 972663078773 2 [2, 2, 7, 11, 73, 383, 112951] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P112951

private theorem P1030066228333 : Nat.Prime 1030066228333 := by
  refine cert 1030066228333 2 [2, 2, 3, 3, 61, 469064767] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P469064767

private theorem P1743796160573 : Nat.Prime 1743796160573 := by
  refine cert 1743796160573 2 [2, 2, 435949040143] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P435949040143

private theorem P2046289667377 : Nat.Prime 2046289667377 := by
  refine cert 2046289667377 5 [2, 2, 2, 2, 3, 42631034737] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P42631034737

private theorem P2170732312961 : Nat.Prime 2170732312961 := by
  refine cert 2170732312961 3 [2, 2, 2, 2, 2, 2, 2, 5, 41, 421, 196499] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P196499

private theorem P2705622682163 : Nat.Prime 2705622682163 := by
  refine cert 2705622682163 2 [2, 19, 47, 32713, 46309] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3150598126769 : Nat.Prime 3150598126769 := by
  refine cert 3150598126769 3 [2, 2, 2, 2, 119069, 1653767] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P119069
  · exact P1653767

private theorem P4632894751907 : Nat.Prime 4632894751907 := by
  refine cert 4632894751907 2 [2, 3449, 12163, 55219] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P25047390419633 : Nat.Prime 25047390419633 := by
  refine cert 25047390419633 3 [2, 2, 2, 2, 7, 59447, 3761963] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3761963

private theorem P85607646594577 : Nat.Prime 85607646594577 := by
  refine cert 85607646594577 5 [2, 2, 2, 2, 3, 17, 53, 2549, 776563] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P776563

private theorem P92180471494753 : Nat.Prime 92180471494753 := by
  refine cert 92180471494753 5 [2, 2, 2, 2, 2, 3, 3, 137, 179, 13051873] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P13051873

private theorem P111359800682371 : Nat.Prime 111359800682371 := by
  refine cert 111359800682371 3 [2, 3, 3, 3, 5, 41, 10059602591] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P10059602591

private theorem P688846502588399 : Nat.Prime 688846502588399 := by
  refine cert 688846502588399 7 [2, 7, 11, 23, 29, 71, 911, 103681] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P103681

private theorem P1665088321800481 : Nat.Prime 1665088321800481 := by
  refine cert 1665088321800481 11 [2, 2, 2, 2, 2, 3, 5, 59, 73, 89, 157, 57641] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P2517975182669813 : Nat.Prime 2517975182669813 := by
  refine cert 2517975182669813 2 [2, 2, 4409, 62137, 2297741] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P2297741

private theorem P9207609261398081 : Nat.Prime 9207609261398081 := by
  refine cert 9207609261398081 3 [2, 2, 2, 2, 2, 2, 5, 13, 61, 71, 511052323] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P511052323

private theorem P14331800109223159 : Nat.Prime 14331800109223159 := by
  refine cert 14331800109223159 3 [2, 3, 19, 47, 139, 139, 193, 717317] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P717317

private theorem P32170944747810641 : Nat.Prime 32170944747810641 := by
  refine cert 32170944747810641 6 [2, 2, 2, 2, 5, 23, 73, 269, 890370683] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P890370683

private theorem P35591028899284759 : Nat.Prime 35591028899284759 := by
  refine cert 35591028899284759 3 [2, 3, 23189, 255803965237] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P255803965237

private theorem P85526722937689093 : Nat.Prime 85526722937689093 := by
  refine cert 85526722937689093 5 [2, 2, 3, 3, 3, 3, 3, 43, 2046289667377] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P2046289667377

private theorem P217170923051903057 : Nat.Prime 217170923051903057 := by
  refine cert 217170923051903057 3 [2, 2, 2, 2, 13177, 1030066228333] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1030066228333

private theorem P313195711516578281 : Nat.Prime 313195711516578281 := by
  refine cert 313195711516578281 3 [2, 2, 2, 5, 13, 29, 43, 89, 199, 211, 307, 421] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P361881281687283739 : Nat.Prime 361881281687283739 := by
  refine cert 361881281687283739 3 [2, 3, 3, 59, 71, 127, 131, 3049, 94613] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P5687182485808243129 : Nat.Prime 5687182485808243129 := by
  refine cert 5687182485808243129 11 [2, 2, 2, 3, 3, 3, 61, 137, 3150598126769] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3150598126769

private theorem P7590640463995508833 : Nat.Prime 7590640463995508833 := by
  refine cert 7590640463995508833 15 [2, 2, 2, 2, 2, 3, 11, 107, 181, 371152295141] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P371152295141

private theorem P10424204306491346737 : Nat.Prime 10424204306491346737 := by
  refine cert 10424204306491346737 5 [2, 2, 2, 2, 3, 217170923051903057] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P217170923051903057

private theorem P20415253966247698801 : Nat.Prime 20415253966247698801 := by
  refine cert 20415253966247698801 14 [2, 2, 2, 2, 3, 5, 5, 11, 61, 1328539, 19084321] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1328539
  · exact P19084321

private theorem P30362561855982035333 : Nat.Prime 30362561855982035333 := by
  refine cert 30362561855982035333 2 [2, 2, 7590640463995508833] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P7590640463995508833

private theorem P169360439829648789853 : Nat.Prime 169360439829648789853 := by
  refine cert 169360439829648789853 2 [2, 2, 3, 3, 13, 361881281687283739] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P361881281687283739

private theorem P272602401466814027129 : Nat.Prime 272602401466814027129 := by
  refine cert 272602401466814027129 3 [2, 2, 2, 13, 23, 113, 244243, 4129219151] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P244243
  · exact P4129219151

private theorem P564630824693974311797 : Nat.Prime 564630824693974311797 := by
  refine cert 564630824693974311797 2 [2, 2, 271, 281, 1063, 1743796160573] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1743796160573

private theorem P14297347971975757800833 : Nat.Prime 14297347971975757800833 := by
  refine cert 14297347971975757800833 3 [2, 2, 2, 2, 2, 2, 2, 7, 103854299, 153646615783] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P103854299
  · exact P153646615783

private theorem P36448117857891321536401 : Nat.Prime 36448117857891321536401 := by
  refine cert 36448117857891321536401 13 [2, 2, 2, 2, 3, 5, 5, 41, 110991193, 6674542219] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P110991193
  · exact P6674542219

private theorem P49279722643391864192801 : Nat.Prime 49279722643391864192801 := by
  refine cert 49279722643391864192801 13 [2, 2, 2, 2, 2, 5, 5, 7, 7, 7, 11, 71, 135281, 1699794067] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P135281
  · exact P1699794067

private theorem P647277670717998240943861 : Nat.Prime 647277670717998240943861 := by
  refine cert 647277670717998240943861 2 [2, 2, 3, 5, 61, 4969, 35591028899284759] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P35591028899284759

private theorem P2586982700656733994659533 : Nat.Prime 2586982700656733994659533 := by
  refine cert 2586982700656733994659533 2 [2, 2, 3, 17, 677231, 1184081, 15814123103] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P677231
  · exact P1184081
  · exact P15814123103

private theorem P19134702400093278081449423917 : Nat.Prime 19134702400093278081449423917 := by
  refine cert 19134702400093278081449423917 2 [2, 2, 3, 67, 139, 461, 691, 1597, 3571, 63443, 1485571] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1485571

private theorem P43137227648024611864946839441 : Nat.Prime 43137227648024611864946839441 := by
  refine cert 43137227648024611864946839441 13 [2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 19, 29, 67, 71, 73, 107, 149, 911, 2221, 63443] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P153037630649666194962091443041 : Nat.Prime 153037630649666194962091443041 := by
  refine cert 153037630649666194962091443041 3 [2, 2, 2, 2, 2, 5, 47, 3067, 12601, 959873, 548589927547] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P959873
  · exact P548589927547

private theorem P474509504128267649899203532561 : Nat.Prime 474509504128267649899203532561 := by
  refine cert 474509504128267649899203532561 13 [2, 2, 2, 2, 3, 3, 3, 5, 11, 17, 19, 29, 71, 107, 911, 6673, 46165371073] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P46165371073

private theorem P631484089583693149557829547141 : Nat.Prime 631484089583693149557829547141 := by
  refine cert 631484089583693149557829547141 2 [2, 2, 5, 23, 233, 727, 3041, 31237, 179407, 475542271] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P179407
  · exact P475542271

private theorem P1020930432032326933976826008497 : Nat.Prime 1020930432032326933976826008497 := by
  refine cert 1020930432032326933976826008497 15 [2, 2, 2, 2, 3, 7, 13, 413951, 564630824693974311797] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P413951
  · exact P564630824693974311797

private theorem P147083 : Nat.Prime 147083 := by
  refine cert 147083 2 [2, 13, 5657] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P294167 : Nat.Prime 294167 := by
  refine cert 294167 5 [2, 147083] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact P147083

private theorem P308951 : Nat.Prime 308951 := by
  refine cert 308951 11 [2, 5, 5, 37, 167] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P362213 : Nat.Prime 362213 := by
  refine cert 362213 2 [2, 2, 83, 1091] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P519121 : Nat.Prime 519121 := by
  refine cert 519121 23 [2, 2, 2, 2, 3, 3, 5, 7, 103] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P792991 : Nat.Prime 792991 := by
  refine cert 792991 6 [2, 3, 3, 3, 3, 5, 11, 89] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3138361 : Nat.Prime 3138361 := by
  refine cert 3138361 11 [2, 2, 2, 3, 5, 26153] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3483913 : Nat.Prime 3483913 := by
  refine cert 3483913 7 [2, 2, 2, 3, 17, 8539] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P4503769 : Nat.Prime 4503769 := by
  refine cert 4503769 22 [2, 2, 2, 3, 23, 41, 199] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P5561119 : Nat.Prime 5561119 := by
  refine cert 5561119 3 [2, 3, 3, 308951] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P308951

private theorem P5644193 : Nat.Prime 5644193 := by
  refine cert 5644193 3 [2, 2, 2, 2, 2, 233, 757] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P181265639 : Nat.Prime 181265639 := by
  refine cert 181265639 7 [2, 2729, 33211] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem P363052549 : Nat.Prime 363052549 := by
  refine cert 363052549 2 [2, 2, 3, 3, 367, 27479] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P405974593 : Nat.Prime 405974593 := by
  refine cert 405974593 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 71, 1103] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P512119709 : Nat.Prime 512119709 := by
  refine cert 512119709 2 [2, 2, 47, 53, 103, 499] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1174427453 : Nat.Prime 1174427453 := by
  refine cert 1174427453 2 [2, 2, 11, 11, 41, 59183] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P1452210197 : Nat.Prime 1452210197 := by
  refine cert 1452210197 2 [2, 2, 363052549] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P363052549

private theorem P3174346729 : Nat.Prime 3174346729 := by
  refine cert 3174346729 13 [2, 2, 2, 3, 3, 7, 29, 97, 2239] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3623578853 : Nat.Prime 3623578853 := by
  refine cert 3623578853 2 [2, 2, 41, 61, 362213] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P362213

private theorem P3626818771 : Nat.Prime 3626818771 := by
  refine cert 3626818771 2 [2, 3, 5, 1453, 83203] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P511319975359 : Nat.Prime 511319975359 := by
  refine cert 511319975359 3 [2, 3, 61, 401, 3483913] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3483913

private theorem P1003569193897 : Nat.Prime 1003569193897 := by
  refine cert 1003569193897 5 [2, 2, 2, 3, 103, 405974593] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P405974593

private theorem P1639343785721 : Nat.Prime 1639343785721 := by
  refine cert 1639343785721 3 [2, 2, 2, 5, 19, 19, 107, 173, 6133] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem P3231124141939501 : Nat.Prime 3231124141939501 := by
  refine cert 3231124141939501 13 [2, 2, 3, 5, 5, 5, 173, 2239, 5561119] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P5561119

private theorem P5257480026438961 : Nat.Prime 5257480026438961 := by
  refine cert 5257480026438961 7 [2, 2, 2, 2, 3, 5, 67, 103, 3174346729] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3174346729

private theorem P26290687186522019075333 : Nat.Prime 26290687186522019075333 := by
  refine cert 26290687186522019075333 2 [2, 2, 7, 41, 2309, 9883, 1003569193897] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1003569193897

private theorem P389678749007629271532733 : Nat.Prime 389678749007629271532733 := by
  refine cert 389678749007629271532733 6 [2, 2, 3, 3, 13, 41, 65147, 86029, 3623578853] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3623578853

private theorem P132235548797376723691625657 : Nat.Prime 132235548797376723691625657 := by
  refine cert 132235548797376723691625657 3 [2, 2, 2, 3138361, 1452210197, 3626818771] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P3138361
  · exact P1452210197
  · exact P3626818771

private theorem P1616877261971104173132979501 : Nat.Prime 1616877261971104173132979501 := by
  refine cert 1616877261971104173132979501 2 [2, 2, 3, 5, 5, 5, 41, 26290687186522019075333] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P26290687186522019075333

private theorem P1090414335383168463561145167623 : Nat.Prime 1090414335383168463561145167623 := by
  refine cert 1090414335383168463561145167623 5 [2, 7, 19, 31, 132235548797376723691625657] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P132235548797376723691625657

private theorem P36036960414811969810787847118289 : Nat.Prime 36036960414811969810787847118289 := by
  refine cert 36036960414811969810787847118289 3 [2, 2, 2, 2, 7, 199, 1616877261971104173132979501] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1616877261971104173132979501

private theorem P13867844074560954519253581501701479 : Nat.Prime 13867844074560954519253581501701479 := by
  refine cert 13867844074560954519253581501701479 3 [2, 3, 3, 3, 3, 7, 13, 12799, 792991, 181265639, 511319975359] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P792991
  · exact P181265639
  · exact P511319975359

private theorem P46235392144586222367191440726672730987 : Nat.Prime 46235392144586222367191440726672730987 := by
  refine cert 46235392144586222367191440726672730987 2 [2, 1667, 13867844074560954519253581501701479] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P13867844074560954519253581501701479

private theorem from_factors {n : ℕ} (ps : List ℕ) (hn : 0 < n)
    (product : ps.prod = Nat.fib n) (distinct : ps.Nodup) (prime : ∀ q ∈ ps, Nat.Prime q) :
    Squarefree (Nat.fib n) := (Nat.squarefree_iff_nodup_primeFactorsList (Nat.fib_pos.mpr hn).ne').2
      ((Nat.primeFactorsList_unique product prime).nodup_iff.mp distinct)

private theorem fib15 : Squarefree (Nat.fib 15) := by
  refine from_factors [2, 5, 61] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem fib19 : Squarefree (Nat.fib 19) := by
  refine from_factors [37, 113] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem fib20 : Squarefree (Nat.fib 20) := by
  refine from_factors [3, 5, 11, 41] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib21 : Squarefree (Nat.fib 21) := by
  refine from_factors [2, 13, 421] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem fib27 : Squarefree (Nat.fib 27) := by
  refine from_factors [2, 17, 53, 109] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib28 : Squarefree (Nat.fib 28) := by
  refine from_factors [3, 13, 29, 281] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib31 : Squarefree (Nat.fib 31) := by
  refine from_factors [557, 2417] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem fib37 : Squarefree (Nat.fib 37) := by
  refine from_factors [73, 149, 2221] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem fib44 : Squarefree (Nat.fib 44) := by
  refine from_factors [3, 43, 89, 199, 307] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib46 : Squarefree (Nat.fib 46) := by
  refine from_factors [139, 461, 28657] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem fib49 : Squarefree (Nat.fib 49) := by
  refine from_factors [13, 97, 6168709] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P6168709

private theorem fib51 : Squarefree (Nat.fib 51) := by
  refine from_factors [2, 1597, 6376021] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P6376021

private theorem fib55 : Squarefree (Nat.fib 55) := by
  refine from_factors [5, 89, 661, 474541] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P474541

private theorem fib58 : Squarefree (Nat.fib 58) := by
  refine from_factors [59, 19489, 514229] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P514229

private theorem fib68 : Squarefree (Nat.fib 68) := by
  refine from_factors [3, 67, 1597, 3571, 63443] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib69 : Squarefree (Nat.fib 69) := by
  refine from_factors [2, 137, 829, 18077, 28657] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem fib70 : Squarefree (Nat.fib 70) := by
  refine from_factors [5, 11, 13, 29, 71, 911, 141961] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P141961

private theorem fib73 : Squarefree (Nat.fib 73) := by
  refine from_factors [9375829, 86020717] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P9375829
  · exact P86020717

private theorem fib79 : Squarefree (Nat.fib 79) := by
  refine from_factors [157, 92180471494753] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact P92180471494753

private theorem fib87 : Squarefree (Nat.fib 87) := by
  refine from_factors [2, 173, 514229, 3821263937] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P514229
  · exact P3821263937

private theorem fib89 : Squarefree (Nat.fib 89) := by
  refine from_factors [1069, 1665088321800481] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact P1665088321800481

private theorem fib99 : Squarefree (Nat.fib 99) := by
  refine from_factors [2, 17, 89, 197, 19801, 18546805133] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P18546805133

private theorem fib104 : Squarefree (Nat.fib 104) := by
  refine from_factors [3, 7, 103, 233, 521, 90481, 102193207] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P102193207

private theorem fib113 : Squarefree (Nat.fib 113) := by
  refine from_factors [677, 272602401466814027129] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact P272602401466814027129

private theorem fib118 : Squarefree (Nat.fib 118) := by
  refine from_factors [353, 709, 8969, 336419, 2710260697] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P336419
  · exact P2710260697

private theorem fib128 : Squarefree (Nat.fib 128) := by
  refine from_factors [3, 7, 47, 127, 1087, 2207, 4481, 186812208641] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P186812208641

private theorem fib130 : Squarefree (Nat.fib 130) := by
  refine from_factors [5, 11, 131, 233, 521, 2081, 24571, 14736206161] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P14736206161

private theorem fib149 : Squarefree (Nat.fib 149) := by
  refine from_factors [110557, 162709, 4000949, 85607646594577] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P110557
  · exact P162709
  · exact P4000949
  · exact P85607646594577

private theorem fib157 : Squarefree (Nat.fib 157) := by
  refine from_factors [313, 11617, 7636481, 10424204306491346737] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P7636481
  · exact P10424204306491346737

private theorem fib164 : Squarefree (Nat.fib 164) := by
  refine from_factors [3, 163, 2789, 59369, 800483, 350207569, 370248451] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P800483
  · exact P350207569
  · exact P370248451

private theorem fib172 : Squarefree (Nat.fib 172) := by
  refine from_factors [3, 6709, 144481, 433494437, 313195711516578281] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P144481
  · exact P433494437
  · exact P313195711516578281

private theorem fib183 : Squarefree (Nat.fib 183) := by
  refine from_factors [2, 1097, 4513, 555003497, 14297347971975757800833] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P555003497
  · exact P14297347971975757800833

private theorem fib193 : Squarefree (Nat.fib 193) := by
  refine from_factors [9465278929, 1020930432032326933976826008497] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P9465278929
  · exact P1020930432032326933976826008497

private theorem fib203 : Squarefree (Nat.fib 203) := by
  refine from_factors [13, 1217, 514229, 56470541, 2586982700656733994659533] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P514229
  · exact P56470541
  · exact P2586982700656733994659533

private theorem fib233 : Squarefree (Nat.fib 233) := by
  refine from_factors [139801, 25047390419633, 631484089583693149557829547141] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P139801
  · exact P25047390419633
  · exact P631484089583693149557829547141

private theorem fib268 : Squarefree (Nat.fib 268) := by
  refine from_factors [3, 269, 4021, 6163, 116849, 1429913, 24994118449, 201912469249, 2705622682163] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P116849
  · exact P1429913
  · exact P24994118449
  · exact P201912469249
  · exact P2705622682163

private theorem fib269 : Squarefree (Nat.fib 269) := by
  refine from_factors [5381, 2517975182669813, 32170944747810641, 169360439829648789853] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact P2517975182669813
  · exact P32170944747810641
  · exact P169360439829648789853

private theorem fib278 : Squarefree (Nat.fib 278) := by
  refine from_factors [277, 30859, 253279129, 2114537501, 14331800109223159, 85526722937689093] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P253279129
  · exact P2114537501
  · exact P14331800109223159
  · exact P85526722937689093

private theorem fib305 : Squarefree (Nat.fib 305) := by
  refine from_factors [5, 2441, 4513, 6101, 555003497, 20415253966247698801, 647277670717998240943861] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P555003497
  · exact P20415253966247698801
  · exact P647277670717998240943861

private theorem fib376 : Squarefree (Nat.fib 376) := by
  refine from_factors [3, 7, 563, 5641, 18049, 100769, 2971215073, 6643838879, 4632894751907, 153037630649666194962091443041] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P100769
  · exact P2971215073
  · exact P6643838879
  · exact P4632894751907
  · exact P153037630649666194962091443041

private theorem fib410 : Squarefree (Nat.fib 410) := by
  refine from_factors [5, 11, 821, 1231, 2789, 5741, 59369, 125598581, 370248451, 2170732312961, 111359800682371, 36448117857891321536401] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P125598581
  · exact P370248451
  · exact P2170732312961
  · exact P111359800682371
  · exact P36448117857891321536401

private theorem fib411 : Squarefree (Nat.fib 411) := by
  refine from_factors [2, 5449861, 972663078773, 5687182485808243129, 30362561855982035333, 19134702400093278081449423917] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact P5449861
  · exact P972663078773
  · exact P5687182485808243129
  · exact P30362561855982035333
  · exact P19134702400093278081449423917

private theorem fib710 : Squarefree (Nat.fib 710) := by
  refine from_factors [5, 11, 4261, 6673, 75309701, 309273161, 46165371073, 688846502588399, 9207609261398081, 49279722643391864192801, 43137227648024611864946839441, 474509504128267649899203532561] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P75309701
  · exact P309273161
  · exact P46165371073
  · exact P688846502588399
  · exact P9207609261398081
  · exact P49279722643391864192801
  · exact P43137227648024611864946839441
  · exact P474509504128267649899203532561

private def certified : List ℕ := [15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51, 55, 58, 68, 69, 70, 73, 79, 87, 89, 99, 104, 113, 118, 128, 130, 149, 157, 164, 172, 183, 193, 203, 233, 268, 269, 278, 305, 376, 410, 411, 710]

theorem certified_squarefree : ∀ n ∈ certified, Squarefree (Nat.fib n) := by
  intro n hn
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fib15
  · exact fib19
  · exact fib20
  · exact fib21
  · exact fib27
  · exact fib28
  · exact fib31
  · exact fib37
  · exact fib44
  · exact fib46
  · exact fib49
  · exact fib51
  · exact fib55
  · exact fib58
  · exact fib68
  · exact fib69
  · exact fib70
  · exact fib73
  · exact fib79
  · exact fib87
  · exact fib89
  · exact fib99
  · exact fib104
  · exact fib113
  · exact fib118
  · exact fib128
  · exact fib130
  · exact fib149
  · exact fib157
  · exact fib164
  · exact fib172
  · exact fib183
  · exact fib193
  · exact fib203
  · exact fib233
  · exact fib268
  · exact fib269
  · exact fib278
  · exact fib305
  · exact fib376
  · exact fib410
  · exact fib411
  · exact fib710

end SquarefreeFibonacci.Certificates


namespace SquarefreeFibonacci.Certificates


/-- Lucas's criterion with the factorization of `p - 1` given as a list of primes. -/
theorem certWide (fuel p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p - 1 ∧ p < 2 ^ fuel)
    (hfs : ∀ q ∈ fs, q.Prime)
    (hc : pm p fuel a (p - 1) = 1 % p ∧
      fs.all (fun q => pm p fuel a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  have hpow : ∀ e, e < 2 ^ fuel → (pm p fuel a e : ZMod p) = (a : ZMod p) ^ e :=
    fun e he => pm_eq p fuel a e he
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow _ (by omega), hc.1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hfs b hb)) (hprod.1 ▸ hd)
    have hv := List.all_eq_true.mp hc.2 q hmem
    rw [bne_iff_ne] at hv
    rw [← hpow _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro h1
    apply hv
    have h1' : ((pm p fuel a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [h1, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'

private theorem ExtraP186247 : Nat.Prime 186247 := by
  refine certWide 18 186247 5 [2, 3, 3, 3, 3449] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP192193 : Nat.Prime 192193 := by
  refine certWide 18 192193 5 [2, 2, 2, 2, 2, 2, 3, 7, 11, 13] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP318743 : Nat.Prime 318743 := by
  refine certWide 19 318743 5 [2, 31, 53, 97] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP959471 : Nat.Prime 959471 := by
  refine certWide 20 959471 7 [2, 5, 95947] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP1778159 : Nat.Prime 1778159 := by
  refine certWide 21 1778159 11 [2, 631, 1409] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP2475371 : Nat.Prime 2475371 := by
  refine certWide 22 2475371 2 [2, 5, 17, 14561] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP14567627 : Nat.Prime 14567627 := by
  refine certWide 24 14567627 2 [2, 43, 233, 727] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP143405909 : Nat.Prime 143405909 := by
  refine certWide 28 143405909 2 [2, 2, 151, 233, 1019] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem ExtraP763240207 : Nat.Prime 763240207 := by
  refine certWide 30 763240207 6 [2, 3, 683, 186247] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP186247

private theorem ExtraP12211843313 : Nat.Prime 12211843313 := by
  refine certWide 34 12211843313 3 [2, 2, 2, 2, 763240207] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP763240207

private theorem ExtraP220417353889 : Nat.Prime 220417353889 := by
  refine certWide 38 220417353889 7 [2, 2, 2, 2, 2, 3, 2393, 959471] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP959471

private theorem ExtraP225720900767 : Nat.Prime 225720900767 := by
  refine certWide 38 225720900767 5 [2, 787, 143405909] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact ExtraP143405909

private theorem ExtraP28575713352421 : Nat.Prime 28575713352421 := by
  refine certWide 45 28575713352421 6 [2, 2, 3, 3, 5, 13, 12211843313] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP12211843313

private theorem ExtraP56328648196423397 : Nat.Prime 56328648196423397 := by
  refine certWide 56 56328648196423397 2 [2, 2, 139, 2381, 23929, 1778159] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP1778159

private theorem ExtraP194860402540278229 : Nat.Prime 194860402540278229 := by
  refine certWide 58 194860402540278229 2 [2, 2, 3, 3, 13, 1889, 220417353889] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP220417353889

private theorem ExtraP77106530115646318867 : Nat.Prime 77106530115646318867 := by
  refine certWide 67 77106530115646318867 2 [2, 3, 23, 2475371, 225720900767] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP2475371
  · exact ExtraP225720900767

private theorem ExtraP2498942038239987715829 : Nat.Prime 2498942038239987715829 := by
  refine certWide 72 2498942038239987715829 2 [2, 2, 23, 211, 45979, 192193, 14567627] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP192193
  · exact ExtraP14567627

private theorem ExtraP117206077173209820714050689 : Nat.Prime 117206077173209820714050689 := by
  refine certWide 87 117206077173209820714050689 11 [2, 2, 2, 2, 2, 2, 2, 3, 17, 318743, 56328648196423397] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP318743
  · exact ExtraP56328648196423397

private theorem ExtraP13998643366915095872748972246416227 : Nat.Prime 13998643366915095872748972246416227 := by
  refine certWide 114 13998643366915095872748972246416227 5 [2, 3, 419, 28575713352421, 194860402540278229] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP28575713352421
  · exact ExtraP194860402540278229

private theorem ExtraP436782169201002048261171378550055269633 : Nat.Prime 436782169201002048261171378550055269633 := by
  refine certWide 129 436782169201002048261171378550055269633 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 67, 73, 90191, 117206077173209820714050689] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP117206077173209820714050689

private theorem ExtraP43161383894452590546002225010382867863046433 : Nat.Prime 43161383894452590546002225010382867863046433 := by
  refine certWide 145 43161383894452590546002225010382867863046433 3 [2, 2, 2, 2, 2, 7, 77106530115646318867, 2498942038239987715829] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP77106530115646318867
  · exact ExtraP2498942038239987715829

private theorem ExtraP68584251594840448395744123208239882389888225047 : Nat.Prime 68584251594840448395744123208239882389888225047 := by
  refine certWide 156 68584251594840448395744123208239882389888225047 3 [2, 3, 8291, 9043, 10891, 13998643366915095872748972246416227] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ExtraP13998643366915095872748972246416227

theorem predecessor_split : 5568275006728359535699670742409 =
    (28575713352421 : ℕ) * 194860402540278229 ∧ Nat.Prime 28575713352421 ∧
    Nat.Prime 194860402540278229 :=
  ⟨by decide +kernel, ExtraP28575713352421, ExtraP194860402540278229⟩

private theorem extra_from_factors {n : ℕ} (ps : List ℕ) (hn : 0 < n)
    (product : ps.prod = Nat.fib n) (distinct : ps.Nodup) (prime : ∀ q ∈ ps, Nat.Prime q) :
    Squarefree (Nat.fib n) := (Nat.squarefree_iff_nodup_primeFactorsList (Nat.fib_pos.mpr hn).ne').2
      ((Nat.primeFactorsList_unique product prime).nodup_iff.mp distinct)

theorem additional_fib398 : Squarefree (Nat.fib 398) := by
  refine extra_from_factors [397, 2389, 4503769, 36036960414811969810787847118289, 436782169201002048261171378550055269633] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P4503769
  · exact P36036960414811969810787847118289
  · exact ExtraP436782169201002048261171378550055269633

theorem additional_fib519 : Squarefree (Nat.fib 519) := by
  refine extra_from_factors [2, 6229, 1174427453, 1639343785721, 3231124141939501, 389678749007629271532733, 43161383894452590546002225010382867863046433] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact P1174427453
  · exact P1639343785721
  · exact P3231124141939501
  · exact P389678749007629271532733
  · exact ExtraP43161383894452590546002225010382867863046433

theorem additional_fib824 : Squarefree (Nat.fib 824) := by
  refine extra_from_factors [3, 7, 619, 823, 1031, 81163, 294167, 519121, 5644193, 512119709, 5257480026438961, 1090414335383168463561145167623, 46235392144586222367191440726672730987, 68584251594840448395744123208239882389888225047] (by decide) (by norm_num [List.prod_cons]) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P294167
  · exact P519121
  · exact P5644193
  · exact P512119709
  · exact P5257480026438961
  · exact P1090414335383168463561145167623
  · exact P46235392144586222367191440726672730987
  · exact ExtraP68584251594840448395744123208239882389888225047

end SquarefreeFibonacci.Certificates


namespace OMA.R_oeis_a065069_R1_H2_R1

private theorem cases_checked : SquarefreeFibonacci.maximal.all (fun n =>
    SquarefreeFibonacci.Certificates.certified.contains n ||
    (([398, 519, 824] : List ℕ).contains n ||
    (([1711, 2189, 2947, 3151, 3197, 3406, 5017, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ).contains n || ([353, 477, 557, 679, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1773, 2278, 2485, 3934, 5356] : List ℕ).contains n))) = true := by decide +kernel

/-- The maximal indices for which the recorded Fibonacci factorization is partial. -/
def H1 : Prop := ∀ n ∈ ([1711, 2189, 2947, 3151, 3197, 3406, 5017, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ), Squarefree (Nat.fib n)

/-- The other maximal indices whose reported complete factorizations need Lean certificates. -/
def H2 : Prop := ∀ n ∈ ([353, 477, 557, 679, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1773, 2278, 2485, 3934, 5356] : List ℕ), Squarefree (Nat.fib n)

theorem main : H1 → H2 → OMA.R_oeis_a065069_R1.H2 := by
  intro first second
  apply SquarefreeFibonacci.maximal_iff.mpr
  intro n hn
  have split := List.all_eq_true.mp cases_checked n hn
  simp only [Bool.or_eq_true, List.contains_iff_mem] at split
  rcases split with h | h | h | h
  · exact SquarefreeFibonacci.Certificates.certified_squarefree n h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact SquarefreeFibonacci.Certificates.additional_fib398
    · exact SquarefreeFibonacci.Certificates.additional_fib519
    · exact SquarefreeFibonacci.Certificates.additional_fib824
  · exact first n h
  · exact second n h

end OMA.R_oeis_a065069_R1_H2_R1
