import OMAStatements.S_oeis_a113890

/-!
Kernel-verified prime witnesses for the finite portion of A113890.
Source: https://oeis.org/A113890
Credit: @kelanok. The Lucas certificate criterion and its proof follow the approach in
proofs/OeisA231577.conjecture.R1.H1.R1.H1.lean.
https://github.com/lefttosolve2/open-math-agents/blob/b94fe44301822caa455ce16d998b89b1a8beb1a6/proofs/OeisA231577.conjecture.R1.H1.R1.H1.lean
-/

namespace OMA.R_oeis_a113890_R2

/-- A Lucas certificate using the complete factorization of the candidate minus one.
Modular powers use binary squaring with one step for every bit of the modulus. -/
private theorem certifiedPrime (p a : ℕ) (L : List (ℕ × ℕ)) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) :
    let pmf := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun a e m => a ^ e % m)
      (fun _ rec a e m => if e = 0 then 1 % m else if e % 2 = 0 then
        rec (a * a % m) (e / 2) m else a * rec (a * a % m) (e / 2) m % m)
    ((L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 &&
      pmf (p.log2 + 1) a (p - 1) p == 1 &&
      L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)) = true → p.Prime := by
  intro pmf
  have pmf_eq (f b e m : ℕ) : pmf f b e m = b ^ e % m := by
    induction f generalizing b e with
    | zero => rfl
    | succ f ih =>
      change (if e = 0 then 1 % m else if e % 2 = 0 then
          pmf f (b * b % m) (e / 2) m else b * pmf f (b * b % m) (e / 2) m % m) = _
      split_ifs with h0 h2
      · subst h0
        simp
      · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
        congr 2
        omega
      · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
          ← pow_succ']
        congr 2
        omega
  intro hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq, pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rwa [Nat.mod_eq_of_lt hp] at h2

private theorem extendCount (p gap c : ℕ) (hc : Nat.count Nat.Prime p = c)
    (hgap : Nat.count (fun k => Nat.Prime (p + k)) gap = 1) :
    Nat.count Nat.Prime (p + gap) = c + 1 := by
  rw [Nat.count_add, hc, hgap]

open OMA.S_oeis_a113890

private theorem witness (n p k P : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1)
    (hk : 1 ≤ k) (heq : prefixed k p = P) (hP : P.Prime) : HasPrime n := by
  refine ⟨k, hk, ?_⟩
  simpa only [prime, ← hc, Nat.nth_count hp, heq] using! hP


private theorem cert103319 : Nat.Prime 103319 :=
  certifiedPrime 103319 13 [(2, 1), (51659, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert116959 : Nat.Prime 116959 :=
  certifiedPrime 116959 3 [(2, 1), (3, 1), (101, 1), (193, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert125429 : Nat.Prime 125429 :=
  certifiedPrime 125429 2 [(2, 2), (31357, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert140831 : Nat.Prime 140831 :=
  certifiedPrime 140831 11 [(2, 1), (5, 1), (14083, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert144299 : Nat.Prime 144299 :=
  certifiedPrime 144299 2 [(2, 1), (7, 1), (11, 1), (937, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert164191 : Nat.Prime 164191 :=
  certifiedPrime 164191 3 [(2, 1), (3, 1), (5, 1), (13, 1), (421, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert180077 : Nat.Prime 180077 :=
  certifiedPrime 180077 3 [(2, 2), (13, 1), (3463, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert208073 : Nat.Prime 208073 :=
  certifiedPrime 208073 3 [(2, 3), (31, 1), (839, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert214607 : Nat.Prime 214607 :=
  certifiedPrime 214607 5 [(2, 1), (7, 1), (15329, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert238919 : Nat.Prime 238919 :=
  certifiedPrime 238919 7 [(2, 1), (17, 1), (7027, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert244637 : Nat.Prime 244637 :=
  certifiedPrime 244637 2 [(2, 2), (7, 1), (8737, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert245261 : Nat.Prime 245261 :=
  certifiedPrime 245261 10 [(2, 2), (5, 1), (12263, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert261761 : Nat.Prime 261761 :=
  certifiedPrime 261761 3 [(2, 7), (5, 1), (409, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert374111 : Nat.Prime 374111 :=
  certifiedPrime 374111 19 [(2, 1), (5, 1), (11, 1), (19, 1), (179, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert379607 : Nat.Prime 379607 :=
  certifiedPrime 379607 5 [(2, 1), (59, 1), (3217, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert410359 : Nat.Prime 410359 :=
  certifiedPrime 410359 6 [(2, 1), (3, 1), (13, 1), (5261, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert416147 : Nat.Prime 416147 :=
  certifiedPrime 416147 2 [(2, 1), (208073, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert208073) (by decide +kernel)

private theorem cert444179 : Nat.Prime 444179 :=
  certifiedPrime 444179 2 [(2, 1), (7, 1), (31727, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert477839 : Nat.Prime 477839 :=
  certifiedPrime 477839 13 [(2, 1), (238919, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert238919) (by decide +kernel)

private theorem cert480169 : Nat.Prime 480169 :=
  certifiedPrime 480169 11 [(2, 3), (3, 5), (13, 1), (19, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert520213 : Nat.Prime 520213 :=
  certifiedPrime 520213 2 [(2, 2), (3, 1), (7, 1), (11, 1), (563, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert542603 : Nat.Prime 542603 :=
  certifiedPrime 542603 2 [(2, 1), (19, 1), (109, 1), (131, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert690323 : Nat.Prime 690323 :=
  certifiedPrime 690323 2 [(2, 1), (23, 1), (43, 1), (349, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert693257 : Nat.Prime 693257 :=
  certifiedPrime 693257 3 [(2, 3), (193, 1), (449, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert760807 : Nat.Prime 760807 :=
  certifiedPrime 760807 5 [(2, 1), (3, 3), (73, 1), (193, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888103 : Nat.Prime 888103 :=
  certifiedPrime 888103 5 [(2, 1), (3, 2), (49339, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888109 : Nat.Prime 888109 :=
  certifiedPrime 888109 2 [(2, 2), (3, 1), (13, 1), (5693, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888157 : Nat.Prime 888157 :=
  certifiedPrime 888157 5 [(2, 2), (3, 2), (24671, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888163 : Nat.Prime 888163 :=
  certifiedPrime 888163 3 [(2, 1), (3, 1), (11, 1), (13457, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888257 : Nat.Prime 888257 :=
  certifiedPrime 888257 3 [(2, 6), (13879, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888271 : Nat.Prime 888271 :=
  certifiedPrime 888271 3 [(2, 1), (3, 1), (5, 1), (29, 1), (1021, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888313 : Nat.Prime 888313 :=
  certifiedPrime 888313 7 [(2, 3), (3, 1), (37013, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888359 : Nat.Prime 888359 :=
  certifiedPrime 888359 17 [(2, 1), (444179, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert444179) (by decide +kernel)

private theorem cert888373 : Nat.Prime 888373 :=
  certifiedPrime 888373 2 [(2, 2), (3, 2), (24677, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888409 : Nat.Prime 888409 :=
  certifiedPrime 888409 13 [(2, 3), (3, 5), (457, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888457 : Nat.Prime 888457 :=
  certifiedPrime 888457 7 [(2, 3), (3, 1), (37019, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888479 : Nat.Prime 888479 :=
  certifiedPrime 888479 7 [(2, 1), (19, 1), (103, 1), (227, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888541 : Nat.Prime 888541 :=
  certifiedPrime 888541 18 [(2, 2), (3, 1), (5, 1), (59, 1), (251, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888871 : Nat.Prime 888871 :=
  certifiedPrime 888871 7 [(2, 1), (3, 1), (5, 1), (29629, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert909091 : Nat.Prime 909091 :=
  certifiedPrime 909091 7 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (37, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert949667 : Nat.Prime 949667 :=
  certifiedPrime 949667 2 [(2, 1), (337, 1), (1409, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert1126649 : Nat.Prime 1126649 :=
  certifiedPrime 1126649 3 [(2, 3), (140831, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert140831) (by decide +kernel)

private theorem cert1216021 : Nat.Prime 1216021 :=
  certifiedPrime 1216021 2 [(2, 2), (3, 1), (5, 1), (13, 1), (1559, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert1232999 : Nat.Prime 1232999 :=
  certifiedPrime 1232999 11 [(2, 1), (13, 1), (47, 1), (1009, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert1916839 : Nat.Prime 1916839 :=
  certifiedPrime 1916839 15 [(2, 1), (3, 3), (7, 1), (11, 1), (461, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert1957097 : Nat.Prime 1957097 :=
  certifiedPrime 1957097 3 [(2, 3), (244637, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert244637) (by decide +kernel)

private theorem cert2179693 : Nat.Prime 2179693 :=
  certifiedPrime 2179693 6 [(2, 2), (3, 2), (191, 1), (317, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert2244667 : Nat.Prime 2244667 :=
  certifiedPrime 2244667 2 [(2, 1), (3, 1), (374111, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert374111) (by decide +kernel)

private theorem cert2566519 : Nat.Prime 2566519 :=
  certifiedPrime 2566519 7 [(2, 1), (3, 1), (41, 1), (10433, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert3036857 : Nat.Prime 3036857 :=
  certifiedPrime 3036857 3 [(2, 3), (379607, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert379607) (by decide +kernel)

private theorem cert3329177 : Nat.Prime 3329177 :=
  certifiedPrime 3329177 3 [(2, 3), (416147, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert416147) (by decide +kernel)

private theorem cert4013729 : Nat.Prime 4013729 :=
  certifiedPrime 4013729 3 [(2, 5), (125429, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert125429) (by decide +kernel)

private theorem cert6349157 : Nat.Prime 6349157 :=
  certifiedPrime 6349157 2 [(2, 2), (11, 1), (144299, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert144299) (by decide +kernel)

private theorem cert7242793 : Nat.Prime 7242793 :=
  certifiedPrime 7242793 5 [(2, 3), (3, 1), (23, 1), (13121, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert7296127 : Nat.Prime 7296127 :=
  certifiedPrime 7296127 5 [(2, 1), (3, 1), (1216021, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert1216021) (by decide +kernel)

private theorem cert7896181 : Nat.Prime 7896181 :=
  certifiedPrime 7896181 2 [(2, 2), (3, 1), (5, 1), (101, 1), (1303, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888107 : Nat.Prime 8888107 :=
  certifiedPrime 8888107 2 [(2, 1), (3, 1), (641, 1), (2311, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888137 : Nat.Prime 8888137 :=
  certifiedPrime 8888137 5 [(2, 3), (3, 1), (199, 1), (1861, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888197 : Nat.Prime 8888197 :=
  certifiedPrime 8888197 2 [(2, 2), (3, 1), (31, 1), (23893, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888449 : Nat.Prime 8888449 :=
  certifiedPrime 8888449 7 [(2, 7), (3, 1), (79, 1), (293, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888491 : Nat.Prime 8888491 :=
  certifiedPrime 8888491 2 [(2, 1), (3, 2), (5, 1), (13, 1), (71, 1), (107, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert11444687 : Nat.Prime 11444687 :=
  certifiedPrime 11444687 7 [(2, 1), (11, 1), (520213, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert520213) (by decide +kernel)

private theorem cert12950713 : Nat.Prime 12950713 :=
  certifiedPrime 12950713 5 [(2, 3), (3, 3), (59957, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert15631331 : Nat.Prime 15631331 :=
  certifiedPrime 15631331 7 [(2, 1), (5, 1), (11, 1), (13, 1), (17, 1), (643, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert20359723 : Nat.Prime 20359723 :=
  certifiedPrime 20359723 3 [(2, 1), (3, 1), (79, 1), (42953, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert20516281 : Nat.Prime 20516281 :=
  certifiedPrime 20516281 47 [(2, 3), (3, 1), (5, 1), (17, 1), (89, 1), (113, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert24691343 : Nat.Prime 24691343 :=
  certifiedPrime 24691343 5 [(2, 1), (13, 1), (949667, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert949667) (by decide +kernel)

private theorem cert24968789 : Nat.Prime 24968789 :=
  certifiedPrime 24968789 2 [(2, 2), (13, 1), (480169, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert480169) (by decide +kernel)

private theorem cert42515999 : Nat.Prime 42515999 :=
  certifiedPrime 42515999 7 [(2, 1), (7, 1), (3036857, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert3036857) (by decide +kernel)

private theorem cert47953247 : Nat.Prime 47953247 :=
  certifiedPrime 47953247 5 [(2, 1), (11, 1), (2179693, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert2179693) (by decide +kernel)

private theorem cert51802853 : Nat.Prime 51802853 :=
  certifiedPrime 51802853 2 [(2, 2), (12950713, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (by norm_num1)
    · exact cert12950713) (by decide +kernel)

private theorem cert54417049 : Nat.Prime 54417049 :=
  certifiedPrime 54417049 13 [(2, 3), (3, 1), (7, 2), (46273, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert61929067 : Nat.Prime 61929067 :=
  certifiedPrime 61929067 7 [(2, 1), (3, 1), (293, 1), (35227, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert88888199 : Nat.Prime 88888199 :=
  certifiedPrime 88888199 7 [(2, 1), (7, 1), (6349157, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert6349157) (by decide +kernel)

private theorem cert88888841 : Nat.Prime 88888841 :=
  certifiedPrime 88888841 3 [(2, 3), (5, 1), (19, 1), (116959, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert116959) (by decide +kernel)

private theorem cert88888879 : Nat.Prime 88888879 :=
  certifiedPrime 88888879 3 [(2, 1), (3, 2), (13, 1), (19, 1), (19993, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert93787987 : Nat.Prime 93787987 :=
  certifiedPrime 93787987 3 [(2, 1), (3, 1), (15631331, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert15631331) (by decide +kernel)

private theorem cert121678093 : Nat.Prime 121678093 :=
  certifiedPrime 121678093 2 [(2, 2), (3, 3), (1126649, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert1126649) (by decide +kernel)

private theorem cert134680127 : Nat.Prime 134680127 :=
  certifiedPrime 134680127 5 [(2, 1), (7, 2), (59, 1), (23293, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert148148023 : Nat.Prime 148148023 :=
  certifiedPrime 148148023 3 [(2, 1), (3, 1), (11, 1), (2244667, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert2244667) (by decide +kernel)

private theorem cert163250447 : Nat.Prime 163250447 :=
  certifiedPrime 163250447 5 [(2, 1), (43, 1), (199, 1), (9539, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert206004367 : Nat.Prime 206004367 :=
  certifiedPrime 206004367 3 [(2, 1), (3, 2), (11444687, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert11444687) (by decide +kernel)

private theorem cert310817119 : Nat.Prime 310817119 :=
  certifiedPrime 310817119 7 [(2, 1), (3, 1), (51802853, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert51802853) (by decide +kernel)

private theorem cert516765671 : Nat.Prime 516765671 :=
  certifiedPrime 516765671 7 [(2, 1), (5, 1), (6011, 1), (8597, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888888139 : Nat.Prime 888888139 :=
  certifiedPrime 888888139 3 [(2, 1), (3, 1), (148148023, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert148148023) (by decide +kernel)

private theorem cert888888283 : Nat.Prime 888888283 :=
  certifiedPrime 888888283 3 [(2, 1), (3, 1), (17, 2), (41, 1), (12503, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888888331 : Nat.Prime 888888331 :=
  certifiedPrime 888888331 2 [(2, 1), (3, 4), (5, 1), (11, 1), (67, 1), (1489, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888888347 : Nat.Prime 888888347 :=
  certifiedPrime 888888347 2 [(2, 1), (43, 1), (47, 2), (4679, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert888888349 : Nat.Prime 888888349 :=
  certifiedPrime 888888349 10 [(2, 2), (3, 2), (24691343, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert24691343) (by decide +kernel)

private theorem cert888888509 : Nat.Prime 888888509 :=
  certifiedPrime 888888509 2 [(2, 2), (10739, 1), (20693, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert931749359 : Nat.Prime 931749359 :=
  certifiedPrime 931749359 7 [(2, 1), (59, 1), (7896181, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert7896181) (by decide +kernel)

private theorem cert1021322233 : Nat.Prime 1021322233 :=
  certifiedPrime 1021322233 5 [(2, 3), (3, 2), (7, 1), (29, 1), (69877, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert2147074609 : Nat.Prime 2147074609 :=
  certifiedPrime 2147074609 17 [(2, 4), (3, 1), (7, 1), (389, 1), (16427, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert3100594027 : Nat.Prime 3100594027 :=
  certifiedPrime 3100594027 3 [(2, 1), (3, 1), (516765671, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert516765671) (by decide +kernel)

private theorem cert4646676871 : Nat.Prime 4646676871 :=
  certifiedPrime 4646676871 7 [(2, 1), (3, 2), (5, 1), (11, 1), (139, 1), (33767, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert8888888383 : Nat.Prime 8888888383 :=
  certifiedPrime 8888888383 3 [(2, 1), (3, 1), (11, 1), (134680127, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert134680127) (by decide +kernel)

private theorem cert71982215887 : Nat.Prime 71982215887 :=
  certifiedPrime 71982215887 3 [(2, 1), (3, 1), (7, 2), (61, 1), (4013729, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert4013729) (by decide +kernel)

private theorem cert88888888433 : Nat.Prime 88888888433 :=
  certifiedPrime 88888888433 3 [(2, 4), (30851, 1), (180077, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert180077) (by decide +kernel)

private theorem cert110283981251 : Nat.Prime 110283981251 :=
  certifiedPrime 110283981251 6 [(2, 1), (5, 5), (43, 1), (410359, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert410359) (by decide +kernel)

private theorem cert195341228813 : Nat.Prime 195341228813 :=
  certifiedPrime 195341228813 2 [(2, 2), (73, 1), (349, 1), (1916839, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert1916839) (by decide +kernel)

private theorem cert374422128251 : Nat.Prime 374422128251 :=
  certifiedPrime 374422128251 2 [(2, 1), (5, 3), (73, 1), (20516281, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert20516281) (by decide +kernel)

private theorem cert454661032459 : Nat.Prime 454661032459 :=
  certifiedPrime 454661032459 2 [(2, 1), (3, 1), (31, 1), (1249, 1), (1957097, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert1957097) (by decide +kernel)

private theorem cert665741969003 : Nat.Prime 665741969003 :=
  certifiedPrime 665741969003 2 [(2, 1), (11, 1), (173, 1), (1693, 1), (103319, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert103319) (by decide +kernel)

private theorem cert888888888127 : Nat.Prime 888888888127 :=
  certifiedPrime 888888888127 7 [(2, 1), (3, 2), (23, 1), (2147074609, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert2147074609) (by decide +kernel)

private theorem cert888888888367 : Nat.Prime 888888888367 :=
  certifiedPrime 888888888367 3 [(2, 1), (3, 1), (214607, 1), (690323, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert214607
    · exact cert690323) (by decide +kernel)

private theorem cert888888888401 : Nat.Prime 888888888401 :=
  certifiedPrime 888888888401 3 [(2, 4), (5, 2), (89, 1), (24968789, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert24968789) (by decide +kernel)

private theorem cert888888888487 : Nat.Prime 888888888487 :=
  certifiedPrime 888888888487 3 [(2, 1), (3, 2), (53, 1), (931749359, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert931749359) (by decide +kernel)

private theorem cert4222348892689 : Nat.Prime 4222348892689 :=
  certifiedPrime 4222348892689 17 [(2, 4), (3, 1), (2069, 1), (42515999, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert42515999) (by decide +kernel)

private theorem cert62864005586227 : Nat.Prime 62864005586227 :=
  certifiedPrime 62864005586227 2 [(2, 1), (3, 1), (13, 1), (2593, 1), (310817119, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert310817119) (by decide +kernel)

private theorem cert88888888888193 : Nat.Prime 88888888888193 :=
  certifiedPrime 88888888888193 5 [(2, 7), (59, 1), (229, 1), (1213, 1), (42373, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)) (by decide +kernel)

private theorem cert88888888888229 : Nat.Prime 88888888888229 :=
  certifiedPrime 88888888888229 2 [(2, 2), (11, 1), (13, 1), (157, 1), (1301, 1), (760807, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert760807) (by decide +kernel)

private theorem cert88888888888307 : Nat.Prime 88888888888307 :=
  certifiedPrime 88888888888307 2 [(2, 1), (13, 1), (31, 1), (110283981251, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert110283981251) (by decide +kernel)

private theorem cert88888888888889 : Nat.Prime 88888888888889 :=
  certifiedPrime 88888888888889 3 [(2, 3), (11, 1), (239, 1), (4649, 1), (909091, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert909091) (by decide +kernel)

private theorem cert888888888888181 : Nat.Prime 888888888888181 :=
  certifiedPrime 888888888888181 2 [(2, 2), (3, 1), (5, 1), (90749, 1), (163250447, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert163250447) (by decide +kernel)

private theorem cert888888888888227 : Nat.Prime 888888888888227 :=
  certifiedPrime 888888888888227 2 [(2, 1), (7477, 1), (8147, 1), (7296127, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert7296127) (by decide +kernel)

private theorem cert888888888888251 : Nat.Prime 888888888888251 :=
  certifiedPrime 888888888888251 6 [(2, 1), (5, 3), (29221, 1), (121678093, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert121678093) (by decide +kernel)

private theorem cert1342556415646387 : Nat.Prime 1342556415646387 :=
  certifiedPrime 1342556415646387 3 [(2, 1), (3, 1), (23, 1), (477839, 1), (20359723, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert477839
    · exact cert20359723) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert44544050672073149 : Nat.Prime 44544050672073149 :=
  certifiedPrime 44544050672073149 2 [(2, 2), (7, 1), (3499, 1), (454661032459, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert454661032459) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert88528641337462393 : Nat.Prime 88528641337462393 :=
  certifiedPrime 88528641337462393 5 [(2, 3), (3, 2), (11, 1), (542603, 1), (206004367, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert542603
    · exact cert206004367) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert243902283254114951 : Nat.Prime 243902283254114951 :=
  certifiedPrime 243902283254114951 7 [(2, 1), (5, 2), (53, 1), (137, 1), (261761, 1), (2566519, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert261761
    · exact cert2566519) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert888888888888888281 : Nat.Prime 888888888888888281 :=
  certifiedPrime 888888888888888281 3 [(2, 3), (5, 1), (19, 1), (277, 1), (4222348892689, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert4222348892689) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert29818906342241305459 : Nat.Prime 29818906342241305459 :=
  certifiedPrime 29818906342241305459 2 [(2, 1), (3, 1), (13, 1), (19, 1), (30223, 1), (665741969003, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert665741969003) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert68344111112520967397 : Nat.Prime 68344111112520967397 :=
  certifiedPrime 68344111112520967397 2 [(2, 2), (193, 1), (88528641337462393, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert88528641337462393) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert25687620712631907650219 : Nat.Prime 25687620712631907650219 :=
  certifiedPrime 25687620712631907650219 2 [(2, 1), (13, 1), (59, 1), (4969, 1), (61929067, 1), (54417049, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert61929067
    · exact cert54417049) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert473882059590898826354429 : Nat.Prime 473882059590898826354429 :=
  certifiedPrime 473882059590898826354429 2 [(2, 2), (29, 1), (137, 1), (29818906342241305459, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert29818906342241305459) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert592026232903249419751291 : Nat.Prime 592026232903249419751291 :=
  certifiedPrime 592026232903249419751291 3 [(2, 1), (3, 1), (5, 1), (59, 1), (4646676871, 1), (71982215887, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert4646676871
    · exact cert71982215887) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert54395717395056018089792779 : Nat.Prime 54395717395056018089792779 :=
  certifiedPrime 54395717395056018089792779 3 [(2, 1), (3, 3), (83, 1), (90527, 1), (245261, 1), (164191, 1), (3329177, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert245261
    · exact cert164191
    · exact cert3329177) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert888888888888888888888888173 : Nat.Prime 888888888888888888888888173 :=
  certifiedPrime 888888888888888888888888173 2 [(2, 2), (19, 1), (47953247, 1), (243902283254114951, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert47953247
    · exact cert243902283254114951) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert2924504498411810683491172273 : Nat.Prime 2924504498411810683491172273 :=
  certifiedPrime 2924504498411810683491172273 5 [(2, 4), (3, 1), (1973, 1), (693257, 1), (44544050672073149, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert693257
    · exact cert44544050672073149) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert8835873647006847802076430307 : Nat.Prime 8835873647006847802076430307 :=
  certifiedPrime 8835873647006847802076430307 2 [(2, 1), (3, 1), (57329, 1), (25687620712631907650219, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert25687620712631907650219) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert8888888888888888888888888131 : Nat.Prime 8888888888888888888888888131 :=
  certifiedPrime 8888888888888888888888888131 3 [(2, 1), (3, 1), (5, 1), (31, 1), (8233, 1), (3100594027, 1), (374422128251, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert3100594027
    · exact cert374422128251) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert88888888888888888888888888888421 : Nat.Prime 88888888888888888888888888888421 :=
  certifiedPrime 88888888888888888888888888888421 2 [(2, 2), (5, 1), (503, 1), (8835873647006847802076430307, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert8835873647006847802076430307) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert88888888888888888888888888888847 : Nat.Prime 88888888888888888888888888888847 :=
  certifiedPrime 88888888888888888888888888888847 5 [(2, 1), (93787987, 1), (473882059590898826354429, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact cert93787987
    · exact cert473882059590898826354429) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert888888888888888888888888888888888113 : Nat.Prime 888888888888888888888888888888888113 :=
  certifiedPrime 888888888888888888888888888888888113 3 [(2, 4), (1021322233, 1), (54395717395056018089792779, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact cert1021322233
    · exact cert54395717395056018089792779) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert888888888888888888888888888888888888888888277 : Nat.Prime 888888888888888888888888888888888888888888277 :=
  certifiedPrime 888888888888888888888888888888888888888888277 11 [(2, 2), (3, 2), (59, 1), (79, 1), (1232999, 1), (62864005586227, 1), (68344111112520967397, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert1232999
    · exact cert62864005586227
    · exact cert68344111112520967397) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert11246857829785298032131713493097382201328082566355750768633 : Nat.Prime 11246857829785298032131713493097382201328082566355750768633 :=
  certifiedPrime 11246857829785298032131713493097382201328082566355750768633 5 [(2, 3), (3, 1), (13, 1), (47, 1), (195341228813, 1), (1342556415646387, 1), (2924504498411810683491172273, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert195341228813
    · exact cert1342556415646387
    · exact cert2924504498411810683491172273) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888149 : Nat.Prime 888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888149 :=
  certifiedPrime 888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888149 2 [(2, 2), (37, 1), (59, 1), (193, 1), (10937, 1), (7242793, 1), (592026232903249419751291, 1), (11246857829785298032131713493097382201328082566355750768633, 1)] (by decide) (by
    intro qk hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact cert7242793
    · exact cert592026232903249419751291
    · exact cert11246857829785298032131713493097382201328082566355750768633) (by decide +kernel)

private theorem cnt2 : Nat.count Nat.Prime 2 = 0 := by decide

set_option maxRecDepth 4096 in
private theorem cnt3 : Nat.count Nat.Prime 3 = 1 :=
  extendCount 2 1 0 cnt2 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt5 : Nat.count Nat.Prime 5 = 2 :=
  extendCount 3 2 1 cnt3 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt7 : Nat.count Nat.Prime 7 = 3 :=
  extendCount 5 2 2 cnt5 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt11 : Nat.count Nat.Prime 11 = 4 :=
  extendCount 7 4 3 cnt7 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt13 : Nat.count Nat.Prime 13 = 5 :=
  extendCount 11 2 4 cnt11 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt17 : Nat.count Nat.Prime 17 = 6 :=
  extendCount 13 4 5 cnt13 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt19 : Nat.count Nat.Prime 19 = 7 :=
  extendCount 17 2 6 cnt17 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt23 : Nat.count Nat.Prime 23 = 8 :=
  extendCount 19 4 7 cnt19 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt29 : Nat.count Nat.Prime 29 = 9 :=
  extendCount 23 6 8 cnt23 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt31 : Nat.count Nat.Prime 31 = 10 :=
  extendCount 29 2 9 cnt29 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt37 : Nat.count Nat.Prime 37 = 11 :=
  extendCount 31 6 10 cnt31 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt41 : Nat.count Nat.Prime 41 = 12 :=
  extendCount 37 4 11 cnt37 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt43 : Nat.count Nat.Prime 43 = 13 :=
  extendCount 41 2 12 cnt41 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt47 : Nat.count Nat.Prime 47 = 14 :=
  extendCount 43 4 13 cnt43 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt53 : Nat.count Nat.Prime 53 = 15 :=
  extendCount 47 6 14 cnt47 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt59 : Nat.count Nat.Prime 59 = 16 :=
  extendCount 53 6 15 cnt53 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt61 : Nat.count Nat.Prime 61 = 17 :=
  extendCount 59 2 16 cnt59 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt67 : Nat.count Nat.Prime 67 = 18 :=
  extendCount 61 6 17 cnt61 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt71 : Nat.count Nat.Prime 71 = 19 :=
  extendCount 67 4 18 cnt67 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt73 : Nat.count Nat.Prime 73 = 20 :=
  extendCount 71 2 19 cnt71 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt79 : Nat.count Nat.Prime 79 = 21 :=
  extendCount 73 6 20 cnt73 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt83 : Nat.count Nat.Prime 83 = 22 :=
  extendCount 79 4 21 cnt79 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt89 : Nat.count Nat.Prime 89 = 23 :=
  extendCount 83 6 22 cnt83 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt97 : Nat.count Nat.Prime 97 = 24 :=
  extendCount 89 8 23 cnt89 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt101 : Nat.count Nat.Prime 101 = 25 :=
  extendCount 97 4 24 cnt97 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt103 : Nat.count Nat.Prime 103 = 26 :=
  extendCount 101 2 25 cnt101 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt107 : Nat.count Nat.Prime 107 = 27 :=
  extendCount 103 4 26 cnt103 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt109 : Nat.count Nat.Prime 109 = 28 :=
  extendCount 107 2 27 cnt107 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt113 : Nat.count Nat.Prime 113 = 29 :=
  extendCount 109 4 28 cnt109 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt127 : Nat.count Nat.Prime 127 = 30 :=
  extendCount 113 14 29 cnt113 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt131 : Nat.count Nat.Prime 131 = 31 :=
  extendCount 127 4 30 cnt127 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt137 : Nat.count Nat.Prime 137 = 32 :=
  extendCount 131 6 31 cnt131 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt139 : Nat.count Nat.Prime 139 = 33 :=
  extendCount 137 2 32 cnt137 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt149 : Nat.count Nat.Prime 149 = 34 :=
  extendCount 139 10 33 cnt139 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt151 : Nat.count Nat.Prime 151 = 35 :=
  extendCount 149 2 34 cnt149 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt157 : Nat.count Nat.Prime 157 = 36 :=
  extendCount 151 6 35 cnt151 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt163 : Nat.count Nat.Prime 163 = 37 :=
  extendCount 157 6 36 cnt157 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt167 : Nat.count Nat.Prime 167 = 38 :=
  extendCount 163 4 37 cnt163 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt173 : Nat.count Nat.Prime 173 = 39 :=
  extendCount 167 6 38 cnt167 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt179 : Nat.count Nat.Prime 179 = 40 :=
  extendCount 173 6 39 cnt173 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt181 : Nat.count Nat.Prime 181 = 41 :=
  extendCount 179 2 40 cnt179 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt191 : Nat.count Nat.Prime 191 = 42 :=
  extendCount 181 10 41 cnt181 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt193 : Nat.count Nat.Prime 193 = 43 :=
  extendCount 191 2 42 cnt191 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt197 : Nat.count Nat.Prime 197 = 44 :=
  extendCount 193 4 43 cnt193 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt199 : Nat.count Nat.Prime 199 = 45 :=
  extendCount 197 2 44 cnt197 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt211 : Nat.count Nat.Prime 211 = 46 :=
  extendCount 199 12 45 cnt199 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt223 : Nat.count Nat.Prime 223 = 47 :=
  extendCount 211 12 46 cnt211 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt227 : Nat.count Nat.Prime 227 = 48 :=
  extendCount 223 4 47 cnt223 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt229 : Nat.count Nat.Prime 229 = 49 :=
  extendCount 227 2 48 cnt227 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt233 : Nat.count Nat.Prime 233 = 50 :=
  extendCount 229 4 49 cnt229 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt239 : Nat.count Nat.Prime 239 = 51 :=
  extendCount 233 6 50 cnt233 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt241 : Nat.count Nat.Prime 241 = 52 :=
  extendCount 239 2 51 cnt239 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt251 : Nat.count Nat.Prime 251 = 53 :=
  extendCount 241 10 52 cnt241 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt257 : Nat.count Nat.Prime 257 = 54 :=
  extendCount 251 6 53 cnt251 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt263 : Nat.count Nat.Prime 263 = 55 :=
  extendCount 257 6 54 cnt257 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt269 : Nat.count Nat.Prime 269 = 56 :=
  extendCount 263 6 55 cnt263 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt271 : Nat.count Nat.Prime 271 = 57 :=
  extendCount 269 2 56 cnt269 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt277 : Nat.count Nat.Prime 277 = 58 :=
  extendCount 271 6 57 cnt271 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt281 : Nat.count Nat.Prime 281 = 59 :=
  extendCount 277 4 58 cnt277 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt283 : Nat.count Nat.Prime 283 = 60 :=
  extendCount 281 2 59 cnt281 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt293 : Nat.count Nat.Prime 293 = 61 :=
  extendCount 283 10 60 cnt283 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt307 : Nat.count Nat.Prime 307 = 62 :=
  extendCount 293 14 61 cnt293 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt311 : Nat.count Nat.Prime 311 = 63 :=
  extendCount 307 4 62 cnt307 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt313 : Nat.count Nat.Prime 313 = 64 :=
  extendCount 311 2 63 cnt311 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt317 : Nat.count Nat.Prime 317 = 65 :=
  extendCount 313 4 64 cnt313 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt331 : Nat.count Nat.Prime 331 = 66 :=
  extendCount 317 14 65 cnt317 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt337 : Nat.count Nat.Prime 337 = 67 :=
  extendCount 331 6 66 cnt331 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt347 : Nat.count Nat.Prime 347 = 68 :=
  extendCount 337 10 67 cnt337 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt349 : Nat.count Nat.Prime 349 = 69 :=
  extendCount 347 2 68 cnt347 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt353 : Nat.count Nat.Prime 353 = 70 :=
  extendCount 349 4 69 cnt349 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt359 : Nat.count Nat.Prime 359 = 71 :=
  extendCount 353 6 70 cnt353 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt367 : Nat.count Nat.Prime 367 = 72 :=
  extendCount 359 8 71 cnt359 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt373 : Nat.count Nat.Prime 373 = 73 :=
  extendCount 367 6 72 cnt367 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt379 : Nat.count Nat.Prime 379 = 74 :=
  extendCount 373 6 73 cnt373 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt383 : Nat.count Nat.Prime 383 = 75 :=
  extendCount 379 4 74 cnt379 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt389 : Nat.count Nat.Prime 389 = 76 :=
  extendCount 383 6 75 cnt383 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt397 : Nat.count Nat.Prime 397 = 77 :=
  extendCount 389 8 76 cnt389 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt401 : Nat.count Nat.Prime 401 = 78 :=
  extendCount 397 4 77 cnt397 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt409 : Nat.count Nat.Prime 409 = 79 :=
  extendCount 401 8 78 cnt401 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt419 : Nat.count Nat.Prime 419 = 80 :=
  extendCount 409 10 79 cnt409 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt421 : Nat.count Nat.Prime 421 = 81 :=
  extendCount 419 2 80 cnt419 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt431 : Nat.count Nat.Prime 431 = 82 :=
  extendCount 421 10 81 cnt421 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt433 : Nat.count Nat.Prime 433 = 83 :=
  extendCount 431 2 82 cnt431 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt439 : Nat.count Nat.Prime 439 = 84 :=
  extendCount 433 6 83 cnt433 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt443 : Nat.count Nat.Prime 443 = 85 :=
  extendCount 439 4 84 cnt439 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt449 : Nat.count Nat.Prime 449 = 86 :=
  extendCount 443 6 85 cnt443 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt457 : Nat.count Nat.Prime 457 = 87 :=
  extendCount 449 8 86 cnt449 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt461 : Nat.count Nat.Prime 461 = 88 :=
  extendCount 457 4 87 cnt457 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt463 : Nat.count Nat.Prime 463 = 89 :=
  extendCount 461 2 88 cnt461 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt467 : Nat.count Nat.Prime 467 = 90 :=
  extendCount 463 4 89 cnt463 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt479 : Nat.count Nat.Prime 479 = 91 :=
  extendCount 467 12 90 cnt467 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt487 : Nat.count Nat.Prime 487 = 92 :=
  extendCount 479 8 91 cnt479 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt491 : Nat.count Nat.Prime 491 = 93 :=
  extendCount 487 4 92 cnt487 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt499 : Nat.count Nat.Prime 499 = 94 :=
  extendCount 491 8 93 cnt491 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt503 : Nat.count Nat.Prime 503 = 95 :=
  extendCount 499 4 94 cnt499 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt509 : Nat.count Nat.Prime 509 = 96 :=
  extendCount 503 6 95 cnt503 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt521 : Nat.count Nat.Prime 521 = 97 :=
  extendCount 509 12 96 cnt509 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt523 : Nat.count Nat.Prime 523 = 98 :=
  extendCount 521 2 97 cnt521 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cnt541 : Nat.count Nat.Prime 541 = 99 :=
  extendCount 523 18 98 cnt523 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem witness4 : HasPrime 4 :=
  witness 4 7 2 887 (by norm_num1) cnt7 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness5 : HasPrime 5 :=
  witness 5 11 1 811 (by norm_num1) cnt11 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness6 : HasPrime 6 :=
  witness 6 13 3 88813 (by norm_num1) cnt13 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness7 : HasPrime 7 :=
  witness 7 17 3 88817 (by norm_num1) cnt17 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness8 : HasPrime 8 :=
  witness 8 19 2 8819 (by norm_num1) cnt19 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness9 : HasPrime 9 :=
  witness 9 23 1 823 (by norm_num1) cnt23 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness10 : HasPrime 10 :=
  witness 10 29 1 829 (by norm_num1) cnt29 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness11 : HasPrime 11 :=
  witness 11 31 2 8831 (by norm_num1) cnt31 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness12 : HasPrime 12 :=
  witness 12 37 2 8837 (by norm_num1) cnt37 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness13 : HasPrime 13 :=
  witness 13 41 6 88888841 (by norm_num1) cnt41 (by decide) (by decide +kernel) cert88888841

set_option maxRecDepth 4096 in
private theorem witness14 : HasPrime 14 :=
  witness 14 43 3 88843 (by norm_num1) cnt43 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness15 : HasPrime 15 :=
  witness 15 47 30 88888888888888888888888888888847 (by norm_num1) cnt47 (by decide) (by decide +kernel) cert88888888888888888888888888888847

set_option maxRecDepth 4096 in
private theorem witness16 : HasPrime 16 :=
  witness 16 53 1 853 (by norm_num1) cnt53 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness17 : HasPrime 17 :=
  witness 17 59 1 859 (by norm_num1) cnt59 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness18 : HasPrime 18 :=
  witness 18 61 2 8861 (by norm_num1) cnt61 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness19 : HasPrime 19 :=
  witness 19 67 2 8867 (by norm_num1) cnt67 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness20 : HasPrime 20 :=
  witness 20 71 4 888871 (by norm_num1) cnt71 (by decide) (by decide +kernel) cert888871

set_option maxRecDepth 4096 in
private theorem witness21 : HasPrime 21 :=
  witness 21 73 3 88873 (by norm_num1) cnt73 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness22 : HasPrime 22 :=
  witness 22 79 6 88888879 (by norm_num1) cnt79 (by decide) (by decide +kernel) cert88888879

set_option maxRecDepth 4096 in
private theorem witness23 : HasPrime 23 :=
  witness 23 83 1 883 (by norm_num1) cnt83 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness24 : HasPrime 24 :=
  witness 24 89 12 88888888888889 (by norm_num1) cnt89 (by decide) (by decide +kernel) cert88888888888889

set_option maxRecDepth 4096 in
private theorem witness25 : HasPrime 25 :=
  witness 25 97 3 88897 (by norm_num1) cnt97 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness26 : HasPrime 26 :=
  witness 26 101 1 8101 (by norm_num1) cnt101 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness27 : HasPrime 27 :=
  witness 27 103 3 888103 (by norm_num1) cnt103 (by decide) (by decide +kernel) cert888103

set_option maxRecDepth 4096 in
private theorem witness28 : HasPrime 28 :=
  witness 28 107 4 8888107 (by norm_num1) cnt107 (by decide) (by decide +kernel) cert8888107

set_option maxRecDepth 4096 in
private theorem witness29 : HasPrime 29 :=
  witness 29 109 3 888109 (by norm_num1) cnt109 (by decide) (by decide +kernel) cert888109

set_option maxRecDepth 4096 in
private theorem witness30 : HasPrime 30 :=
  witness 30 113 33 888888888888888888888888888888888113 (by norm_num1) cnt113 (by decide) (by decide +kernel) cert888888888888888888888888888888888113

set_option maxRecDepth 4096 in
private theorem witness31 : HasPrime 31 :=
  witness 31 127 9 888888888127 (by norm_num1) cnt127 (by decide) (by decide +kernel) cert888888888127

set_option maxRecDepth 4096 in
private theorem witness32 : HasPrime 32 :=
  witness 32 131 25 8888888888888888888888888131 (by norm_num1) cnt131 (by decide) (by decide +kernel) cert8888888888888888888888888131

set_option maxRecDepth 4096 in
private theorem witness33 : HasPrime 33 :=
  witness 33 137 4 8888137 (by norm_num1) cnt137 (by decide) (by decide +kernel) cert8888137

set_option maxRecDepth 4096 in
private theorem witness34 : HasPrime 34 :=
  witness 34 139 6 888888139 (by norm_num1) cnt139 (by decide) (by decide +kernel) cert888888139

set_option maxRecDepth 4096 in
private theorem witness35 : HasPrime 35 :=
  witness 35 149 96 888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888149 (by norm_num1) cnt149 (by decide) (by decide +kernel) cert888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888149

set_option maxRecDepth 4096 in
private theorem witness37 : HasPrime 37 :=
  witness 37 157 3 888157 (by norm_num1) cnt157 (by decide) (by decide +kernel) cert888157

set_option maxRecDepth 4096 in
private theorem witness38 : HasPrime 38 :=
  witness 38 163 3 888163 (by norm_num1) cnt163 (by decide) (by decide +kernel) cert888163

set_option maxRecDepth 4096 in
private theorem witness39 : HasPrime 39 :=
  witness 39 167 1 8167 (by norm_num1) cnt167 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness40 : HasPrime 40 :=
  witness 40 173 24 888888888888888888888888173 (by norm_num1) cnt173 (by decide) (by decide +kernel) cert888888888888888888888888173

set_option maxRecDepth 4096 in
private theorem witness41 : HasPrime 41 :=
  witness 41 179 1 8179 (by norm_num1) cnt179 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness42 : HasPrime 42 :=
  witness 42 181 12 888888888888181 (by norm_num1) cnt181 (by decide) (by decide +kernel) cert888888888888181

set_option maxRecDepth 4096 in
private theorem witness43 : HasPrime 43 :=
  witness 43 191 1 8191 (by norm_num1) cnt191 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness44 : HasPrime 44 :=
  witness 44 193 11 88888888888193 (by norm_num1) cnt193 (by decide) (by decide +kernel) cert88888888888193

set_option maxRecDepth 4096 in
private theorem witness45 : HasPrime 45 :=
  witness 45 197 4 8888197 (by norm_num1) cnt197 (by decide) (by decide +kernel) cert8888197

set_option maxRecDepth 4096 in
private theorem witness46 : HasPrime 46 :=
  witness 46 199 5 88888199 (by norm_num1) cnt199 (by decide) (by decide +kernel) cert88888199

set_option maxRecDepth 4096 in
private theorem witness47 : HasPrime 47 :=
  witness 47 211 2 88211 (by norm_num1) cnt211 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness48 : HasPrime 48 :=
  witness 48 223 2 88223 (by norm_num1) cnt223 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness49 : HasPrime 49 :=
  witness 49 227 12 888888888888227 (by norm_num1) cnt227 (by decide) (by decide +kernel) cert888888888888227

set_option maxRecDepth 4096 in
private theorem witness50 : HasPrime 50 :=
  witness 50 229 11 88888888888229 (by norm_num1) cnt229 (by decide) (by decide +kernel) cert88888888888229

set_option maxRecDepth 4096 in
private theorem witness51 : HasPrime 51 :=
  witness 51 233 1 8233 (by norm_num1) cnt233 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness53 : HasPrime 53 :=
  witness 53 241 2 88241 (by norm_num1) cnt241 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness54 : HasPrime 54 :=
  witness 54 251 12 888888888888251 (by norm_num1) cnt251 (by decide) (by decide +kernel) cert888888888888251

set_option maxRecDepth 4096 in
private theorem witness55 : HasPrime 55 :=
  witness 55 257 3 888257 (by norm_num1) cnt257 (by decide) (by decide +kernel) cert888257

set_option maxRecDepth 4096 in
private theorem witness56 : HasPrime 56 :=
  witness 56 263 1 8263 (by norm_num1) cnt263 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness57 : HasPrime 57 :=
  witness 57 269 1 8269 (by norm_num1) cnt269 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness58 : HasPrime 58 :=
  witness 58 271 3 888271 (by norm_num1) cnt271 (by decide) (by decide +kernel) cert888271

set_option maxRecDepth 4096 in
private theorem witness59 : HasPrime 59 :=
  witness 59 277 42 888888888888888888888888888888888888888888277 (by norm_num1) cnt277 (by decide) (by decide +kernel) cert888888888888888888888888888888888888888888277

set_option maxRecDepth 4096 in
private theorem witness60 : HasPrime 60 :=
  witness 60 281 15 888888888888888281 (by norm_num1) cnt281 (by decide) (by decide +kernel) cert888888888888888281

set_option maxRecDepth 4096 in
private theorem witness61 : HasPrime 61 :=
  witness 61 283 6 888888283 (by norm_num1) cnt283 (by decide) (by decide +kernel) cert888888283

set_option maxRecDepth 4096 in
private theorem witness62 : HasPrime 62 :=
  witness 62 293 1 8293 (by norm_num1) cnt293 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness63 : HasPrime 63 :=
  witness 63 307 11 88888888888307 (by norm_num1) cnt307 (by decide) (by decide +kernel) cert88888888888307

set_option maxRecDepth 4096 in
private theorem witness64 : HasPrime 64 :=
  witness 64 311 1 8311 (by norm_num1) cnt311 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness65 : HasPrime 65 :=
  witness 65 313 3 888313 (by norm_num1) cnt313 (by decide) (by decide +kernel) cert888313

set_option maxRecDepth 4096 in
private theorem witness66 : HasPrime 66 :=
  witness 66 317 1 8317 (by norm_num1) cnt317 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness67 : HasPrime 67 :=
  witness 67 331 6 888888331 (by norm_num1) cnt331 (by decide) (by decide +kernel) cert888888331

set_option maxRecDepth 4096 in
private theorem witness68 : HasPrime 68 :=
  witness 68 337 2 88337 (by norm_num1) cnt337 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness69 : HasPrime 69 :=
  witness 69 347 6 888888347 (by norm_num1) cnt347 (by decide) (by decide +kernel) cert888888347

set_option maxRecDepth 4096 in
private theorem witness70 : HasPrime 70 :=
  witness 70 349 6 888888349 (by norm_num1) cnt349 (by decide) (by decide +kernel) cert888888349

set_option maxRecDepth 4096 in
private theorem witness71 : HasPrime 71 :=
  witness 71 353 1 8353 (by norm_num1) cnt353 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness72 : HasPrime 72 :=
  witness 72 359 3 888359 (by norm_num1) cnt359 (by decide) (by decide +kernel) cert888359

set_option maxRecDepth 4096 in
private theorem witness73 : HasPrime 73 :=
  witness 73 367 9 888888888367 (by norm_num1) cnt367 (by decide) (by decide +kernel) cert888888888367

set_option maxRecDepth 4096 in
private theorem witness74 : HasPrime 74 :=
  witness 74 373 3 888373 (by norm_num1) cnt373 (by decide) (by decide +kernel) cert888373

set_option maxRecDepth 4096 in
private theorem witness75 : HasPrime 75 :=
  witness 75 379 2 88379 (by norm_num1) cnt379 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness76 : HasPrime 76 :=
  witness 76 383 7 8888888383 (by norm_num1) cnt383 (by decide) (by decide +kernel) cert8888888383

set_option maxRecDepth 4096 in
private theorem witness77 : HasPrime 77 :=
  witness 77 389 1 8389 (by norm_num1) cnt389 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness78 : HasPrime 78 :=
  witness 78 397 2 88397 (by norm_num1) cnt397 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness79 : HasPrime 79 :=
  witness 79 401 9 888888888401 (by norm_num1) cnt401 (by decide) (by decide +kernel) cert888888888401

set_option maxRecDepth 4096 in
private theorem witness80 : HasPrime 80 :=
  witness 80 409 3 888409 (by norm_num1) cnt409 (by decide) (by decide +kernel) cert888409

set_option maxRecDepth 4096 in
private theorem witness81 : HasPrime 81 :=
  witness 81 419 1 8419 (by norm_num1) cnt419 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness82 : HasPrime 82 :=
  witness 82 421 29 88888888888888888888888888888421 (by norm_num1) cnt421 (by decide) (by decide +kernel) cert88888888888888888888888888888421

set_option maxRecDepth 4096 in
private theorem witness83 : HasPrime 83 :=
  witness 83 431 1 8431 (by norm_num1) cnt431 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness84 : HasPrime 84 :=
  witness 84 433 8 88888888433 (by norm_num1) cnt433 (by decide) (by decide +kernel) cert88888888433

set_option maxRecDepth 4096 in
private theorem witness86 : HasPrime 86 :=
  witness 86 443 1 8443 (by norm_num1) cnt443 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness87 : HasPrime 87 :=
  witness 87 449 4 8888449 (by norm_num1) cnt449 (by decide) (by decide +kernel) cert8888449

set_option maxRecDepth 4096 in
private theorem witness88 : HasPrime 88 :=
  witness 88 457 3 888457 (by norm_num1) cnt457 (by decide) (by decide +kernel) cert888457

set_option maxRecDepth 4096 in
private theorem witness89 : HasPrime 89 :=
  witness 89 461 1 8461 (by norm_num1) cnt461 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness90 : HasPrime 90 :=
  witness 90 463 2 88463 (by norm_num1) cnt463 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness91 : HasPrime 91 :=
  witness 91 467 1 8467 (by norm_num1) cnt467 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness92 : HasPrime 92 :=
  witness 92 479 3 888479 (by norm_num1) cnt479 (by decide) (by decide +kernel) cert888479

set_option maxRecDepth 4096 in
private theorem witness93 : HasPrime 93 :=
  witness 93 487 9 888888888487 (by norm_num1) cnt487 (by decide) (by decide +kernel) cert888888888487

set_option maxRecDepth 4096 in
private theorem witness94 : HasPrime 94 :=
  witness 94 491 4 8888491 (by norm_num1) cnt491 (by decide) (by decide +kernel) cert8888491

set_option maxRecDepth 4096 in
private theorem witness95 : HasPrime 95 :=
  witness 95 499 2 88499 (by norm_num1) cnt499 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness97 : HasPrime 97 :=
  witness 97 509 6 888888509 (by norm_num1) cnt509 (by decide) (by decide +kernel) cert888888509

set_option maxRecDepth 4096 in
private theorem witness98 : HasPrime 98 :=
  witness 98 521 1 8521 (by norm_num1) cnt521 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness99 : HasPrime 99 :=
  witness 99 523 2 88523 (by norm_num1) cnt523 (by decide) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 4096 in
private theorem witness100 : HasPrime 100 :=
  witness 100 541 3 888541 (by norm_num1) cnt541 (by decide) (by decide +kernel) cert888541

section

/-- The remaining explicit candidates, each admitting an independently verifiable PARI ECPP certificate. -/
def H1 : Prop :=
  (OMA.S_oeis_a113890.prefixed 240 239).Prime ∧
  (OMA.S_oeis_a113890.prefixed 977 439).Prime

/-- The only two indices at most 100 still requiring a prime search. -/
def H2 : Prop := ∀ n ∈ ([36, 96] : List ℕ), OMA.S_oeis_a113890.HasPrime n

end

section

set_option maxHeartbeats 1000000 in
private theorem finiteRange (h₁ : H1) (h₂ : H2) :
    ∀ n : ℕ, 3 < n → n ≤ 100 → HasPrime n := by
  intro n hlo hhi
  obtain ⟨h52, h85⟩ := h₁
  interval_cases n
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact h₂ 36 (by decide)
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness 52 239 240 _ (by norm_num1) cnt239 (by decide) rfl h52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness 85 439 977 _ (by norm_num1) cnt439 (by decide) rfl h85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92
  · exact witness93
  · exact witness94
  · exact witness95
  · exact h₂ 96 (by decide)
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100

end

/-- The original conjecture at indices greater than 100. -/
def H3 : Prop := ∀ n : ℕ, 100 < n → OMA.S_oeis_a113890.HasPrime n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a113890.main := by
  intro h₁ h₂ h₃ n hn
  by_cases h : n ≤ 100
  · exact finiteRange h₁ h₂ n hn h
  · exact h₃ n (by omega)

end OMA.R_oeis_a113890_R2
