import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-!
# Prime divisors of the ternary seed

Factor a number, replace any prime greater than three by its successor, and
repeat until only twos and threes remain. A list of replaced primes records
this process in an integer product identity. Its terminal exponent of two is
independent of the order of replacement.

For an admissible pair of exponents, every odd prime in `3 ^ e + 1` occurs
once. The seed's own exponent of two is at most two. It therefore suffices
to bound the number of odd prime divisors and the terminal exponent of two
for one such divisor. The converse below shows both bounds are necessary.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3.ThreeWeight

/-- Uniformly bound the number of distinct odd prime divisors of the ternary seed. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q ∧ 3 < q) →
    (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q) →
    ((3 ^ e + 1).primeFactors.erase 2).card ≤ B

/-- Uniformly bound the exponent of two in a single seed prime's terminal product. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q ∧ 3 < q) →
    (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q) →
    ∀ p ∈ (3 ^ e + 1).primeFactors.erase 2, ∀ (L : List ℕ) (b c : ℕ),
      (∀ q ∈ L, Nat.Prime q ∧ 3 < q) →
      p * (L.map (· + 1)).prod = 2 ^ b * 3 ^ c * L.prod → b ≤ B

/-- A list records the primes replaced by their successors, with multiplicity. -/
theorem expansion_exists (n : ℕ) (hn : 0 < n) :
    ∃ (L : List ℕ) (b c : ℕ), (∀ p ∈ L, Nat.Prime p ∧ 3 < p) ∧
      n * (L.map (· + 1)).prod = 2 ^ b * 3 ^ c * L.prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨[], 0, 0, by simp, by decide⟩
    by_cases h2 : n = 2
    · subst n
      exact ⟨[], 1, 0, by simp, by decide⟩
    by_cases h3 : n = 3
    · subst n
      exact ⟨[], 0, 1, by simp, by decide⟩
    by_cases hp : n.Prime
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
      obtain ⟨L, b, c, hL, hprod⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨n :: L, b + 1, c, ?_, ?_⟩
      · simpa only [List.forall_mem_cons] using And.intro (And.intro hp (by omega : 3 < n)) hL
      · simp only [List.map_cons, List.prod_cons, pow_succ]
        have succ_eq : n + 1 = 2 * (k + 1) := by omega
        calc
          n * ((n + 1) * (L.map (· + 1)).prod) =
              n * 2 * ((k + 1) * (L.map (· + 1)).prod) := by rw [succ_eq]; ring
          _ = _ := by rw [hprod]; ring
    · obtain ⟨x, y, hx, hy, hxy⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have pos : 0 < x * y := by rwa [hxy]
      obtain ⟨L, b, c, hL, hprod⟩ := ih x hx (Nat.pos_of_mul_pos_right pos)
      obtain ⟨M, d, f, hM, hprod'⟩ := ih y hy (Nat.pos_of_mul_pos_left pos)
      refine ⟨L ++ M, b + d, c + f, ?_, ?_⟩
      · simpa only [List.forall_mem_append] using And.intro hL hM
      · rw [← hxy, List.map_append, List.prod_append, List.prod_append, pow_add, pow_add]
        calc
          _ = (x * (L.map (· + 1)).prod) * (y * (M.map (· + 1)).prod) := by ring
          _ = _ := by rw [hprod, hprod']; ring

theorem weight_one {U : ℕ → ℕ}
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) : U 1 = 0 := by
  have h := hm 1 1 (by decide) (by decide)
  simpa using h

theorem weight_pow {U : ℕ → ℕ}
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y)
    (x k : ℕ) (hx : x ≠ 0) : U (x ^ k) = k * U x := by
  induction k with
  | zero => simp [weight_one hm]
  | succ k ih => rw [pow_succ, hm _ _ (pow_ne_zero _ hx) hx, ih, Nat.succ_mul]

/-- In any such product identity the terminal exponent of two equals the normalized weight. -/
theorem expansion_weight {n b c : ℕ} (hn : n ≠ 0) {L : List ℕ}
    (hL : ∀ p ∈ L, Nat.Prime p ∧ 3 < p)
    (hprod : n * (L.map (· + 1)).prod = 2 ^ b * 3 ^ c * L.prod)
    {U : ℕ → ℕ} (u2 : U 2 = 1) (u3 : U 3 = 0)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y)
    (hs : ∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p) : U n = b := by
  have cancel (M : List ℕ) (hM : ∀ p ∈ M, Nat.Prime p ∧ 3 < p) :
      (M.map (· + 1)).prod ≠ 0 ∧ M.prod ≠ 0 ∧ U (M.map (· + 1)).prod = U M.prod := by
    induction M with
    | nil => simp
    | cons r M ih =>
      obtain ⟨hr, tail⟩ := List.forall_mem_cons.mp hM
      obtain ⟨hm1, hm0, eq⟩ := ih tail
      simp only [List.map_cons, List.prod_cons]
      exact ⟨mul_ne_zero (Nat.succ_ne_zero _) hm1, mul_ne_zero hr.1.ne_zero hm0,
        by rw [hm _ _ (Nat.succ_ne_zero _) hm1, hm _ _ hr.1.ne_zero hm0, hs r hr.1 hr.2, eq]⟩
  obtain ⟨hplus, hzero, heq⟩ := cancel L hL
  have eq := congrArg U hprod
  rw [hm _ _ hn hplus, hm _ _ (by positivity) hzero, hm _ _ (by positivity) (by positivity),
    weight_pow hm 2 b (by decide), weight_pow hm 3 c (by decide), u2, u3, heq] at eq
  simpa using eq

/-- The residue of a power of three modulo eight is either one or three. -/
theorem ternary_two_exponent (e : ℕ) : (3 ^ e + 1).factorization 2 ≤ 2 := by
  have res : 3 ^ e % 8 = 1 ∨ 3 ^ e % 8 = 3 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  by_contra! too_many
  have divides := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by positivity : 3 ^ e + 1 ≠ 0)).mpr too_many
  change 8 ∣ 3 ^ e + 1 at divides
  omega

/-- The integer product balance forces every seed prime above three to occur just once. -/
theorem large_factor_once {a e p : ℕ} {P : Finset ℕ} (primes : ∀ q ∈ P, Nat.Prime q)
    (balance : (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q))
    (hp : p ∈ (3 ^ e + 1).primeFactors) (large : 3 < p) :
    (3 ^ e + 1).factorization p = 1 := by
  classical
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpos := hp'.factorization_pos_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors hp)
  have nz : ∀ q ∈ P, q ≠ 0 := fun q hq => (primes q hq).ne_zero
  have seed_dvd : 3 ^ e + 1 ∣ 2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q) := by
    rw [← balance]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have bound := (Nat.factorization_le_iff_dvd (by positivity) (mul_ne_zero (by positivity)
    (Finset.prod_ne_zero_iff.mpr nz))).mpr seed_dvd p
  have pf : (∏ q ∈ P, q).factorization p = if p ∈ P then 1 else 0 := by
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ q ∈ P, (if q = p then 1 else 0) := by
        exact Finset.sum_congr rfl fun q hq => by rw [(primes q hq).factorization, Finsupp.single_apply]
      _ = _ := by simp
  simp only [Nat.factorization_mul (by positivity : 2 ^ (a + 1) * 3 ^ e ≠ 0)
    (Finset.prod_ne_zero_iff.mpr nz), Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0)
    (by positivity : 3 ^ e ≠ 0), Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, Finsupp.single_apply, if_neg (by omega : 2 ≠ p),
    if_neg (by omega : 3 ≠ p), pf, Nat.zero_add] at bound
  split at bound <;> omega

theorem odd_seed_prime_large {e p : ℕ} (he : 0 < e)
    (hp : p ∈ (3 ^ e + 1).primeFactors.erase 2) : 3 < p := by
  obtain ⟨h2, hm⟩ := Finset.mem_erase.mp hp
  have lb := (Nat.prime_of_mem_primeFactors hm).two_le
  have h3 : p ≠ 3 := by
    rintro rfl
    exact Nat.prime_three.not_dvd_one
      ((Nat.dvd_add_right (dvd_pow_self 3 he.ne')).mp (Nat.dvd_of_mem_primeFactors hm))
  omega

/-- The binary valuation and the separate prime weights account for the whole seed. -/
theorem seed_weight {e : ℕ} (once : ∀ p ∈ (3 ^ e + 1).primeFactors.erase 2,
      (3 ^ e + 1).factorization p = 1)
    {U : ℕ → ℕ} (u2 : U 2 = 1)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y) :
    U (3 ^ e + 1) = (3 ^ e + 1).factorization 2 + ∑ p ∈ (3 ^ e + 1).primeFactors.erase 2, U p := by
  classical
  let n := 3 ^ e + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp ((by decide : Odd (3 : ℕ)).pow.add_one), hn⟩
  have product (S : Finset ℕ) (nz : ∀ p ∈ S, p ≠ 0) :
      U (∏ p ∈ S, p ^ n.factorization p) = ∑ p ∈ S, n.factorization p * U p := by
    induction S using Finset.induction_on with
    | empty => simp [weight_one hm]
    | @insert p S hp ih =>
      have pn := nz p (Finset.mem_insert_self ..)
      have sn : ∀ q ∈ S, q ≠ 0 := fun q hq => nz q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.sum_insert hp, hm _ _ (pow_ne_zero _ pn)
        (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (sn q hq)), weight_pow hm _ _ pn, ih sn]
  change U n = n.factorization 2 + ∑ p ∈ n.primeFactors.erase 2, U p
  calc
    U n = ∑ p ∈ n.primeFactors, n.factorization p * U p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
      exact product _ fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero
    _ = _ := by
      rw [← Finset.add_sum_erase _ _ two, u2, Nat.mul_one]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => by rw [once p hp, Nat.one_mul])

/-- Each odd seed prime contributes a positive weight. -/
theorem prime_weight_pos {p : ℕ} (hp : p.Prime) (large : 3 < p)
    {U : ℕ → ℕ} (u2 : U 2 = 1)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x * y) = U x + U y)
    (hs : ∀ q : ℕ, q.Prime → 3 < q → U (q + 1) = U q) : 1 ≤ U p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  rw [← hs p hp large, show p + 1 = 2 * (k + 1) by omega,
    hm _ _ (by decide) (Nat.succ_ne_zero _), u2]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨K, count⟩ ⟨C, single⟩
  refine ⟨2 + K * C, ?_⟩
  intro a e ha he re ra ge ga profile U u2 u3 hm hs
  obtain ⟨P, hP, test⟩ := profile
  have primes := fun q hq => (hP q hq).1
  have balance := recover_product a e P primes test
  let S := (3 ^ e + 1).primeFactors.erase 2
  have hcard : S.card ≤ K := count a e ha he re ra ge ga P hP balance
  have once (p : ℕ) (hp : p ∈ S) : (3 ^ e + 1).factorization p = 1 :=
    large_factor_once primes balance (Finset.mem_of_mem_erase hp) (odd_seed_prime_large (by omega) hp)
  have per_prime (p : ℕ) (hp : p ∈ S) : U p ≤ C := by
    have large := odd_seed_prime_large (by omega : 0 < e) hp
    obtain ⟨L, b, c, hL, eq⟩ := expansion_exists p (by omega)
    rw [expansion_weight (by omega) hL eq u2 u3 hm hs]
    exact single a e ha he re ra ge ga P hP balance p hp L b c hL eq
  calc
    U (3 ^ e + 1) = (3 ^ e + 1).factorization 2 + ∑ p ∈ S, U p := seed_weight once u2 hm
    _ ≤ 2 + ∑ _p ∈ S, C := Nat.add_le_add (ternary_two_exponent e) (Finset.sum_le_sum per_prime)
    _ = 2 + S.card * C := by simp
    _ ≤ 2 + K * C := Nat.add_le_add_left (Nat.mul_le_mul_right C hcard) 2

/-- Each odd prime contributes at least one, and each single contribution is bounded by the total. -/
theorem bounds_necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3.H2 → H1 ∧ H2 := by
  rintro ⟨B, total⟩
  obtain ⟨U, u2, u3, hm, step⟩ := weight_exists 1 0 (fun _ => 0)
  have hs : ∀ p : ℕ, p.Prime → 3 < p → U (p + 1) = U p := by simpa using step
  constructor <;> refine ⟨B, ?_⟩ <;> intro a e ha he re ra ge ga P primes balance
  all_goals
    have ep : 2 ≤ e := by omega
    have profile := (exponents_realizable ha ep).mp (realize ha ep P primes balance)
    have upper := total a e ha he re ra ge ga profile U u2 u3 hm hs
    let S := (3 ^ e + 1).primeFactors.erase 2
    have once (p : ℕ) (hp : p ∈ S) : (3 ^ e + 1).factorization p = 1 :=
      large_factor_once (fun q hq => (primes q hq).1) balance (Finset.mem_of_mem_erase hp)
        (odd_seed_prime_large (by omega) hp)
    have sum_bound : ∑ p ∈ S, U p ≤ B := by
      rw [seed_weight once u2 hm] at upper
      change (3 ^ e + 1).factorization 2 + ∑ p ∈ S, U p ≤ B at upper
      omega
  · calc
      S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, U p := Finset.sum_le_sum fun p hp =>
        prime_weight_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
          (odd_seed_prime_large (by omega) hp) u2 hm hs
      _ ≤ B := sum_bound
  · intro p hp L b c hL eq
    have large := odd_seed_prime_large (by omega : 0 < e) hp
    rw [← expansion_weight (by omega) hL eq u2 u3 hm hs]
    exact (Finset.single_le_sum (f := U) (fun q _ => Nat.zero_le (U q)) hp).trans sum_bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1
