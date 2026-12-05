import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

/-! # Prime occurrence counts for the two shifted powers

Expand each prime p greater than 3 into the prime factors of p+1, retaining
one mark at p. All its children are strictly smaller. The expansion therefore
terminates, counts prime factors with multiplicity and is additive on products.
Applied to the unitary divisor identity, the contributions from the unknown
simple primes cancel. What remains can be tested separately on each shifted
power, including collisions between the two expansions. At a prime at least
5, the combined count recovers exactly its membership in the original support.
The remaining problems bound the ternary exponent and bound the binary
exponent for each fixed ternary input. The single-core balance identity is
from adammcarter’s ancestor reduction.
-/

-- Credit: @hkvst

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2

private theorem child_lt {p q : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p)
    (hq : q ∈ (p + 1).primeFactors) : q < p := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hq
  have hodd := hp.odd_of_ne_two (by omega)
  have hq2 := hqp.two_le
  by_cases htwo : q = 2
  · omega
  have hoddq := hqp.odd_of_ne_two htwo
  obtain ⟨i, hi⟩ := hodd
  obtain ⟨j, hj⟩ := hoddq
  have hk2 : 2 ≤ k := by
    by_contra! h
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp at hk
    · simp only [Nat.mul_one] at hk
      omega
  have := Nat.mul_le_mul_left q hk2
  omega

/-- There is an additive occurrence count for every mark, including the terminal
marks 2 and 3. The strong recursion is on the prime being expanded. -/
theorem occurrence_weights :
    ∃ W : ℕ → ℕ → ℕ,
      (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
      (∀ b, W b 2 = if b = 2 then 1 else 0) ∧
      (∀ b, W b 3 = if b = 3 then 1 else 0) ∧
      (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p+1) + if b = p then 1 else 0) := by
  classical
  let step (b p : ℕ) (prior : ∀ q, q < p → ℕ) : ℕ :=
    (if b = p then 1 else 0) + if p < 5 then 0 else
      ∑ q ∈ Finset.range p, (p+1).factorization q * (if h : q < p then prior q h else 0)
  let f (b p : ℕ) : ℕ := Nat.strongRecOn p (step b)
  let W (b n : ℕ) := n.factorization.sum (fun p k => k * f b p)
  have prime_value (b p : ℕ) (hp : p.Prime) : W b p = f b p := by
    simp [W, hp.factorization, Finsupp.sum_single_index]
  have unfoldWeight (b p : ℕ) : f b p = step b p (fun q _ => f b q) :=
    Nat.strongRecOn_eq (step b) p
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro b x y hx hy
    simp only [W, Nat.factorization_mul hx hy]
    exact Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul ..)
  · intro b
    rw [prime_value _ _ Nat.prime_two, unfoldWeight]
    simp [step]
  · intro b
    rw [prime_value _ _ Nat.prime_three, unfoldWeight]
    simp [step]
  · intro b p hp hlarge
    rw [prime_value _ _ hp, unfoldWeight]
    dsimp only [step]
    rw [if_neg (by omega : ¬ p < 5), add_comm]
    apply congrArg (fun z : ℕ => z + _)
    change _ = ∑ q ∈ (p+1).primeFactors, (p+1).factorization q * f b q
    calc
      _ = ∑ q ∈ Finset.range p, (p+1).factorization q * f b q := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [dif_pos (Finset.mem_range.mp hq)]
      _ = _ := by
        symm
        apply Finset.sum_subset (fun q hq => Finset.mem_range.mpr (child_lt hp hlarge hq))
        intro q _ hq
        have hz : (p+1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq
        simp [hz]

/-- Any additive weight can be applied to the original product identity.
Marking each simple prime once leaves its indicator after cancellation. -/
theorem account (W : ℕ → ℕ → ℕ)
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p+1) + if b = p then 1 else 0)
    {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (bal : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) (b : ℕ) :
    W b (2^a+1) + W b (3^e+1) =
      (a+1)*W b 2 + e*W b 3 + if b ∈ P then 1 else 0 := by
  classical
  have one : W b 1 = 0 := by
    have h := mult b 1 1 (by decide) (by decide)
    simp only [Nat.mul_one] at h
    omega
  have pw (x k : ℕ) (hx : x ≠ 0) : W b (x^k) = k*W b x := by
    induction k with
    | zero => simp [one]
    | succ k ih => rw [pow_succ, mult _ _ _ (pow_ne_zero _ hx) hx, ih, Nat.succ_mul]
  have prod (Q : Finset ℕ) (v : ℕ → ℕ) (hv : ∀ p ∈ Q, v p ≠ 0) :
      W b (∏ p ∈ Q, v p) = ∑ p ∈ Q, W b (v p) := by
    induction Q using Finset.induction with
    | empty => simp [one]
    | insert p Q hp ih =>
      have s := fun q (hq : q ∈ Q) => hv q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.sum_insert hp, mult _ _ _
        (hv p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr s), ih s]
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have ns : ∀ p ∈ P, p+1 ≠ 0 := by intros; omega
  have h := congrArg (W b) bal
  rw [mult _ _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr ns),
    mult _ _ _ (by positivity) (by positivity), prod _ _ ns,
    mult _ _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    mult _ _ _ (by positivity) (by positivity), prod _ _ nz, pw 2 _ (by decide),
    pw 3 _ (by decide)] at h
  have terms : (∑ p ∈ P, W b p) =
      (∑ p ∈ P, W b (p+1)) + if b ∈ P then 1 else 0 := by
    calc
      _ = ∑ p ∈ P, (W b (p+1) + if b = p then 1 else 0) :=
        Finset.sum_congr rfl (fun p hp => shift b p (hP p hp).1 (hP p hp).2)
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [terms] at h
  omega

/-- Bound the ternary exponents where the two independently expanded powers
meet both terminal counts without a repeated prime mark. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p+1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2^a+1) + W 2 (3^e+1) = a+1 →
    W 3 (2^a+1) + W 3 (3^e+1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2^a+1) + W p (3^e+1) ≤ 1) → e ≤ K

/-- With the entire expansion of the ternary input fixed, bound the binary
exponents compatible with its available prime marks and terminal counts. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p+1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2^a+1) + W 2 (3^e+1) = a+1 →
    W 3 (2^a+1) + W 3 (3^e+1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2^a+1) + W p (3^e+1) ≤ 1) → a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro bounded_ternary fixed_ternary
  obtain ⟨W, mult, two, three, shift⟩ := occurrence_weights
  obtain ⟨K, hK⟩ := bounded_ternary W mult two three shift
  choose B hB using fixed_ternary W mult two three shift
  refine ⟨(Finset.range (K+1)).sup B, ?_⟩
  intro n hn hiff large sieve₃ sieve₂
  let a := padicValNat 2 n
  let e := n.factorization 3
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hpos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn h3pf (by norm_num) simple
  have eligible : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨pr, ne2⟩ := hP p hp
    have ne3 : p ≠ 3 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp hp).2
    have lb := pr.two_le
    have ne4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ pr)
    exact ⟨pr, by omega⟩
  have identity : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p) := by
    change (2^n.factorization 2+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(n.factorization 2+1)*3^e*(∏ p ∈ P, p) at bal
    simpa only [ha, Nat.add_comm 1] using bal
  have mark := account W mult shift eligible identity
  have absent (p : ℕ) (hp : p < 5) : p ∉ P := fun h => (eligible p h).2.not_gt hp
  have twos : W 2 (2^a+1) + W 2 (3^e+1) = a+1 := by
    simpa [two, three, absent 2 (by decide)] using mark 2
  have threes : W 3 (2^a+1) + W 3 (3^e+1) = e := by
    simpa [two, three, absent 3 (by decide)] using mark 3
  have collision (p : ℕ) (_ : p.Prime) (hp : 5 ≤ p) :
      W p (2^a+1) + W p (3^e+1) ≤ 1 := by
    rw [mark, two, three]
    split_ifs <;> omega
  have he := hK e a large sieve₃ sieve₂ twos threes collision
  have hb := hB e a large sieve₃ sieve₂ twos threes collision
  exact hb.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (show e < K+1 by omega)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2
