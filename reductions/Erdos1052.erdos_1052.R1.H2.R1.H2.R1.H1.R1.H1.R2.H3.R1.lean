import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-!
For a prime p supplying 223 linearly, the progression uᵢ = 2ⁱ(p−1)+1
encounters a multiple of 223 at i = 36. Track its initial run of prime divisors
of odd exponent. At the final prime a binary source constrains the valuation
of the binary exponent. A nonlinear odd-prime source is repeated, with a
nontrivial order dividing its exponent. A linear source has multiplier 8, 32,
or at least 38. In both small-multiplier cases a further odd source is forced.

The unitary-product and saturation arguments use the ancestor reductions by
@adammcarter and @Pixelstorm44. The binary order lemma is from @Rickxscz,
crediting @manolosake and @MechaNuggan. The prime-chain method is related to
S. W. Graham, “Unitary perfect numbers with squarefree odd part” (1989).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ∀ p j : ℕ, 223 ∣ p+1 → 936599 ≤ p → ¬223 ∣ n.factorization p → j ≤ 35 →
    (∀ i ≤ j, let u := 2^i*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u)) →
    (¬ (let u := 2^(j+1)*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u))) →
    let r := 2^j*(p-1)+1;
    r ∣ 2^padicValNat 2 n+1 →
    padicValNat 2 (padicValNat 2 n)+2 ≤ j + padicValNat 2 (p-1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ∀ p j : ℕ, 223 ∣ p+1 → 936599 ≤ p → ¬223 ∣ n.factorization p → j ≤ 35 →
    (∀ i ≤ j, let u := 2^i*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u)) →
    (¬ (let u := 2^(j+1)*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u))) →
    let r := 2^j*(p-1)+1;
    ¬r ∣ 2^padicValNat 2 n+1 → ∀ q ∈ S, r ∣ q^n.factorization q+1 → ¬r ∣ q+1 →
    1 < orderOf ((q : ZMod r)^2) → orderOf ((q : ZMod r)^2) ∣ n.factorization q → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ∀ p j : ℕ, 223 ∣ p+1 → 936599 ≤ p → ¬223 ∣ n.factorization p → j ≤ 35 →
    (∀ i ≤ j, let u := 2^i*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u)) →
    (¬ (let u := 2^(j+1)*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u))) →
    let r := 2^j*(p-1)+1;
    ¬r ∣ 2^padicValNat 2 n+1 → ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    (q+1 = 8*r ∨ q+1 = 32*r) →
    (∃ s ∈ n.primeFactors, s ≠ 2 ∧ Odd (n.factorization s) ∧ q ∣ s^n.factorization s+1) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ∀ p j : ℕ, 223 ∣ p+1 → 936599 ≤ p → ¬223 ∣ n.factorization p → j ≤ 35 →
    (∀ i ≤ j, let u := 2^i*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u)) →
    (¬ (let u := 2^(j+1)*(p-1)+1; u ∈ n.primeFactors ∧ Odd (n.factorization u))) →
    let r := 2^j*(p-1)+1;
    ¬r ∣ 2^padicValNat 2 n+1 → ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    r ∣ q+1 → 38*r ≤ q+1 → padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The first missing odd-exponent prime in the progression occurs by index 36. -/
private theorem last_prime {n p : ℕ} (hp : 936599 ≤ p) (hd : 223 ∣ p+1)
    (pm : p ∈ n.primeFactors) (odd : Odd (n.factorization p)) :
    ∃ j ≤ 35, (∀ i ≤ j, let u := 2^i*(p-1)+1;
                          u ∈ n.primeFactors ∧ Odd (n.factorization u)) ∧
      ¬ (let u := 2^(j+1)*(p-1)+1;
         u ∈ n.primeFactors ∧ Odd (n.factorization u)) := by
  classical
  let good := fun i : ℕ => let u := 2^i*(p-1)+1;
                           u ∈ n.primeFactors ∧ Odd (n.factorization u)
  have first : good 0 := by simpa [good, Nat.sub_add_cancel (show 1 ≤ p by omega)] using And.intro pm odd
  have last : ¬ good 36 := by
    intro h
    have prime := Nat.prime_of_mem_primeFactors h.1
    change Nat.Prime (2^36*(p-1)+1) at prime
    rw [show (2:ℕ)^36 = 68719476736 by decide] at prime
    have dv : 223 ∣ 68719476736*(p-1)+1 := by omega
    have := (Nat.dvd_prime prime).mp dv
    omega
  have bad : ∃ i, ¬good i := ⟨36,last⟩
  have stop := Nat.find_spec bad
  have index := Nat.find_min' bad last
  cases hk : Nat.find bad with
  | zero => rw [hk] at stop; exact (stop first).elim
  | succ j =>
    rw [hk] at stop index
    refine ⟨j,by omega,?_,stop⟩
    intro i hi
    exact not_not.mp (Nat.find_min bad (m := i) (by omega))

/-- A component different from a known source cannot contribute a second copy of a simple prime. -/
private theorem exclude_second_source {n q b c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (bm : b ∈ n.primeFactors) (he : n.factorization b = 1)
    (hne : q ≠ b) (cp : c.Prime) (c2 : c ≠ 2) (cs : ¬c^2 ∣ n) (cb : c ∣ b+1) :
    ¬c ∣ q^n.factorization q+1 := by
  intro dvd
  have sub : ({q,b} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro qm bm
  have both := Finset.prod_dvd_prod_of_subset ({q,b} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne,he,pow_one,prod_eq_two_mul hn] at both
  have twice : c^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using dvd : c ∣ 1+q^n.factorization q)
      (by simpa [Nat.add_comm] using cb : c ∣ 1+b)).trans both
  exact cs ((((Nat.coprime_primes cp Nat.prime_two).mpr c2).pow_left 2).dvd_of_dvd_mul_left twice)

private theorem nonlinear_order {r q e : ℕ} (rp : r.Prime) (rlarge : 2 < r)
    (ep : 0 < e) (hd : r ∣ q^e+1) (hn : ¬r ∣ q+1) :
    1 < orderOf ((q : ZMod r)^2) ∧ orderOf ((q : ZMod r)^2) ∣ e := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (2 < r) := ⟨rlarge⟩
  have val := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at val
  have neg := eq_neg_of_add_eq_zero_left val
  have sq : ((q : ZMod r)^2)^e = 1 := by
    rw [← pow_mul, mul_comm 2 e, pow_mul, neg]
    norm_num
  have div := orderOf_dvd_of_pow_eq_one sq
  refine ⟨?_, div⟩
  have pos := Nat.pos_of_dvd_of_pos div ep
  by_contra! small
  have one : orderOf ((q : ZMod r)^2) = 1 := by omega
  rcases sq_eq_one_iff.mp (orderOf_eq_one_iff.mp one) with h | h
  · rw [h,one_pow] at neg
    exact ZMod.neg_one_ne_one neg.symm
  · apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h]; ring

private theorem odd_of_linear {r q e : ℕ} (rlarge : 2 < r) (hd : r ∣ q^e+1)
    (linear : r ∣ q+1) : Odd e := by
  let : Fact (2 < r) := ⟨rlarge⟩
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have b := (ZMod.natCast_eq_zero_iff _ _).mpr linear
  push_cast at a b
  have h := eq_neg_of_add_eq_zero_left a
  rw [eq_neg_of_add_eq_zero_left b] at h
  rcases Nat.even_or_odd e with he | he
  · rw [he.neg_one_pow] at h
    exact (ZMod.neg_one_ne_one h.symm).elim
  · exact he

/-- Once the next doubling term is missing, the coefficient is 8, 32, or at least 38. -/
private theorem jump_size {r q : ℕ} (r3 : r % 3 = 1)
    (qodd : Odd q) (q3 : q % 3 = 1) (hd : r ∣ q+1) (skip : q+1 ≠ 2*r)
    (bad5 : ¬5 ∣ q+1) (bad7 : ¬7 ∣ q+1) (bad13 : ¬13 ∣ q+1) (ro : Odd r) :
    q+1 = 8*r ∨ q+1 = 32*r ∨ 38*r ≤ q+1 := by
  obtain ⟨k,hk⟩ := hd
  have oddQ := Nat.odd_iff.mp qodd
  have oddR := Nat.odd_iff.mp ro
  have k2 : k % 2 = 0 := by
    have hmod := congrArg (fun t : ℕ => t % 2) hk
    change (q+1)%2 = (r*k)%2 at hmod
    rw [Nat.mul_mod,oddR] at hmod
    simp at hmod
    omega
  have k3 : k % 3 = 2 := by
    have hmod := congrArg (fun t : ℕ => t % 3) hk
    change (q+1)%3 = (r*k)%3 at hmod
    rw [Nat.mul_mod,r3] at hmod
    simp at hmod
    omega
  have no {d : ℕ} (h : ¬d ∣ q+1) : ¬d ∣ k := fun e => h (e.trans (hk ▸ dvd_mul_left k r))
  have h5 := no bad5
  have h7 := no bad7
  have h13 := no bad13
  have ne : k ≠ 2 := fun h => skip (by rw [hk,h,mul_comm])
  have cases : k = 8 ∨ k = 32 ∨ 38 ≤ k := by
    by_cases tail : 38 ≤ k
    · exact Or.inr (Or.inr tail)
    have table : ∀ t : Fin 38, t.val % 2 = 0 → t.val % 3 = 2 → t.val ≠ 2 →
        ¬5 ∣ t.val → ¬7 ∣ t.val → ¬13 ∣ t.val → t.val = 8 ∨ t.val = 32 := by decide
    exact (table ⟨k, by omega⟩ k2 k3 ne h5 h7 h13).imp_right Or.inl
  rw [hk, Nat.mul_comm r k]
  rcases cases with h|h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (Nat.mul_le_mul_right r h))

-- The strengthened order bound is from @Rickxscz, Erdos1052 R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.
private theorem neg_one_ne_one_zmod {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro heq
  have h2z : ((2 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) = 0 := by linear_combination -heq
    exact_mod_cast this
  have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp h2z)
  omega

private theorem two_pow_add_two_dvd_pred {t a q : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hda : 2 ^ t ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : 2 ^ (t + 2) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  have hqgt2 : 2 < q := by
    have := hq.two_le
    omega
  have hf : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, rfl⟩ := hda
  have hneg : (2 : ZMod q) ^ (2 ^ t * m) = -1 := by
    have h0 : ((2 ^ (2 ^ t * m) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx : ((2 : ZMod q) ^ m) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm]
    exact hneg
  have hord1 : orderOf ((2 : ZMod q) ^ m) = 2 ^ (t + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := t)
      (by rw [hx]; exact neg_one_ne_one_zmod hqgt2)
      (by rw [pow_succ, pow_mul, hx]; norm_num)
  have hx0 : (2 : ZMod q) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hd1 : 2 ^ (t + 1) ∣ q - 1 := hord1 ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have h8 : 8 ∣ q - 1 := (pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)).trans hd1
  have hq8 : q % 8 = 1 := by
    obtain ⟨k, hk⟩ := h8
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hr2 : r ^ 2 = (2 : ZMod q) := by
    rw [sq]
    exact hr.symm
  have hy : (r ^ m) ^ (2 ^ (t + 1)) = -1 := by
    calc (r ^ m) ^ (2 ^ (t + 1))
        = r ^ (m * (2 * 2 ^ t)) := by rw [← pow_mul, pow_succ, mul_comm (2 ^ t) 2]
      _ = (r ^ 2) ^ (m * 2 ^ t) := by rw [← pow_mul]; congr 1; ring
      _ = ((2 : ZMod q) ^ m) ^ (2 ^ t) := by rw [hr2, ← pow_mul]
      _ = -1 := hx
  have hord2 : orderOf (r ^ m) = 2 ^ (t + 2) :=
    orderOf_eq_prime_pow (p := 2) (n := t + 1)
      (by rw [hy]; exact neg_one_ne_one_zmod hqgt2)
      (by rw [pow_succ, pow_mul, hy]; norm_num)
  have hy0 : r ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hy
    exact one_ne_zero (neg_eq_zero.mp hy.symm)
  exact hord2 ▸ ZMod.orderOf_dvd_card_sub_one hy0



private theorem source_of_prime {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rm : r ∈ n.primeFactors) : ∃ q ∈ n.primeFactors, r ∣ q^n.factorization q+1 := by
  have dv : r ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors rm).mul_left _
  obtain ⟨q,qm,dq⟩ := ((Nat.prime_of_mem_primeFactors rm).prime.dvd_finsetProd_iff _).mp dv
  exact ⟨q,qm,by simpa only [add_comm 1] using dq⟩

set_option maxRecDepth 2500 in
/-- The primes 3, 5 and 7 already occur in the components at 5, 19 and 223.
The small-prime restriction also excludes 13 from every component. -/
private theorem forbidden_factors {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ∀ c : ℕ, c.Prime → c ≠ 2 → c < 2100 → ¬c^2 ∣ n)
    (lo : ∀ c : ℕ, c.Prime → c ∣ n → c < 152 → c=2 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=31)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n)
    (qm : q ∈ n.primeFactors) (ql : 223 < q) (odd : Odd (n.factorization q)) :
    q % 3 = 1 ∧ ¬5 ∣ q+1 ∧ ¬7 ∣ q+1 ∧ ¬13 ∣ q+1 := by
  have nz := hn.2.ne'
  have shift : q+1 ∣ q^n.factorization q+1 := by simpa using odd.nat_add_dvd_pow_add_pow q 1
  have exclude {c b : ℕ} (cp : c.Prime) (c2 : c ≠ 2) (cl : c < 2100)
      (bp : b.Prime) (b2 : b ≠ 2) (bl : b < 2100) (bd : b ∣ n) (qb : q ≠ b)
      (cb : c ∣ b+1) : ¬c ∣ q+1 := by
    have s := small b bp b2 bl
    rw [bp.pow_dvd_iff_le_factorization nz] at s
    have pos := bp.factorization_pos_of_dvd nz bd
    have one : n.factorization b = 1 := by omega
    exact fun d => exclude_second_source hn qm (Nat.mem_primeFactors.mpr ⟨bp,bd,nz⟩)
      one qb cp c2 (small c cp c2 cl) cb (d.trans shift)
  have not3 := exclude (c:=3) (b:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) d5 (by omega) (by decide)
  have q3 : ¬3 ∣ q := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors qm)).mp h
    omega
  refine ⟨by omega,?_,?_,?_⟩
  · exact exclude (b:=19) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d19 (by omega) (by decide)
  · exact exclude (b:=223) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d223 (by omega) (by decide)
  · intro h
    have divides := Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) qm
    rw [prod_eq_two_mul hn,add_comm 1] at divides
    have inN := (show Nat.Coprime 13 2 by decide).dvd_of_dvd_mul_left ((h.trans shift).trans divides)
    have := lo 13 (by decide) inN (by decide)
    omega

/-- A prime which is 3 modulo 4 has an odd-exponent odd source when the binary exponent is even. -/
private theorem source_mod_four {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (q4 : q%4=3) (a16 : 16 ∣ padicValNat 2 n) :
    ∃ s ∈ n.primeFactors, s ≠ 2 ∧ Odd (n.factorization s) ∧ q ∣ s^n.factorization s+1 := by
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors qm⟩
  obtain ⟨s,sm,sd⟩ := source_of_prime hn qm
  have odd : Odd (n.factorization s) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u,hu⟩
    have val := (ZMod.natCast_eq_zero_iff _ _).mpr sd
    push_cast at val
    have neg := eq_neg_of_add_eq_zero_left val
    have sq : ((s : ZMod q)^u)^2 = -1 := by
      simpa only [← pow_mul,Nat.mul_two,←hu] using neg
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq q4
  refine ⟨s,sm,?_,odd,sd⟩
  rintro rfl
  rw [Nat.factorization_def _ Nat.prime_two] at odd
  obtain ⟨k,hk⟩ := odd
  omega


set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2.H3 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn hns S hS ha hb h4 d3 d5 d7 d19 residue h16 h64 d31 hlo d223 supplier
  obtain ⟨p,⟨pm,_,pe,ec⟩,linear,pl⟩ := supplier
  by_cases zero : padicValNat 2 n = 0
  · simp [zero]
  obtain ⟨j,jle,chain,stop⟩ := last_prime pl linear pm pe
  let r := 2^j*(p-1)+1
  obtain ⟨rm,re⟩ := chain j le_rfl
  change r ∈ n.primeFactors at rm
  change Odd (n.factorization r) at re
  have rp := Nat.prime_of_mem_primeFactors rm
  have rl : p ≤ r := by
    have size := Nat.le_mul_of_pos_left (p-1) (show 0 < (2:ℕ)^j by positivity)
    dsimp [r]
    omega
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,ha z hz⟩) hb
  have small : ∀ c : ℕ, c.Prime → c ≠ 2 → c < 2100 → ¬c^2 ∣ n := fun c cp c2 cl sq =>
    (Nat.not_le_of_gt cl) (floor c ((hS c).mpr ⟨cp,c2,sq⟩))
  have notSmall {q : ℕ} (qm : q∈n.primeFactors) (ql : 223 < q) (he : Odd (n.factorization q)) :=
    forbidden_factors hn small hlo d5 d19 d223 qm ql he
  have bin := hA n hn hns S hS ha hb h4 d3 d5 d7 d19 residue h16 h64 d31 hlo d223
    p j linear pl ec jle chain stop
  have rep := hB n hn hns S hS ha hb h4 d3 d5 d7 d19 residue h16 h64 d31 hlo d223
    p j linear pl ec jle chain stop
  have fast := hC n hn hns S hS ha hb h4 d3 d5 d7 d19 residue h16 h64 d31 hlo d223
    p j linear pl ec jle chain stop
  have far := hD n hn hns S hS ha hb h4 d3 d5 d7 d19 residue h16 h64 d31 hlo d223
    p j linear pl ec jle chain stop
  by_cases binary : r ∣ 2^padicValNat 2 n+1
  · let t := padicValNat 2 (padicValNat 2 n)
    have ht : 4 ≤ t := (padicValNat_dvd_iff_le zero).mp h16
    have hd := two_pow_add_two_dvd_pred (t:=t) (by omega) (Nat.one_le_iff_ne_zero.mpr zero)
      pow_padicValNat_dvd rp binary
    have rd : r-1 = 2^j*(p-1) := by simp [r]
    rw [rd] at hd
    have pred : p-1 ≠ 0 := by omega
    have bound := (padicValNat_dvd_iff_le (mul_ne_zero (pow_ne_zero j (by decide : (2:ℕ) ≠ 0)) pred)).mp hd
    rw [padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow] at bound
    have := bin binary bound
    omega
  obtain ⟨q,qm,qd⟩ := source_of_prime hn rm
  have qp := Nat.prime_of_mem_primeFactors qm
  have q2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def _ Nat.prime_two] at qd
    exact binary qd
  by_cases lin : r ∣ q+1
  · have qodd := odd_of_linear (by omega : 2 < r) qd lin
    have reach := Nat.le_of_dvd (Nat.succ_pos q) lin
    obtain ⟨q3,no5,no7,no13⟩ := notSmall qm (by omega) qodd
    have r3 := (notSmall rm (by omega) re).1
    have skip : q+1 ≠ 2*r := by
      intro h
      have next : 2^(j+1)*(p-1)+1 = q := by
        dsimp [r] at h
        rw [pow_succ]
        nlinarith
      apply stop
      simpa only [next] using And.intro qm qodd
    have sizes := jump_size r3 (qp.odd_of_ne_two q2) q3 lin skip no5 no7 no13
      (rp.odd_of_ne_two (by omega))
    rcases sizes with eight | thirtyTwo | growth
    · have more := source_mod_four hn qm (by omega : q%4=3) h16
      have := fast binary q qm qodd (Or.inl eight) more
      omega
    · have more := source_mod_four hn qm (by omega : q%4=3) h16
      have := fast binary q qm qodd (Or.inr thirtyTwo) more
      omega
    · have := far binary q qm qodd lin growth
      omega
  · have pos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    have high : 2 ≤ n.factorization q := by
      by_contra! low
      have one : n.factorization q = 1 := by omega
      exact lin (by simpa [one] using qd)
    have qs := (hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩
    obtain ⟨ord,oe⟩ := nonlinear_order rp (by omega) pos qd lin
    have := rep binary q qs qd lin ord oe
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1
