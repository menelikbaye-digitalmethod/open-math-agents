import OMAStatements.S_oeis_a270592

/-!
# Reduction of OEIS A270592

`OMA.S_oeis_a270592.main` says: take the smallest pair of successive primes `p < q` such that `p + 1`
and `q + 1` have exactly `n` prime divisors in common. Then the gap is the primorial,
`q - p = prim n = ∏ i < n, (the i-th prime)`, and `prim n` divides both `p + 1` and `q + 1`.

What is proved here, under no hypothesis, is the elementary half of the entry:

* a prime common to `(p+1).primeFactors` and `(q+1).primeFactors` divides both `p+1` and `q+1`, hence
  the gap `q - p`; so the product of the whole intersection divides the gap
  (`prod_inter_primeFactors_dvd`);
* the product of `card S` primes is at least the product of the first `card S` primes (`prim_le_prod`),
  by induction on a bound for the elements of `S`: when `b + 1 ∈ S` the last primorial factor is at
  most `b + 1`, because `Nat.nth_lt_of_lt_count` compares the size of `S` with the number of primes
  below `b + 2` (`Nat.count_eq_card_filter_range`);
* consequently `prim n ≤ q - p` for every admissible pair (`prim_le_gap`).

So the entry's equality is the assertion that this lower bound is *attained* by the minimal pair, and
that is the open content. It is split into `H1` and `H2`:

* `H1`: the minimal pair attains the bound, `q - p ≤ prim n`. For `n ≥ 3` this says a pair of
  consecutive primes at distance exactly `prim n` occurs no later than the first pair with `n` common
  prime divisors; existence of consecutive primes at distance `prim n` is itself Polignac-type and open.
* `H2`: `prim n ∣ p + 1`, i.e. every one of the first `n` primes divides `p + 1`.

`main` then needs nothing further: the equality is `H1` against `prim_le_gap`, the second claim is `H2`,
and the third is `prim n ∣ (p + 1) + (q - p)`, where `prim n ∣ q - p` is the equality given by `H1`.
-/

namespace OMA.R_oeis_a270592_R1

open OMA.S_oeis_a270592

/-- The minimal pair attains the lower bound `prim n ≤ q - p` proved below. -/
def H1 : Prop :=
  ∀ n p q : ℕ, Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → q - p ≤ prim n

/-- For the minimal pair, every one of the first `n` primes divides `p + 1`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → prim n ∣ p + 1

/-- A prime dividing both `p + 1` and `q + 1` divides the gap `q - p`. -/
lemma inter_primeFactors_subset {p q : ℕ} (hpq : p < q) :
    (p + 1).primeFactors ∩ (q + 1).primeFactors ⊆ (q - p).primeFactors := by
  intro r hr
  have hpf := Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).1
  have hqf := Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).2
  obtain ⟨k, hk⟩ := hpf.2.1
  obtain ⟨l, hl⟩ := hqf.2.1
  have hd : r ∣ q - p := by
    refine ⟨l - k, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  exact Nat.mem_primeFactors.mpr ⟨hpf.1, hd, Nat.ne_of_gt (Nat.sub_pos_of_lt hpq)⟩

/-- The product of the common prime divisors of `p + 1` and `q + 1` divides the gap. -/
lemma prod_inter_primeFactors_dvd {p q : ℕ} (hpq : p < q) :
    ∏ x ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors, x ∣ q - p :=
  Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) (inter_primeFactors_subset hpq))
    (Nat.prod_primeFactors_dvd (q - p))

/-- The product of `card S` primes is at least the product of the first `card S` primes: if every
element of `S` is a prime at most `b`, then `prim S.card ≤ ∏ x ∈ S, x`. -/
lemma prim_le_prod_of_le : ∀ (b : ℕ) (S : Finset ℕ), (∀ x ∈ S, x ≤ b) → (∀ x ∈ S, x.Prime) →
    prim S.card ≤ ∏ x ∈ S, x := by
  intro b
  induction b with
  | zero =>
      intro S hb hp
      have hz : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have h2 : 2 ≤ x := Nat.Prime.two_le (hp x hx)
        have h0 : x ≤ 0 := hb x hx
        omega
      have h0 : prim 0 = 1 := by
        show (∏ i ∈ Finset.range 0, Nat.nth Nat.Prime i) = 1
        rw [Finset.range_zero]
        exact Finset.prod_empty
      rw [hz, Finset.card_empty, Finset.prod_empty, h0]
      try exact Nat.le_refl 1
  | succ b ih =>
      intro S hb hp
      by_cases hmem : (b + 1) ∈ S
      · -- `b + 1 ∈ S`: write `S` as `insert (b + 1) (S.erase (b + 1))`; the remaining elements are
        -- primes at most `b`, and the last factor of the primorial is at most `b + 1`
        rw [(Finset.insert_erase hmem).symm]
        have hT : (b + 1) ∉ S.erase (b + 1) := fun ht => (Finset.mem_erase.mp ht).1 rfl
        have hbT : ∀ x ∈ S.erase (b + 1), x ≤ b := by
          intro x hx
          have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
          have hne : x ≠ b + 1 := (Finset.mem_erase.mp hx).1
          have hxb : x ≤ b + 1 := hb x hxS
          omega
        have hpT : ∀ x ∈ S.erase (b + 1), x.Prime :=
          fun x hx => hp x (Finset.mem_erase.mp hx).2
        have hnth : Nat.nth Nat.Prime (S.erase (b + 1)).card ≤ b + 1 := by
          have hsub : insert (b + 1) (S.erase (b + 1)) ⊆
              Finset.filter Nat.Prime (Finset.range (b + 2)) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with e | hxT
            · subst e
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp (b + 1) hmem⟩
            · have hxS : x ∈ S := (Finset.mem_erase.mp hxT).2
              have hxb : x ≤ b + 1 := hb x hxS
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt hxb (by omega : b + 1 < b + 2)),
                  hp x (Finset.mem_erase.mp hxT).2⟩
          have hcard : (insert (b + 1) (S.erase (b + 1))).card = (S.erase (b + 1)).card + 1 :=
            Finset.card_insert_of_notMem hT
          have hcount : (S.erase (b + 1)).card + 1 ≤ Nat.count Nat.Prime (b + 2) := by
            rw [← hcard]
            simpa [Nat.count_eq_card_filter_range] using Finset.card_le_card hsub
          have hlt : Nat.nth Nat.Prime (S.erase (b + 1)).card < b + 2 :=
            Nat.nth_lt_of_lt_count (by omega :
              (S.erase (b + 1)).card < Nat.count Nat.Prime (b + 2))
          omega
        have hprod : prim ((S.erase (b + 1)).card + 1) =
            prim (S.erase (b + 1)).card * Nat.nth Nat.Prime (S.erase (b + 1)).card := by
          show (∏ i ∈ Finset.range ((S.erase (b + 1)).card + 1), Nat.nth Nat.Prime i) =
              (∏ i ∈ Finset.range (S.erase (b + 1)).card, Nat.nth Nat.Prime i) *
                Nat.nth Nat.Prime (S.erase (b + 1)).card
          rw [Finset.prod_range_succ (Nat.nth Nat.Prime)]
        calc prim (insert (b + 1) (S.erase (b + 1))).card
            = prim ((S.erase (b + 1)).card + 1) := by rw [Finset.card_insert_of_notMem hT]
          _ = prim (S.erase (b + 1)).card * Nat.nth Nat.Prime (S.erase (b + 1)).card := hprod
          _ ≤ (∏ x ∈ S.erase (b + 1), x) * Nat.nth Nat.Prime (S.erase (b + 1)).card :=
              Nat.mul_le_mul_right _ (ih (S.erase (b + 1)) hbT hpT)
          _ ≤ (∏ x ∈ S.erase (b + 1), x) * (b + 1) := Nat.mul_le_mul_left _ hnth
          _ = ∏ x ∈ insert (b + 1) (S.erase (b + 1)), x := by
            rw [Finset.prod_insert hT, Nat.mul_comm]
      · -- `b + 1 ∉ S`, so every element of `S` is at most `b`
        refine ih S (fun x hx => ?_) hp
        have hxb : x ≤ b + 1 := hb x hx
        have hx1 : x ≠ b + 1 := fun e => hmem (e ▸ hx)
        omega

/-- The product of the first `S.card` primes is at most the product of the primes of `S`. -/
lemma prim_le_prod {S : Finset ℕ} (hp : ∀ x ∈ S, x.Prime) : prim S.card ≤ ∏ x ∈ S, x :=
  prim_le_prod_of_le (S.sup id) S (fun x hx => Finset.le_sup (f := id) hx) hp

/-- The elementary half of the entry: `prim n ≤ q - p` for every admissible pair of successive primes. -/
lemma prim_le_gap {n p q : ℕ} (hg : Good n p q) (hpq : p < q) : prim n ≤ q - p := by
  have hcard : ((p + 1).primeFactors ∩ (q + 1).primeFactors).card = n := hg.2
  have hprime : ∀ x ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors, x.Prime :=
    fun x hx => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hx).1
  have hge : prim n ≤ ∏ x ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors, x := by
    rw [← hcard]
    exact prim_le_prod hprime
  exact Nat.le_trans hge
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hpq) (prod_inter_primeFactors_dvd hpq))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270592.main := by
  intro h1 h2 n p q hg hmin
  have hsucc : p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime := hg.1
  obtain ⟨_hp, _hq, hpq, _hsucc⟩ := hsucc
  have heq : q - p = prim n := Nat.le_antisymm (h1 n p q hg hmin) (prim_le_gap hg hpq)
  refine ⟨heq, h2 n p q hg hmin, ?_⟩
  have hdp : prim n ∣ q - p := by
    refine ⟨1, ?_⟩
    rw [Nat.mul_one, heq]
  have hsum : (p + 1) + (q - p) = q + 1 := by omega
  rw [← hsum]
  exact Nat.dvd_add (h2 n p q hg hmin) hdp

end OMA.R_oeis_a270592_R1
