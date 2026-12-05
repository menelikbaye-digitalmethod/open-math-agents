import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H2
-- Credit: @yuka30240

/-!
# Supplied primes for a fixed odd prime-power core

Draw an edge from `r` to `p` when `p` divides `r + 1`. The product identity gives
at most one incoming edge at every simple prime. Remove the small vertices and those
outside the residue class 1 modulo 3. Their number is bounded in terms of `c`, as
is the number of remaining vertices whose shift contains the prime dividing `c`.

Away from these exceptions, a leaf is a Mersenne prime. A vertex with a single
child satisfies `r + 1 = 2 ^ (2 * j + 1) * p`. A degree count bounds the number of
branch points by the number of leaves. Charging the remaining paths to their
endpoints reduces the cardinality bound to a Mersenne count and a path-length bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R2

open Finset

/-- Each odd prime has the valuation available in the fixed core and at most one copy in `S`. -/
private theorem odd_prime_budget {S : Finset ℕ} {c k : ℕ} (hc : c ≠ 0)
    (primes : ∀ q ∈ S, q.Prime)
    (balance : (∏ r ∈ S, (r + 1)) ∣ 2 ^ k * c * ∏ r ∈ S, r)
    {p : ℕ} (hp2 : p ≠ 2) :
    ∑ r ∈ S, (r + 1).factorization p ≤ c.factorization p + (if p ∈ S then 1 else 0) := by
  classical
  have hprod := prod_ne_zero_iff.mpr fun q hq => (primes q hq).ne_zero
  have hshift (r : ℕ) (_ : r ∈ S) : r + 1 ≠ 0 := by omega
  have hpow : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
  have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hshift)
    (mul_ne_zero (mul_ne_zero hpow hc) hprod)).mpr balance p
  rw [Nat.factorization_prod hshift, Finsupp.finsetSum_apply, Nat.factorization_mul (mul_ne_zero hpow hc) hprod,
    Finsupp.add_apply, Nat.factorization_mul hpow hc, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add,
    Nat.factorization_prod (fun q hq => (primes q hq).ne_zero), Finsupp.finsetSum_apply] at h
  simpa only [sum_congr rfl (fun q hq => (show q.factorization p = (if q = p then 1 else 0) by
    rw [(primes q hq).factorization, Finsupp.single_apply])),
    sum_ite_eq'] using h

private theorem suppliers_le (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (S.filter (fun r => p ∣ r + 1)).card ≤ ∑ r ∈ S, (r + 1).factorization p := by
  rw [card_filter]
  refine sum_le_sum fun r _ => ?_
  split_ifs with h
  · exact (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp h
  · exact Nat.zero_le _

private theorem child_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hd : p ∣ r + 1) : p < r := by
  have ple := Nat.le_of_dvd (Nat.succ_pos r) hd
  have po := hp.eq_two_or_odd.resolve_left hp2
  have ro := hr.eq_two_or_odd.resolve_left hr2
  by_contra! h
  have same : p = r := by omega
  subst r
  have divOne : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
  exact hp.not_dvd_one divOne

private theorem binary_shift {m : ℕ} (hm : m ≠ 0) (hd : 2 ∣ m)
    (onlyTwo : ∀ p ∈ m.primeFactors, p = 2) : m = 2 ^ m.factorization 2 := by
  have factors : m.primeFactors = {2} := by
    ext p
    constructor
    · exact fun hp => mem_singleton.mpr (onlyTwo p hp)
    · intro h
      rw [mem_singleton.mp h]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm⟩
  simpa only [factors, prod_singleton] using Nat.prod_primeFactors_pow_factorization hm

private theorem binary_times_prime {m p : ℕ} (hm : m ≠ 0) (hd : 2 ∣ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m) (single : m.factorization p ≤ 1)
    (support : ∀ q ∈ m.primeFactors, q ≠ 2 → q = p) : m = 2 ^ m.factorization 2 * p := by
  have factors : m.primeFactors = insert 2 {p} := by
    ext q
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hq
      exact or_iff_not_imp_left.mpr (support q hq)
    · rintro (rfl | rfl)
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
  have pos := (hp.dvd_iff_one_le_factorization hm).mp hpm
  have one : m.factorization p = 1 := by omega
  have diff : (2 : ℕ) ∉ ({p} : Finset ℕ) := by simpa [eq_comm] using hp2
  simpa only [factors, prod_insert diff, prod_singleton, one, pow_one]
    using Nat.prod_primeFactors_pow_factorization hm

private theorem odd_shift_exponent {r s k : ℕ} (hr : r % 3 = 1) (hs : s % 3 = 1)
    (h : r + 1 = 2 ^ k * s) : ∃ j : ℕ, r + 1 = 2 ^ (2 * j + 1) * s := by
  refine ⟨k / 2, ?_⟩
  have ko : k % 2 = 1 := by
    by_contra! bad
    have even : k = 2 * (k / 2) := by omega
    have modpow : 2 ^ k % 3 = 1 := by
      conv_lhs => rw [even, pow_mul]
      norm_num [Nat.pow_mod]
    have : (r + 1) % 3 = 1 := by rw [h, Nat.mul_mod, modpow, hs]
    omega
  rw [← show k = 2 * (k / 2) + 1 by omega, h]

/-- Distinct parents can be charged to distinct children, even when a parent has several choices. -/
private theorem count_parents {A B : Finset ℕ} {R : ℕ → ℕ → Prop}
    (child : ∀ x ∈ A, ∃ y ∈ B, R x y)
    (unique : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ B, R x y → R z y → x = z) : A.card ≤ B.card := by
  classical
  let f (x : ℕ) := if h : ∃ y ∈ B, R x y then h.choose else 0
  have spec (x : ℕ) (hx : x ∈ A) : f x ∈ B ∧ R x (f x) := by
    simpa only [f, dif_pos (child x hx)] using (child x hx).choose_spec
  apply card_le_card_of_injOn f (fun x hx => (spec x hx).1)
  intro x hx z hz eq
  exact unique x hx z hz (f z) (spec z hz).1 (eq ▸ (spec x hx).2) (spec z hz).2

/-- The excess at vertices with two or more children is paid for by vertices with none. -/
private theorem branching_le_leaves (V : Finset ℕ) (kids : ℕ → Finset ℕ)
    (inside : ∀ x ∈ V, kids x ⊆ V)
    (disjoint : ∀ x ∈ V, ∀ z ∈ V, x ≠ z → Disjoint (kids x) (kids z)) :
    (V.filter (fun x => 2 ≤ (kids x).card)).card ≤ (V.filter (fun x => (kids x).card = 0)).card := by
  classical
  have edges : ∑ x ∈ V, (kids x).card ≤ V.card := by
    rw [← card_biUnion (fun x hx z hz h => disjoint x hx z hz h)]
    exact card_le_card (biUnion_subset.mpr inside)
  rw [card_filter, card_filter]
  have count : (∑ x ∈ V, (if 2 ≤ (kids x).card then 1 else 0)) + V.card ≤
      (∑ x ∈ V, (kids x).card) + ∑ x ∈ V, (if (kids x).card = 0 then 1 else 0) := by
    conv_lhs => rhs; rw [show V.card = ∑ _x ∈ V, (1 : ℕ) by simp]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    split_ifs <;> omega
  omega

/-- With unique parents, bounded path length times the number of possible endpoints bounds all vertices. -/
private theorem count_by_endpoints (V E : Finset ℕ) (R : ℕ → ℕ → Prop) (H : ℕ)
    (next : ∀ x ∈ V, x ∉ E → ∃ y ∈ V, R x y)
    (unique : ∀ x ∈ V, ∀ z ∈ V, ∀ y ∈ V, R x y → R z y → x = z)
    (height : ∀ l : List ℕ, (∀ x ∈ l, x ∈ V) → l.IsChain (fun y x => R x y) → l.length ≤ H) :
    V.card ≤ H * E.card := by
  classical
  let layer (n : ℕ) := V.filter fun x => ∃ l : List ℕ,
    l.length = n ∧ (∀ z ∈ l, z ∈ V) ∧ (x :: l).IsChain (fun y p => R p y)
  have zero : layer 0 = V := by
    apply filter_true_of_mem
    exact fun x _ => ⟨[], rfl, by simp, .singleton x⟩
  have step (n : ℕ) : (layer n).card ≤ E.card + (layer (n + 1)).card := by
    have within (x : ℕ) (hx : x ∈ layer n \ E) : x ∈ V := (mem_filter.mp (mem_sdiff.mp hx).1).1
    have inj : (layer n \ E).card ≤ (layer (n + 1)).card := by
      apply count_parents (R := R)
      · intro x hx
        obtain ⟨hxL, hxE⟩ := mem_sdiff.mp hx
        obtain ⟨hxV, l, hl, inside, chain⟩ := mem_filter.mp hxL
        obtain ⟨y, hy, edge⟩ := next x hxV hxE
        exact ⟨y, mem_filter.mpr ⟨hy, x :: l, by simp [hl], List.forall_mem_cons.mpr ⟨hxV,inside⟩,
          List.isChain_cons_cons.mpr ⟨edge,chain⟩⟩, edge⟩
      · intro x hx z hz y hy
        exact unique x (within x hx) z (within z hz) y (mem_filter.mp hy).1
    have cover : layer n ⊆ E ∪ (layer n \ E) := by
      intro x hx
      by_cases h : x ∈ E
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left inj _))
  have iterate (n : ℕ) : V.card ≤ n * E.card + (layer n).card := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      have hs := step n
      rw [Nat.succ_mul]
      omega
  have empty : layer H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxV, l, hl, inside, chain⟩ := mem_filter.mp hx
    have := height (x::l) (List.forall_mem_cons.mpr ⟨hxV,inside⟩) chain
    simp [hl] at this
  simpa [empty] using iterate H

/-- Outside `X`, every odd prime divisor of a shift stays in `V` and occurs just once.
A vertex with no child is then Mersenne. A vertex with one child gives an odd exponent
in the binary shift, since the two endpoints are both 1 modulo 3. -/
private theorem count_clean_vertices {V X : Finset ℕ} {W H : ℕ}
    (primes : ∀ r ∈ V, r.Prime ∧ r ≠ 2) (res : ∀ r ∈ V, r % 3 = 1)
    (inside : ∀ r ∈ V, r ∉ X → ∀ p ∈ (r + 1).primeFactors, p ≠ 2 → p ∈ V)
    (single : ∀ r ∈ V, ∀ p ∈ V, (r + 1).factorization p ≤ 1)
    (unique : ∀ x ∈ V, ∀ z ∈ V, ∀ p ∈ V, p ∣ x + 1 → p ∣ z + 1 → x = z)
    (mersenne : (V.filter (fun r => r + 1 = 2 ^ (r + 1).factorization 2)).card ≤ W)
    (height : ∀ l : List ℕ, (∀ x ∈ l, x ∈ V) →
      l.IsChain (fun p r => ∃ j : ℕ, r + 1 = 2 ^ (2 * j + 1) * p) → l.length ≤ H) :
    V.card ≤ H * (2 * W + 3 * X.card) := by
  classical
  let kids (r : ℕ) := V.filter fun p => p ∣ r + 1
  let leaves := V.filter fun r => (kids r).card = 0
  let forks := V.filter fun r => 2 ≤ (kids r).card
  have evenShift (r : ℕ) (hr : r ∈ V) : 2 ∣ r + 1 := by
    have := (primes r hr).1.eq_two_or_odd.resolve_left (primes r hr).2
    omega
  have leafCover : leaves ⊆ (V.filter fun r => r + 1 = 2 ^ (r + 1).factorization 2) ∪ X := by
    intro r hr
    obtain ⟨hrV, card⟩ := mem_filter.mp hr
    by_cases exc : r ∈ X
    · exact mem_union_right _ exc
    apply mem_union_left _ (mem_filter.mpr ⟨hrV, ?_⟩)
    apply binary_shift (Nat.succ_ne_zero r) (evenShift r hrV)
    intro p hp
    by_contra h2
    have hk : p ∈ kids r := mem_filter.mpr ⟨inside r hrV exc p hp h2, Nat.dvd_of_mem_primeFactors hp⟩
    have := card_pos.mpr ⟨p,hk⟩
    omega
  have leafCount : leaves.card ≤ W + X.card :=
    (card_le_card leafCover).trans ((card_union_le ..).trans (Nat.add_le_add_right mersenne _))
  have forkCount : forks.card ≤ leaves.card := by
    apply branching_le_leaves V kids (fun _ _ => filter_subset ..)
    intro x hx z hz diff
    apply disjoint_left.mpr
    intro p hpx hpz
    obtain ⟨hp,hd⟩ := mem_filter.mp hpx
    exact diff (unique x hx z hz p hp hd (mem_filter.mp hpz).2)
  let E := (leaves ∪ forks) ∪ X
  have endpointCount : E.card ≤ 2 * W + 3 * X.card := by
    have h₁ := card_union_le leaves forks
    have h₂ := card_union_le (leaves ∪ forks) X
    dsimp only [E]
    omega
  apply le_trans (count_by_endpoints V E (fun r p => ∃ j : ℕ, r + 1 = 2 ^ (2 * j + 1) * p) H ?_ ?_ height)
    (Nat.mul_le_mul_left _ endpointCount)
  · intro r hr hn
    have exc : r ∉ X := fun h => hn (mem_union_right _ h)
    have notLeaf : r ∉ leaves := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have notFork : r ∉ forks := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have nz : (kids r).card ≠ 0 := fun h => notLeaf (mem_filter.mpr ⟨hr,h⟩)
    have lt : ¬ 2 ≤ (kids r).card := fun h => notFork (mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨p,only⟩ := card_eq_one.mp (show (kids r).card = 1 by omega)
    have member : p ∈ kids r := by simp [only]
    obtain ⟨hp,hd⟩ := mem_filter.mp member
    have shape := binary_times_prime (Nat.succ_ne_zero r) (evenShift r hr) (primes p hp).1
      (primes p hp).2 hd (single r hr p hp) (by
        intro t ht ht2
        have tk : t ∈ kids r := mem_filter.mpr ⟨inside r hr exc t ht ht2, Nat.dvd_of_mem_primeFactors ht⟩
        exact mem_singleton.mp (only ▸ tk))
    exact ⟨p,hp,odd_shift_exponent (res r hr) (res p hp) shape⟩
  · intro x hx z hz p hp ⟨j,hj⟩ ⟨k,hk⟩
    exact unique x hx z hz p hp (hj ▸ dvd_mul_left _ _) (hk ▸ dvd_mul_left _ _)

/-- Count the large supplied primes that are one less than a power of two. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c → ∃ W : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (c + 1)) →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (2 ^ a + 1) * (c + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
    S.card + (1 + c).factorization 2 ≤ a + 1 →
    (S.filter (fun p => c + 1 < p ∧ p + 1 = 2 ^ (p + 1).factorization 2 ∧
      ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ W

/-- Bound the length of one chain of large supplied primes congruent to 1 modulo 3,
where each next prime is one less than the previous prime times an odd power of two. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c → ∃ H : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (c + 1)) →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (2 ^ a + 1) * (c + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
    S.card + (1 + c).factorization 2 ≤ a + 1 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S ∧ c + 1 < p ∧ p % 3 = 1 ∧ ∃ r ∈ S, p < r ∧ p ∣ r + 1) →
      l.IsChain (fun p r => ∃ j : ℕ, r + 1 = 2 ^ (2 * j + 1) * p) → l.length ≤ H

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ c hc powerful card ne9 loC
  obtain ⟨q, hq⟩ := card_eq_one.mp card
  have hqmem : q ∈ c.primeFactors := by simp [hq]
  have qp := Nat.prime_of_mem_primeFactors hqmem
  have qdiv := Nat.dvd_of_mem_primeFactors hqmem
  have q2 : q ≠ 2 := by
    intro eq
    obtain ⟨d,hd⟩ := hc
    rw [eq] at qdiv
    omega
  obtain ⟨W, width⟩ := h₁ c hc powerful card ne9 loC
  obtain ⟨H, height⟩ := h₂ c hc powerful card ne9 loC
  let B₀ := c + 2 + (c.factorization 3 + 1)
  refine ⟨B₀ + H * (2 * W + 3 * (c.factorization q + B₀)), ?_⟩
  intro a S b u ha hS rangeS primes heq twoAdic
  have hu : u = (2 ^ a + 1) * (c + 1) := by
    simpa only [u, b, Nat.add_comm 1] using
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1.u_eq_mul_of_single_pow hc card ha
  have mulCore : 2 * b = 2 ^ (a + 1) * c := by dsimp only [b]; rw [pow_succ]; ring
  have normalized := heq
  rw [hu, mulCore] at normalized
  simp only [Nat.add_comm 1] at normalized
  have sub := hu ▸ rangeS
  specialize width a S ha hS sub primes normalized twoAdic
  specialize height a S ha hS sub primes normalized twoAdic
  have low (p : ℕ) (hp : p ∈ S) : 3 ≤ p := (mem_Icc.mp (rangeS hp)).1
  have prime (p : ℕ) (hp : p ∈ S) := (primes p hp).1
  have oddPrime (p : ℕ) (hp : p ∈ S) : p ≠ 2 := by have := low p hp; omega
  have ndvd (p : ℕ) (hp : p ∈ S) : ¬p ∣ c :=
    fun h => (primes p hp).2 (dvd_mul_of_dvd_right h (2 ^ a))
  have budget (p : ℕ) (p2 : p ≠ 2) :
      ∑ r ∈ S, (r + 1).factorization p ≤ c.factorization p + (if p ∈ S then 1 else 0) :=
    odd_prime_budget (by omega) prime (normalized ▸ dvd_mul_left _ _) p2
  have simpleSum (p : ℕ) (hp : p ∈ S) : ∑ r ∈ S, (r + 1).factorization p ≤ 1 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd (ndvd p hp), if_pos hp, zero_add]
      using budget p (oddPrime p hp)
  have term (r p : ℕ) (hr : r ∈ S) : (r + 1).factorization p ≤ ∑ t ∈ S, (t+1).factorization p :=
    single_le_sum (f := fun t : ℕ => (t+1).factorization p) (fun _ _ => Nat.zero_le _) hr
  have unique (x : ℕ) (hx : x ∈ S) (z : ℕ) (hz : z ∈ S) (p : ℕ) (hp : p ∈ S)
      (hd : p ∣ x + 1) (he : p ∣ z + 1) : x = z :=
    card_le_one.mp ((suppliers_le S (prime p hp)).trans (simpleSum p hp))
      x (mem_filter.mpr ⟨hx,hd⟩) z (mem_filter.mpr ⟨hz,he⟩)
  let D := S.filter fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1
  let V := D.filter fun p => c + 1 < p ∧ p % 3 = 1
  let B := D \ V
  have dS : D ⊆ S := filter_subset ..
  have vD : V ⊆ D := filter_subset ..
  have vS := vD.trans dS
  have bD : B ⊆ D := sdiff_subset
  have badCount : B.card ≤ B₀ := by
    have cover : B ⊆ Finset.range (c + 2) ∪ S.filter (fun r => 3 ∣ r + 1) := by
      intro p hp
      obtain ⟨hd,hv⟩ := mem_sdiff.mp hp
      by_cases small : p ≤ c + 1
      · exact mem_union_left _ (mem_range.mpr (by omega))
      have notOne : p % 3 ≠ 1 := fun ho => hv (mem_filter.mpr ⟨hd,by omega,ho⟩)
      have p3 : ¬ 3 ∣ p := by
        intro h
        have := (Nat.dvd_prime (prime p (dS hd))).mp h
        omega
      exact mem_union_right _ (mem_filter.mpr ⟨dS hd,by omega⟩)
    have bound := (suppliers_le S (by decide : Nat.Prime 3)).trans (budget 3 (by decide))
    have total := (card_le_card cover).trans (card_union_le ..)
    rw [card_range] at total
    dsimp only [B₀]
    split_ifs at bound <;> omega
  let coreParents := V.filter (fun r => q ∣ r + 1)
  let otherParents := V.filter (fun r => ∃ p ∈ B, p ∣ r + 1)
  let X := coreParents ∪ otherParents
  have excCount : X.card ≤ c.factorization q + B₀ := by
    have coreCount : coreParents.card ≤ c.factorization q := by
      have subCore : coreParents ⊆ S.filter (fun r => q ∣ r + 1) := by
        intro r hr
        exact mem_filter.mpr ⟨vS (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
      have no : q ∉ S := fun h => ndvd q h qdiv
      exact (card_le_card subCore).trans ((suppliers_le S qp).trans (by simpa [no] using budget q q2))
    have otherCount : otherParents.card ≤ B.card := by
      apply count_parents (R := fun r p => p ∣ r + 1) (fun r hr => (mem_filter.mp hr).2)
      intro x hx z hz p hp
      exact unique x (vS (mem_filter.mp hx).1) z (vS (mem_filter.mp hz).1) p (dS (bD hp))
    exact (card_union_le ..).trans (Nat.add_le_add coreCount (otherCount.trans badCount))
  have support (r : ℕ) (hr : r ∈ V) (hn : r ∉ X) (p : ℕ) (hp : p ∈ (r + 1).primeFactors)
      (p2 : p ≠ 2) : p ∈ V := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have pq : p ≠ q := by
      rintro rfl
      exact hn (mem_union_left _ (mem_filter.mpr ⟨hr,dvd⟩))
    have pc : ¬ p ∣ c := by
      intro hd
      have mem := Nat.mem_primeFactors.mpr ⟨pp,hd,show c ≠ 0 by omega⟩
      exact pq (mem_singleton.mp (hq ▸ mem))
    have ps : p ∈ S := by
      by_contra ns
      have zero := budget p p2
      rw [Nat.factorization_eq_zero_of_not_dvd pc, if_neg ns] at zero
      have positive := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp dvd
      exact Nat.not_succ_le_zero 0 (positive.trans ((term r p (vS hr)).trans zero))
    have less := child_lt pp (prime r (vS hr)) p2 (oddPrime r (vS hr)) dvd
    have pd : p ∈ D := mem_filter.mpr ⟨ps,r,vS hr,less,dvd⟩
    by_contra bad
    have pb : p ∈ B := mem_sdiff.mpr ⟨pd,bad⟩
    exact hn (mem_union_right _ (mem_filter.mpr ⟨hr,p,pb,dvd⟩))
  have vCount : V.card ≤ H * (2 * W + 3 * X.card) := by
    apply count_clean_vertices (fun r hr => ⟨prime r (vS hr),oddPrime r (vS hr)⟩)
      (fun r hr => (mem_filter.mp hr).2.2) support
      (fun r hr p hp => (term r p (vS hr)).trans (simpleSum p (vS hp)))
      (fun x hx z hz p hp => unique x (vS hx) z (vS hz) p (vS hp))
    · apply le_trans (card_le_card ?_) width
      intro p hp
      obtain ⟨hv, mersenne⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨vS hv,(mem_filter.mp hv).2.1,mersenne,(mem_filter.mp (vD hv)).2⟩
    · intro l members chain
      apply height l ?_ chain
      intro p hp
      have hv := members p hp
      obtain ⟨hd,big,res⟩ := mem_filter.mp hv
      exact ⟨dS hd,big,res,(mem_filter.mp hd).2⟩
  have total : B.card + V.card = D.card := card_sdiff_add_card_eq_card vD
  change D.card ≤ _
  rw [← total]
  exact Nat.add_le_add badCount (vCount.trans (Nat.mul_le_mul_left H
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 excCount) _)))
end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R2
