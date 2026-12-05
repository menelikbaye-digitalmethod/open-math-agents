import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-!
# Seed trees supported on primes congruent to one modulo three

The first exceptional class consists of seed roots reaching a prime outside
1 mod 3. The second consists of seed roots reaching a vertex whose successor
shares a prime with the fixed odd core. Their total size is bounded,
independently of the exponent, by max(1,v₃(c)) + Ω(c).

In every remaining tree each successor is an odd power of two times a product
of distinct odd child primes. The exponent of two at the seed root is exactly one.
The two hypotheses count seed roots with a
Mersenne descendant, according as the tree is a chain or contains a fork.
The preceding valuation and graph lemmas also show these bounds are necessary.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

open Finset
open scoped Classical

/-- Seed trees in which each vertex has at most one odd child. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧
        (∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) ∧
        ((1+r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t%3 = 1 ∧ Odd ((1+t).factorization 2) ∧
          (1+t = 2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1+t).factorization d = 1)) ∧
        (∀ t ∈ S, reaches r t → ((1+t).primeFactors.erase 2).card ≤ 1))).card ≤ L

/-- Seed trees containing a vertex with two distinct odd children. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧
        (∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) ∧
        ((1+r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t%3 = 1 ∧ Odd ((1+t).factorization 2) ∧
          (1+t = 2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1+t).factorization d = 1)) ∧
        (∃ t ∈ S, reaches r t ∧ 2 ≤ ((1+t).primeFactors.erase 2).card))).card ≤ L

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

/- Each simple prime spends exactly one valuation across the three possible sources. -/
namespace OMA.E1052.SeedTree

open Finset

/-- The full identity, before assuming that the simple prime divides the seed. -/
theorem source_budget {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
  have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
    (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have one : (∏ p ∈ S,p).factorization s = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
    simp [hs]
  have v := congrArg (fun n : ℕ => n.factorization s) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v

/-- A simple seed prime occurs once in the seed and never in a shift or the core factor. -/
theorem seed_source_exclusive {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : s ∣ 2^a+1) :
    (2^a+1).factorization s = 1 ∧ ¬ s ∣ K ∧ ∀ p ∈ S, ¬ s ∣ 1+p := by
  have v := source_budget ha hc hK hs hpr bal
  have hp := (hpr s hs).1
  have pos := hp.factorization_pos_of_dvd (by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have := hp.factorization_pos_of_dvd hK h
    omega
  · intro p hps h
    have low := single_le_sum (f:=fun q : ℕ => (1+q).factorization s) (fun _ _ => Nat.zero_le _) hps
    have pos' := hp.factorization_pos_of_dvd (by omega : 1+p≠0) h
    omega

/-- A simple vertex with a shift predecessor has only one such predecessor. -/
theorem source_parent_unique {s p q : ℕ} {S : Finset ℕ}
    (hB : (∑ t ∈ S,(1+t).factorization s) ≤ 1) (hs : s.Prime)
    (hp : p ∈ S) (hq : q ∈ S) (hdp : s ∣ 1+p) (hdq : s ∣ 1+q) : p=q := by
  by_contra h
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have cost := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization s)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair h] at cost
  have cp := hs.factorization_pos_of_dvd (by omega : 1+p≠0) hdp
  have cq := hs.factorization_pos_of_dvd (by omega : 1+q≠0) hdq
  omega

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

/-- Paths starting at vertices with no incoming edge have disjoint endpoints
unless they start at the same vertex. No finiteness or acyclicity is needed. -/
theorem root_unique_of_reach {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p = q) {x y z : V}
    (hx : ∀ p, ¬ E p x) (hy : ∀ p, ¬ E p y)
    (left : Relation.ReflTransGen E x z) (right : Relation.ReflTransGen E y z) : x = y := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h
    · exact (hx p edge).elim
  | @tail p v _ edge ih =>
    rcases right.cases_tail with rfl | ⟨q, reach, edge'⟩
    · exact (hy p edge).elim
    · obtain rfl := pred edge edge'
      exact ih reach

theorem seed_roots_unique {a : ℕ} {S : Finset ℕ}
    (unique : ∀ s ∈ S, ∀ p ∈ S, ∀ q ∈ S, s ∣ 1+p → s ∣ 1+q → p=q)
    (exclusive : ∀ s ∈ S, s ∣ 2^a+1 → ∀ p ∈ S, ¬ s ∣ 1+p)
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y :=
  root_unique_of_reach
    (fun {p q s} hp hq => Subtype.ext (unique s s.property p p.property q q.property hp hq))
    (fun p => exclusive x x.property hx p p.property)
    (fun p => exclusive y y.property hy p p.property) left right

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

open Finset

/-- For the unitary balance, the full descendant sets of distinct seed divisors are disjoint. -/
theorem distinct_seed_ancestors {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y := by
  apply seed_roots_unique (a := a) (S := S) _ _ hx hy left right
  · intro s hs p hp q hq hps hqs
    have h := source_budget ha hc hK hs hpr bal
    exact source_parent_unique (by omega) (hpr s hs).1 hp hq hps hqs
  · exact fun _ hs hseed => (seed_source_exclusive ha hc hK hs hpr bal hseed).2.2

/-- Lift the exact natural-number edge relation of reduction #41943. -/
theorem lift_reach {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S)
    (path : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z) :
    ∃ hz : z ∈ S, Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) (⟨x,hx⟩ : ↥S) ⟨z,hz⟩ := by
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | tail _ edge ih =>
    obtain ⟨_, prev⟩ := ih
    exact ⟨edge.1, prev.tail edge.2.2⟩

theorem registered_root_unique {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ℕ} (hxs : x ∈ S) (hys : y ∈ S) (hx : x ∣ 2^a+1) (hy : y ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z)
    (right : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) y z) :
    x = y := by
  obtain ⟨_, hleft⟩ := lift_reach hxs left
  obtain ⟨_, hright⟩ := lift_reach hys right
  exact congrArg Subtype.val (distinct_seed_ancestors ha hc hK hpr bal hx hy hleft hright)

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

/-- In a relation with at most one predecessor, a root reaches every ancestor
of each of its descendants. -/
theorem root_reaches_ancestor {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p=q) {r t z : V}
    (root : ∀ p, ¬E p r) (left : Relation.ReflTransGen E r z)
    (right : Relation.ReflTransGen E t z) : Relation.ReflTransGen E r t := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact (root p edge).elim
  | @tail p v prev edge ih =>
    rcases right.cases_tail with rfl | ⟨q, path, edge'⟩
    · exact prev.tail edge
    · obtain rfl := pred edge edge'
      exact ih path

open Finset
open scoped Classical

/-- In the descending shift graph of #41943, the maximality clause is
automatic for every seed divisor that reaches the specified Mersenne leaf. -/
theorem maximal_filter_eq {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
      reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r) =
    S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) := by
  intro reaches
  let E (p q : ℕ) := p ∈ S ∧ q ∈ S ∧ q < p ∧ q ∣ 1+p
  have lift {p q : ℕ} (hp : p∈S) (h : reaches p q) :
      q ∈ S ∧ Relation.ReflTransGen E p q := by
    induction h with
    | refl => exact ⟨hp, .refl⟩
    | tail _ edge ih => exact ⟨edge.1, ih.2.tail ⟨ih.1, edge⟩⟩
  have pred {p q v : ℕ} (ep : E p v) (eq : E q v) : p=q := by
    have h := source_budget ha hc hK ep.2.1 hpr bal
    exact source_parent_unique (by omega) (hpr v ep.2.1).1 ep.1 eq.1 ep.2.2.2 eq.2.2.2
  ext r
  simp only [mem_filter]
  constructor
  · rintro ⟨hr, hd, q, hq, hm, path, _⟩
    exact ⟨hr, hd, q, hq, hm, path⟩
  · rintro ⟨hr, hd, q, hq, hm, path⟩
    refine ⟨hr, hd, q, hq, hm, path, ?_⟩
    intro t ht htq
    have root := (seed_source_exclusive ha hc hK hr hpr bal hd).2.2
    have rt := root_reaches_ancestor (@pred) (fun p e => root p e.1 e.2.2.2)
      (lift hr path).2 (lift ht htq).2
    exact rt.trans_induction_on (fun _ => le_rfl) (fun e => e.2.2.1.le)
      (fun _ _ hxy hyz => hyz.trans hxy)

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

open Finset
open scoped Classical

/-- If several seed trees hit a specified finite set, their witness vertices
are distinct. -/
theorem root_count_le_hits {a c K : ℕ} {S T : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ T, reaches r p)).card ≤ T.card := by
  intro reaches
  let R := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ T, reaches r p)
  have witness {r} (hr : r ∈ R) : ∃ p ∈ T, reaches r p := (mem_filter.mp hr).2.2
  let f (r : ℕ) := if hr : r ∈ R then (witness hr).choose else 0
  change R.card ≤ T.card
  apply card_le_card_of_injOn f
  · intro r hr
    change r ∈ R at hr
    change f r ∈ T
    simpa only [f, dif_pos hr] using (witness hr).choose_spec.1
  · intro x hx y hy h
    change x ∈ R at hx
    change y ∈ R at hy
    change f x = f y at h
    simp only [f, dif_pos hx, dif_pos hy] at h
    apply registered_root_unique ha hc hK hpr bal (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (witness hx).choose_spec.2
    exact h ▸ (witness hy).choose_spec.2

/-- When 3 is outside the simple support, the 3-adic cost of all shifted
primes is paid by the fixed odd core. -/
theorem three_shift_budget {a c K : ℕ} {S : Finset ℕ}
    (hc : c≠0) (hK : K≠0) (h3 : 3 ∉ S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (∑ p ∈ S, (1+p).factorization 3) ≤ c.factorization 3 := by
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have hz : (∏ p ∈ S,p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hpr p hp).1.ne_zero)]
    exact sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (fun h =>
      h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr p hp).1).mp h).symm ▸ hp))
  have htwo : ((2 : ℕ)^a).factorization 3 = 0 := by
    rw [Nat.factorization_pow]
    simp [Finsupp.single_eq_of_ne, Nat.prime_two.factorization]
  have v := congrArg (fun n : ℕ => n.factorization 3) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization 3 =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization 3 at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (mul_ne_zero (by positivity : (2:ℕ)≠0)
      (mul_ne_zero (by positivity) hc)) hprod,
    Nat.factorization_mul (by positivity : (2:ℕ)≠0) (mul_ne_zero (by positivity) hc),
    Nat.factorization_mul (by positivity : (2:ℕ)^a≠0) hc] at v
  simp only [Finsupp.add_apply, hz, htwo, Nat.factorization_eq_zero_of_not_dvd
    (by decide : ¬(3:ℕ)∣2), Nat.add_zero, Nat.zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] at v
  omega

/-- Uniformly in the variable exponent, only this many distinct seed trees
can contain even one vertex outside residue class 1 modulo 3. -/
theorem roots_nonone_mod_three {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ S, p % 3 ≠ 1 ∧ reaches r p)).card ≤
      if 3 ∈ S then 1 else c.factorization 3 := by
  intro reaches
  let R := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ S, p % 3 ≠ 1 ∧ reaches r p)
  change R.card ≤ _
  have mem {r} (hr : r ∈ R) := mem_filter.mp hr
  by_cases h3 : 3 ∈ S
  · rw [if_pos h3]
    have desc {r} (hr : r ∈ R) : reaches r 3 := by
      obtain ⟨_, _, p, hp, hmod, hpath⟩ := mem hr
      by_cases heq : p=3
      · exact heq ▸ hpath
      have hnd : ¬3 ∣ p := fun hd =>
        heq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr p hp).1).mp hd).symm
      have hne : p ≠ 2 := fun e => (hpr p hp).2 (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
      have hp2 := (hpr p hp).1.two_le
      exact hpath.tail ⟨h3, by omega, by omega⟩
    apply card_le_one.mpr
    intro x hx y hy
    exact registered_root_unique ha hc hK hpr bal (mem hx).1 (mem hy).1
      (mem hx).2.1 (mem hy).2.1 (desc hx) (desc hy)
  · rw [if_neg h3]
    let T := S.filter (fun p => p % 3 ≠ 1)
    have hcard : R.card ≤ T.card := by
      simpa [R, T, and_assoc] using
        (root_count_le_hits (T := T) ha hc hK hpr bal)
    calc
      R.card ≤ T.card := hcard
      _ = ∑ p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (1+p).factorization 3 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpS, hm⟩ := mem_filter.mp hp
        have hnd : ¬3 ∣ p := fun hd =>
          h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr p hpS).1).mp hd).symm ▸ hpS)
        exact Nat.prime_three.factorization_pos_of_dvd (by omega : 1+p ≠ 0) (by omega)
      _ ≤ ∑ p ∈ S, (1+p).factorization 3 := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ c.factorization 3 := three_shift_budget hc hK h3 hpr bal

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

open Finset

/-- At a prime of the fixed odd core, all simple-vertex shifts together can
use at most the exponent supplied by the core. -/
theorem core_budget {a c d K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : d ∈ c.primeFactors) : (∑ p ∈ S, (1+p).factorization d) ≤ c.factorization d := by
  obtain ⟨prime, dvd, hc⟩ := Nat.mem_primeFactors.mp hd
  have hd2 : ¬d ∣ 2 := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := dvd
    omega
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hshift : (∏ p ∈ S,(1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have simple : (∏ p ∈ S,p).factorization d = 0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (hpr p hp).1.ne_zero)]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (hpr p hp).1).mp h
    exact (hpr d hp).2 (dvd_mul_of_dvd_right dvd _)
  have div : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := bal ▸ dvd_mul_left _ _
  have le := (Nat.factorization_le_iff_dvd hshift (by positivity)).mpr div d
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
      Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) hprod,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : 2^a*c ≠ 0),
      Nat.factorization_mul (by positivity : 2^a ≠ 0) hc] at le
  simpa only [Finsupp.add_apply, simple, Nat.factorization_eq_zero_of_not_dvd hd2,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hd2 (prime.dvd_of_dvd_pow h)),
    zero_add, add_zero] using le

/-- Count each shift meeting the core at least once, and then sum all the
available valuations prime by prime. -/
theorem core_hit_count {a c K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (S.filter (fun p => ∃ d ∈ c.primeFactors, d ∣ 1+p)).card ≤
      ∑ d ∈ c.primeFactors, c.factorization d := by
  classical
  let T := S.filter (fun p => ∃ d ∈ c.primeFactors, d ∣ 1+p)
  change T.card ≤ _
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, ∑ d ∈ c.primeFactors, (1+p).factorization d := by
      apply sum_le_sum
      intro p hp
      obtain ⟨d, hd, hdiv⟩ := (mem_filter.mp hp).2
      exact (Nat.prime_of_mem_primeFactors hd |>.factorization_pos_of_dvd (by omega) hdiv).trans_le
        (single_le_sum (f:=fun d => (1+p).factorization d) (fun _ _ => Nat.zero_le _) hd)
    _ ≤ ∑ p ∈ S, ∑ d ∈ c.primeFactors, (1+p).factorization d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ d ∈ c.primeFactors, ∑ p ∈ S, (1+p).factorization d := sum_comm
    _ ≤ _ := sum_le_sum fun _ hd => core_budget odd hpr bal hd

open scoped Classical in
/-- The number of seed roots whose descendant shifts meet the odd core is
at most the number of prime factors of the core counted with multiplicity. -/
theorem root_core_hit_bound {a c K : ℕ} {S : Finset ℕ} (ha : 0<a) (odd : Odd c) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ S, reaches r p ∧
      ∃ d ∈ c.primeFactors, d ∣ 1+p)).card ≤ ∑ d ∈ c.primeFactors, c.factorization d := by
  let T := S.filter (fun p => ∃ d ∈ c.primeFactors, d ∣ 1+p)
  have hc : c ≠ 0 := by obtain ⟨k,h⟩ := odd; omega
  have bound := (root_count_le_hits (T := T) ha hc hK hpr bal).trans
    (core_hit_count odd hpr bal)
  refine le_trans (card_le_card ?_) bound
  intro r hr
  obtain ⟨hrs, seed, p, hp, reach, d, hd, hdvd⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hrs, seed, p, mem_filter.mpr ⟨hp, d, hd, hdvd⟩, reach⟩

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

open Finset

/-- Away from the core, every odd factor of a shift is a child, with multiplicity one. -/
theorem clean_child {a c K p q : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))
    (hp : p ∈ S) (hq : q.Prime) (h2 : q≠2) (hd : q ∣ 1+p) (hqc : ¬ q ∣ c) :
    q ∈ S ∧ q < p ∧ (1+p).factorization q = 1 := by
  have q2 : ¬ q ∣ 2 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e)
  have qbase : ¬ q ∣ 2*(2^a*c) := by
    simp only [hq.dvd_mul, not_or]
    exact ⟨q2,fun e => q2 (hq.dvd_of_dvd_pow e),hqc⟩
  have rhs : q ∣ 2*(2^a*c)*(∏ t ∈ S,t) := by
    rw [← bal]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) _
  obtain ⟨t,ht,hqt⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp rhs).resolve_left qbase)
  have hqS : q ∈ S := (Nat.prime_dvd_prime_iff_eq hq (hpr t ht).1).mp hqt ▸ ht
  have hval := source_budget ha hc hK hqS hpr bal
  have upper := single_le_sum (f:=fun t : ℕ => (1+t).factorization q) (fun _ _ => Nat.zero_le _) hp
  have lower := hq.factorization_pos_of_dvd (by omega : 1+p ≠ 0) hd
  refine ⟨hqS,?_,by omega⟩
  have hodd := (hpr p hp).1.odd_of_ne_two (fun e => (hpr p hp).2
    (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
  have qodd := hq.odd_of_ne_two h2
  have hle := Nat.le_of_dvd (by omega : 0<1+p) hd
  have ne : p ≠ q := fun e => hq.not_dvd_one (by
    subst p
    exact (Nat.dvd_add_left (dvd_refl q)).mp hd)
  obtain ⟨u,hu⟩ := hodd
  obtain ⟨v,hv⟩ := qodd
  omega

/-- At a clean vertex, after the exact squarefree factorization of the odd part,
the residue classes of the vertex and its children force an odd two-adic valuation. -/
theorem pure_shift {p : ℕ} (hp : Odd p) (hm : p%3=1)
    (simple : ∀ q ∈ (1+p).primeFactors.erase 2, (1+p).factorization q = 1)
    (pure : ∀ q ∈ (1+p).primeFactors.erase 2, q%3=1) :
    Odd ((1+p).factorization 2) ∧
      1+p = 2^((1+p).factorization 2) * ∏ q ∈ (1+p).primeFactors.erase 2,q := by
  have htwo : 2 ∈ (1+p).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    obtain ⟨z,hz⟩ := hp
    exact ⟨Nat.prime_two,by omega,by omega⟩
  have split := mul_prod_erase (1+p).primeFactors (fun q : ℕ => q^((1+p).factorization q)) htwo
  have h := Nat.prod_primeFactors_pow_factorization (by omega : 1+p≠0)
  rw [←split] at h
  have factors : (∏ q ∈ (1+p).primeFactors.erase 2, q^((1+p).factorization q)) =
      ∏ q ∈ (1+p).primeFactors.erase 2,q :=
    prod_congr rfl fun q hq => by rw [simple q hq,pow_one]
  rw [factors] at h
  refine ⟨?_,h⟩
  have pm : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff p 1 3).mpr hm
  have unit : (∏ q ∈ (1+p).primeFactors.erase 2, (q : ZMod 3)) = 1 := by
    exact prod_eq_one fun q hq => (ZMod.natCast_eq_natCast_iff q 1 3).mpr (pure q hq)
  by_contra hn
  have he := Nat.not_odd_iff_even.mp hn
  have hz := congrArg (fun n : ℕ => (n : ZMod 3)) h
  push_cast at hz
  rw [pm, unit, show (2:ZMod 3) = -1 by decide, he.neg_one_pow] at hz
  exact (by decide : ¬ ((1:ZMod 3)+1 = 1*1)) hz

theorem pure_unary {p q : ℕ} (hp : Odd p) (hm : p%3=1)
    (simple : ∀ r ∈ (1+p).primeFactors.erase 2, (1+p).factorization r = 1)
    (hq : q%3=1) (unary : (1+p).primeFactors.erase 2 = {q}) :
    ∃ j : ℕ, Odd j ∧ 1+p = 2^j*q := by
  have pure : ∀ r ∈ (1+p).primeFactors.erase 2, r%3=1 := by simpa [unary] using hq
  obtain ⟨odd,eq⟩ := pure_shift hp hm simple pure
  exact ⟨_,odd,by simpa [unary] using eq⟩

/-- The preceding conclusions on every descendant for the exact edge
relation used in #41943. -/
theorem pure_descendant {a c K r : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    (∀ p ∈ S, reaches r p → p%3=1) →
    (∀ p ∈ S, reaches r p → ∀ q ∈ c.primeFactors, ¬q∣1+p) →
    ∀ p ∈ S, reaches r p →
      p%3=1 ∧ Odd ((1+p).factorization 2) ∧
      1+p = 2^((1+p).factorization 2) * ∏ q ∈ (1+p).primeFactors.erase 2,q ∧
      ∀ q ∈ (1+p).primeFactors.erase 2,
        q ∈ S ∧ q < p ∧ (1+p).factorization q = 1 := by
  intro reaches pure clean p hp path
  have all (q : ℕ) (hq : q ∈ (1+p).primeFactors.erase 2) :
      q ∈ S ∧ q < p ∧ reaches r q ∧ (1+p).factorization q = 1 := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    have hd := Nat.dvd_of_mem_primeFactors hm
    have prime := Nat.prime_of_mem_primeFactors hm
    have nq : ¬q∣c := fun h => clean p hp path q (Nat.mem_primeFactors.mpr ⟨prime,h,hc⟩) hd
    obtain ⟨hqS,lt,once⟩ := clean_child ha hc hK hpr bal hp prime hne hd nq
    exact ⟨hqS,lt,path.tail ⟨hqS,lt,hd⟩,once⟩
  have hpodd := (hpr p hp).1.odd_of_ne_two (fun e => (hpr p hp).2
    (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
  obtain ⟨odd,eq⟩ := pure_shift hpodd (pure p hp path) (fun q hq => (all q hq).2.2.2)
    (fun q hq => pure q (all q hq).1 (all q hq).2.2.1)
  exact ⟨pure p hp path,odd,eq,fun q hq => ⟨(all q hq).1,(all q hq).2.1,(all q hq).2.2.2⟩⟩

end OMA.E1052.SeedTree

/- Quadratic residues restrict the first shift of a pure seed tree. -/
namespace OMA.E1052.SeedTree

theorem seed_not_seven {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1) : p%8 ≠ 7 := by
  intro h7
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (2 : ZMod p)^a = -1 := by linear_combination hz
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp (hn ▸ hs.pow a)
  omega

theorem pure_seed_exp_one {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1)
    (odd : Odd ((1+p).factorization 2)) : (1+p).factorization 2 = 1 := by
  have ne := seed_not_seven hp hd
  by_contra h
  have even8 : 8 ∣ 1+p := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by omega : 1+p≠0)).mpr (by obtain ⟨k,hk⟩ := odd; omega : 3 ≤ (1+p).factorization 2)
  omega

/-- Seed primes in class 5 mod 8 occur only when the exponent is 2 mod 4. -/
theorem seed_five_forces_two {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1)
    (h5 : p%8=5) : a%4=2 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have dz : (2:ZMod p)=0 := by linear_combination h
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast dz)
    have lt := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  have seed : (2 : ZMod p)^a = -1 := by linear_combination z
  have nqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p%2=1 by omega,h5]
  have half : (2 : ZMod p)^(p/2) = -1 := by
    have eh := legendreSym.eq_pow p (2 : ℤ)
    rw [nqr] at eh
    exact_mod_cast eh.symm
  have haEven : Even a := by
    by_contra no
    have ho := Nat.not_even_iff_odd.mp no
    have hpe : Even (p/2) := Nat.even_iff.mpr (by omega)
    apply ne
    calc
      1 = ((2 : ZMod p)^a)^(p/2) := by rw [seed,hpe.neg_one_pow]
      _ = ((2 : ZMod p)^(p/2))^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = -1 := by rw [half,ho.neg_one_pow]
  have no4 : ¬4∣a := by
    rintro ⟨k,hk⟩
    have nz : (2 : ZMod p) ≠ 0 := by
      intro he
      have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
      have := Nat.le_of_dvd (by decide : 0<2) dv
      omega
    have odd : Odd (p/4) := Nat.odd_iff.mpr (by omega)
    have mult : a*(p/4) = (p-1)*k := by
      rw [hk]
      have hp4 : 4*(p/4) = p-1 := by omega
      rw [←hp4]
      ring
    apply ne
    calc
      1 = ((2 : ZMod p)^(p-1))^k := by rw [ZMod.pow_card_sub_one_eq_one nz,one_pow]
      _ = ((2 : ZMod p)^a)^(p/4) := by rw [←pow_mul,←pow_mul,mult]
      _ = -1 := by rw [seed,odd.neg_one_pow]
  obtain ⟨k,hk⟩ := haEven
  omega

/-- If a pure unary seed immediately reaches a Mersenne prime beyond 3, its
exponent has the same residue as the observed seed 13 above the leaf 7. -/
theorem unary_mersenne_residue {p q a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1)
    (edge : 1+p=2*q) (large : 3<q) (leaf : ordCompl[2] (1+q)=1) : a%4=2 := by
  let j := (1+q).factorization 2
  have hj : 2^j = 1+q := by
    simpa only [leaf,mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  have three : 3≤j := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show j≤2 by omega)
    norm_num at ht
    omega
  have div : 8∣1+q := hj ▸ (pow_dvd_pow 2 three)
  exact seed_five_forces_two hp hd (by omega)

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

/-- A cover suffices for the four-way bound; its pieces may overlap. -/
theorem partition_bound {α : Type*} [DecidableEq α] {T B C G0 G1 : Finset α}
    (cover : T ⊆ B ∪ (C ∪ (G0 ∪ G1))) :
    T.card ≤ B.card + C.card + G0.card + G1.card := by
  have ht := Finset.card_le_card cover
  have hbc := Finset.card_union_le B (C ∪ (G0 ∪ G1))
  have hc := Finset.card_union_le C (G0 ∪ G1)
  have hg := Finset.card_union_le G0 G1
  omega

end OMA.E1052.SeedTree

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

open Finset OMA.E1052.SeedTree
open scoped Classical

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1 := by
  intro chains forks c hc hfc
  obtain ⟨U, hU⟩ := chains c hc hfc
  obtain ⟨F, hF⟩ := forks c hc hfc
  refine ⟨max 1 (c.factorization 3) + (∑ d ∈ c.primeFactors, c.factorization d) + U + F, ?_⟩
  intro a S b u ha hcard hsub hpr bal
  have unary := hU a S ha hcard hsub hpr bal
  have branched := hF a S ha hcard hsub hpr bal
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : K ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have ha' : 0 < a := by omega
  change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
    (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at bal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha' hc] at bal
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
  let occupied (r : ℕ) := ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q
  let clean (r : ℕ) := (1+r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t → t%3 = 1 ∧ Odd ((1+t).factorization 2) ∧
    (1+t = 2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
    (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1+t).factorization d = 1)
  let chain (r : ℕ) := ∀ t ∈ S, reaches r t → ((1+t).primeFactors.erase 2).card ≤ 1
  let fork (r : ℕ) := ∃ t ∈ S, reaches r t ∧ 2 ≤ ((1+t).primeFactors.erase 2).card
  let R := S.filter (fun r => r ∣ 2^a+1 ∧ occupied r)
  let E := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ t ∈ S, t%3 ≠ 1 ∧ reaches r t)
  let C := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ t ∈ S, reaches r t ∧
    ∃ d ∈ c.primeFactors, d ∣ 1+t)
  let A := S.filter (fun r => r ∣ 2^a+1 ∧ occupied r ∧ clean r ∧ chain r)
  let B := S.filter (fun r => r ∣ 2^a+1 ∧ occupied r ∧ clean r ∧ fork r)
  have boundA : A.card ≤ U := by
    refine (card_le_card ?_).trans unary
    intro r hr
    simp only [A, mem_filter] at hr ⊢
    exact hr
  have boundB : B.card ≤ F := by
    refine (card_le_card ?_).trans branched
    intro r hr
    simp only [B, mem_filter] at hr ⊢
    exact hr
  have eb := roots_nonone_mod_three ha' hc.pos.ne' hK hpr bal
  change E.card ≤ _ at eb
  have emax : E.card ≤ max 1 (c.factorization 3) := by
    split_ifs at eb
    · exact eb.trans (le_max_left _ _)
    · exact eb.trans (le_max_right _ _)
  have cb := root_core_hit_bound ha' hc hK hpr bal
  change C.card ≤ _ at cb
  have cov : R ⊆ E ∪ (C ∪ (A ∪ B)) := by
    intro r hr
    simp only [R, mem_filter] at hr
    obtain ⟨hs, hd, leaf⟩ := hr
    by_cases he : r ∈ E
    · exact mem_union_left _ he
    apply mem_union_right
    by_cases hcore : r ∈ C
    · exact mem_union_left _ hcore
    apply mem_union_right
    have hpure : ∀ t ∈ S, reaches r t → t%3 = 1 := by
      intro t ht hj
      by_contra h
      exact he (mem_filter.mpr ⟨hs,hd,t,ht,h,hj⟩)
    have hcop : ∀ t ∈ S, reaches r t → ∀ d ∈ c.primeFactors, ¬d ∣ 1+t := by
      intro t ht hj d hd' hdvd
      exact hcore (mem_filter.mpr ⟨hs,hd,t,ht,hj,d,hd',hdvd⟩)
    have properties := pure_descendant ha' hc.pos.ne' hK hpr bal hpure hcop
    have good : clean r := ⟨pure_seed_exp_one (hpr r hs).1 hd
      ((properties r hs Relation.ReflTransGen.refl).2.1), properties⟩
    by_cases hf : fork r
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hd,leaf,good,hf⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hs,hd,leaf,good,?_⟩
      intro t ht hj
      by_contra! h
      exact hf ⟨t,ht,hj,h⟩
  have total := (OMA.E1052.SeedTree.partition_bound cov).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add emax cb) boundA) boundB)
  dsimp only
  refine (card_le_card ?_).trans total
  intro r hr
  simp only [R, mem_filter] at hr ⊢
  obtain ⟨hs, seed, q, hq, hm, path, _⟩ := hr
  exact ⟨hs, seed, q, hq, hm, path⟩
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

open Finset OMA.E1052.SeedTree
open scoped Classical

/-- Both restricted counts inherit the same bound on occupied seed roots. -/
theorem bounds_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1) : H1 ∧ H2 := by
  constructor <;> intro c hc hfc
  all_goals
    obtain ⟨L, hL⟩ := h c hc hfc
    refine ⟨L, ?_⟩
    intro a S b u ha hcard hsub hpr bal reaches
    have parent := hL a S ha hcard hsub hpr bal
    have apos : 0 < a := by omega
    let core := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
    have core_pos : core ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
    change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at bal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times apos hc] at bal
    dsimp only at parent
    rw [maximal_filter_eq apos hc.pos.ne' core_pos hpr bal] at parent
    refine (card_le_card ?_).trans parent
    intro r hr
    simp only [mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1
