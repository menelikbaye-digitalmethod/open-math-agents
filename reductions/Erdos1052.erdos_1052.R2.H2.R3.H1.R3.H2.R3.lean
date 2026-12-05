import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3
import Mathlib

/-!
# Seed roots are maximal ancestors in the simple-prime forest

H1 is a general graph lemma: a root of a decreasing relation with unique
predecessors is a maximal ancestor of each vertex reachable from it.
H2 bounds only those Mersenne descendants certified to have the chosen
seed prime as their largest ancestor in the simple support.

The balance identity gives a squarefree prime-product budget. Two incoming
edges into one simple prime, or an incoming edge into a seed prime, would
spend that prime twice. Therefore H1 applies to the support-restricted
edge relation, and every descendant counted by the parent satisfies the
extra certificate in H2. This formalizes the forest viewpoint of the
merged sibling R1 by ApolloLaboratory.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3

open scoped Classical

def H1 : Prop :=
  ∀ R : ℕ → ℕ → Prop,
    (∀ x y, R x y → y < x) →
    (∀ x y z, R x z → R y z → x = y) →
    ∀ r : ℕ, (∀ x, ¬ R x r) →
    ∀ q : ℕ, Relation.ReflTransGen R r q →
    ∀ t : ℕ, Relation.ReflTransGen R t q → t ≤ r

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 →
        (S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧
          ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

lemma seed_budget {a c : ℕ} (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
    (balance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q) :
    (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hs : 2 ^ a + 1 ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc]
    exact dvd_mul_right _ _
  have hd := Nat.mul_dvd_mul hs
    (Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
      (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd _ _))
  rw [balance, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) =
      2 ^ (a + 1) * (c * ∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hd
  have hs2 : (2 ^ a + 1).Coprime 2 :=
    Nat.coprime_two_right.mpr ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one)
  have hp2 : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
  exact ((hs2.mul_left hp2).pow_right (a + 1)).dvd_of_dvd_mul_left hd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2 := by
  classical
  intro graph bound c hc powerful
  obtain ⟨K, hK⟩ := bound c hc powerful
  refine ⟨K, ?_⟩
  intro a S b u ha hsize hinter support balance reaches r hr hseed
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  let P := ∏ q ∈ S, q
  let D := ∏ q ∈ S, d q
  have budget : (2 ^ a + 1) * D ∣ c * P := seed_budget (by omega) hc S balance
  have hfree : Squarefree P :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (support p hp).1 (support q hq).1).mpr hpq))
      (fun p hp => (support p hp).1.squarefree)
  have noSquare (z : ℕ) (hz : z ∈ S) : ¬ z * z ∣ c * P := by
    intro hsq
    have hzcore : z ∣ c := hfree.dvd_of_squarefree_of_mul_dvd_mul_left hsq
    exact (support z hz).2 (hzcore.trans (dvd_mul_left c (2 ^ a)))
  have odd_div {z q : ℕ} (hz : z ∈ S) (hd : z ∣ 1 + q) : z ∣ d q := by
    have hz2 : z ≠ 2 := by
      intro heq
      have h2 : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
      exact (support z hz).2 (heq ▸ h2)
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd
      (fun h => hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (support z hz).1).mp h).symm)
  let E := fun p q : ℕ => p ∈ S ∧ q ∈ S ∧ q < p ∧ q ∣ 1 + p
  have unique : ∀ p t z, E p z → E t z → p = t := by
    intro p t z hp ht
    by_contra hne
    have hpair : ({p, t} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1
      · exact ht.1
    have hprod : d p * d t ∣ D := by
      have h := Finset.prod_dvd_prod_of_subset ({p, t} : Finset ℕ) S d hpair
      simpa [hne] using h
    have hsq : z * z ∣ D := (Nat.mul_dvd_mul (odd_div hp.2.1 hp.2.2.2)
      (odd_div ht.2.1 ht.2.2.2)).trans hprod
    exact noSquare z hp.2.1
      ((dvd_mul_of_dvd_right hsq (2 ^ a + 1)).trans budget)
  have root : ∀ p, ¬ E p r := by
    intro p hp
    have hrD : r ∣ D := (odd_div hr hp.2.2.2).trans (Finset.dvd_prod_of_mem d hp.1)
    exact noSquare r hr ((Nat.mul_dvd_mul hseed hrD).trans budget)
  have liftPath {x y : ℕ} (hx : x ∈ S) (h : reaches x y) :
      Relation.ReflTransGen E x y := by
    have path : ∀ y, reaches x y → y ∈ S ∧ Relation.ReflTransGen E x y := by
      intro y hxy
      induction hxy with
      | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
      | tail hxy hyz ih => exact ⟨hyz.1, ih.2.tail ⟨ih.1, hyz⟩⟩
    exact (path y h).2
  have maximal (q : ℕ) (hq : reaches r q) : ∀ t ∈ S, reaches t q → t ≤ r := by
    intro t ht htq
    exact graph E (fun x y h => h.2.2.1) unique r root q (liftPath hr hq) t (liftPath ht htq)
  have heq : S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q) =
      S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧
        ∀ t ∈ S, reaches t q → t ≤ r) := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2, maximal q h.2.2⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  rw [heq]
  exact hK a S ha hsize hinter support balance r hr hseed

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3
