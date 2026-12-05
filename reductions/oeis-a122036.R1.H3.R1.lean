import OMAReductions.R_oeis_a122036_R1
import Mathlib

/-!
# Splitting the excess at the largest prime factor

For a number with proper divisor sum S, complementing a subset exchanges the
targets n and Δ = S − n. For n = p * m the proper divisors split into all
divisors of its prime-free component and the p-scaled proper divisors of m.
This also handles repeated largest prime factors. Numbers with all subset sums
in the lower central interval are settled directly by complementation.

The complement identity also appears in the merged Erdős 470 work of Devin
Watson and Andrew Regnier. Li, Ma and Zhang, *Odd solutions of σ(n) − 2n = 2
have at least six distinct prime factors* (2013), study the first excess
excluded by H1. The full nonexistence assertion remains a hypothesis.
-/

namespace OMA.R_oeis_a122036_R1_H3_R1
open Finset

private theorem base_eq_divisors (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (p * m).properDivisors.filter (fun d => ¬p ∣ d) = (ordCompl[p] (p * m)).divisors := by
  have hn : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm.ne'
  have free := Nat.not_dvd_ordCompl hp hn
  ext x
  simp only [mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, _⟩, nf⟩
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd h nf, (Nat.ordCompl_pos p hn).ne'⟩
  · rintro ⟨h, _⟩
    have d := h.trans (Nat.ordCompl_dvd (p * m) p)
    have nf : ¬p ∣ x := fun hx => free (hx.trans h)
    refine ⟨⟨d, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d) ?_⟩, nf⟩
    rintro rfl
    exact nf (dvd_mul_right ..)

private theorem mem_scaled (p m d : ℕ) (hp : 0 < p) :
    p * d ∈ (p * m).properDivisors ↔ d ∈ m.properDivisors := by
  simp only [Nat.mem_properDivisors, mul_dvd_mul_iff_left hp.ne', Nat.mul_lt_mul_left hp]

private theorem digit_sum (p m t : ℕ) (hp : 0 < p) :
    (∃ U ⊆ (p * m).properDivisors, ∑ d ∈ U, d = t) ↔
      ∃ a b, (∃ U ⊆ (p * m).properDivisors.filter (fun d => ¬p ∣ d), ∑ d ∈ U, d = a) 
        ∧ (∃ V ⊆ m.properDivisors, ∑ d ∈ V, d = b) ∧ t = a + p * b := by
  classical
  let B := (p * m).properDivisors.filter (fun d => ¬p ∣ d)
  have dis {u v : Finset ℕ} (hu : u ⊆ B) :
      Disjoint u (v.image (fun j => p * j)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp (hu hi)).2 (dvd_mul_right ..)
  have total (u v : Finset ℕ) (hu : u ⊆ B) :
      ∑ j ∈ u ∪ v.image (fun i => p * i), j = (∑ j ∈ u, j) + p * (∑ j ∈ v, j) := by
    rw [sum_union (dis hu), sum_image, Finset.mul_sum]
    exact fun a _ b _ eq => Nat.eq_of_mul_eq_mul_left hp eq
  constructor
  · rintro ⟨s, hs, rfl⟩
    let u := s.filter (fun a => ¬p ∣ a)
    let v := m.properDivisors.filter (fun a => p * a ∈ s)
    have hu : u ⊆ B := fun _ hx => mem_filter.mpr ⟨hs (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have parts : u ∪ v.image (fun i => p * i) = s := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with h|h
        · exact (mem_filter.mp h).1
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hi).2
      · intro hx
        by_cases d : p ∣ x
        · obtain ⟨i, rfl⟩ := d
          exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,
            mem_filter.mpr ⟨(mem_scaled p m i hp).mp (hs hx), hx⟩, rfl⟩))
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx, d⟩))
    exact ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, filter_subset .., rfl⟩, parts ▸ total u v hu⟩
  · rintro ⟨a, b, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ?_, total u v hu⟩
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp (hu h)).1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact (mem_scaled p m j hp).mpr (hv hj)

private theorem complement_iff (A : Finset ℕ) (k : ℕ) (hle : k ≤ ∑ u ∈ A, u) :
    (∃ U ⊆ A, ∑ d ∈ U, d = k) ↔ (∃ U ⊆ A, ∑ d ∈ U, d = ((∑ u ∈ A, u) - k)) := by
  have flip (j : ℕ) : (∃ U ⊆ A, ∑ d ∈ U, d = j) → (∃ U ⊆ A, ∑ d ∈ U, d = ((∑ u ∈ A, u) - j)) := by
    rintro ⟨U, hU, rfl⟩
    refine ⟨A \ U, sdiff_subset, ?_⟩
    have h : (∑ u ∈ A \ U, u) + (∑ u ∈ U, u) = ∑ u ∈ A, u := sum_sdiff hU
    omega
  exact ⟨flip k, fun h => (by simpa only [Nat.sub_sub_self hle] using flip _ h)⟩

/-- Complementing a subset and splitting off all multiples of p gives
an exact lower-dimensional test, also when p divides m. -/
private theorem residue_test (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (ab : p * m ≤ ∑ u ∈ (p * m).properDivisors, u) :
    let Δ := (∑ d ∈ (p * m).properDivisors, d) - p * m
    (∃ U ⊆ (p * m).properDivisors, ∑ d ∈ U, d = p * m) ↔
      ∃ b ≤ Δ/p, (∃ V ⊆ m.properDivisors, ∑ v ∈ V, v = b) ∧
        ∃ U ⊆ (ordCompl[p] (p * m)).divisors, ∑ u ∈ U, u = Δ - p * b := by
  let Δ := (∑ d ∈ (p * m).properDivisors, d) - p * m
  change (∃ U ⊆ (p * m).properDivisors, ∑ d ∈ U, d = p * m) ↔
    ∃ b ≤ Δ/p, (∃ V ⊆ m.properDivisors, ∑ v ∈ V, v = b) ∧
      ∃ U ⊆ (ordCompl[p] (p * m)).divisors, ∑ u ∈ U, u = Δ - p * b
  rw [complement_iff _ _ ab, ←base_eq_divisors p m hp hm]
  change (∃ U ⊆ (p * m).properDivisors, ∑ d ∈ U, d = Δ) ↔ _
  rw [digit_sum p m _ hp.pos]
  constructor
  · rintro ⟨a, b, ha, hb, eq⟩
    have hle : b * p ≤ Δ := by rw [mul_comm b p, eq]; omega
    refine ⟨b, (Nat.le_div_iff_mul_le hp.pos).mpr hle, hb, ?_⟩
    simpa only [eq, Nat.add_sub_cancel] using ha
  · rintro ⟨b, hb, r, s⟩
    have h := (Nat.le_div_iff_mul_le hp.pos).mp hb
    rw [mul_comm b p] at h
    exact ⟨_, b, s, r, (Nat.sub_add_cancel h).symm⟩

private theorem central_coverage {n Δ : ℕ} (hn : 3 ≤ n) (he : 3 ≤ Δ)
    (htotal : Δ + n = ∑ d ∈ n.properDivisors, d)
    (filled : ¬ ∃ t : ℕ, 3 ≤ t ∧ 2 * t ≤ ∑ d ∈ n.properDivisors, d ∧
      ¬ ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = t) :
    ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = n := by
  by_cases small : n ≤ Δ
  · by_contra gap
    exact filled ⟨n, hn, by omega, gap⟩
  · apply (complement_iff _ _ (by omega : n ≤ ∑ d ∈ n.properDivisors, d)).mpr
    rw [← htotal, Nat.add_sub_cancel]
    by_contra gap
    exact filled ⟨Δ, he, by omega, gap⟩

/-- The excess of an odd integer never lies between two (inclusive) and
its least prime factor (exclusive). The first possible excess is two. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n →
    let Δ := (∑ d ∈ n.properDivisors, d) - n
    ¬ (2 ≤ Δ ∧ Δ < n.minFac)

/-- Below the largest prime, only divisors of its prime-free component can
contribute. It suffices to consider numbers with an interior subset-sum gap. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 0 < m →
    let n := p * m
    let w := ordCompl[p] n
    let S := ∑ d ∈ n.properDivisors, d
    let Δ := S - n
    (∀ q ∈ n.primeFactors, q ≤ p) → Odd n → n < S → 3 ≤ n.primeFactors.card →
    (∀ d ∈ n.properDivisors, ∑ x ∈ d.properDivisors, x < d) →
    (∃ t : ℕ, 3 ≤ t ∧ 2 * t ≤ S ∧ ¬ ∃ U ⊆ n.properDivisors, ∑ x ∈ U, x = t) →
    n.minFac ≤ Δ → Δ < p →
    ∃ U ⊆ w.divisors, ∑ x ∈ U, x = Δ

/-- When the prime-free component does not suffice, use a positive subset
sum of the smaller cofactor m and represent the remainder in the first layer. -/
def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → 0 < m →
    let n := p * m
    let w := ordCompl[p] n
    let S := ∑ d ∈ n.properDivisors, d
    let Δ := S - n
    (∀ q ∈ n.primeFactors, q ≤ p) → Odd n → n < S → 3 ≤ n.primeFactors.card →
    (∀ d ∈ n.properDivisors, ∑ x ∈ d.properDivisors, x < d) →
    (∃ t : ℕ, 3 ≤ t ∧ 2 * t ≤ S ∧ ¬ ∃ U ⊆ n.properDivisors, ∑ x ∈ U, x = t) →
    p ≤ Δ → (¬ ∃ U ⊆ w.divisors, ∑ x ∈ U, x = Δ) →
    ∃ b : ℕ, 0 < b ∧ b ≤ Δ/p ∧ (∃ V ⊆ m.properDivisors, ∑ v ∈ V, v = b) ∧
      ∃ U ⊆ w.divisors, ∑ u ∈ U, u = Δ - p * b

theorem main : H1 → H2 → H3 → OMA.R_oeis_a122036_R1.H3 := by
  intro noGap low high n odd ab card deficient
  have hn1 : n ≠ 1 := by rintro rfl; simp at card
  have hn3 : 3 ≤ n := by
    obtain ⟨s, hs⟩ := odd
    omega
  let Δ := (∑ d ∈ n.properDivisors, d) - n
  have hx : 0 < Δ := Nat.sub_pos_of_lt ab
  have total : Δ + n=∑ d ∈ n.properDivisors, d := Nat.sub_add_cancel ab.le
  by_cases one : Δ = 1
  · apply (complement_iff _ _ ab.le).mpr
    have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    exact ⟨{1}, singleton_subset_iff.mpr h1, by simpa using one.symm⟩
  have least : n.minFac ≤ Δ := by
    by_contra! lt
    exact noGap n odd ⟨by omega, lt⟩
  have oddLeast := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.minFac_dvd n))
  have twoLeast := (Nat.minFac_prime hn1).two_le
  have e3 : 3 ≤ Δ := by omega
  by_cases gap : ∃ t : ℕ, 3 ≤ t ∧ 2 * t ≤ ∑ d ∈ n.properDivisors, d ∧ ¬ (∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = t)
  · have ne : n.primeFactors.Nonempty := card_pos.mp (by omega)
    let p := n.primeFactors.max' ne
    have pmem : p ∈ n.primeFactors := n.primeFactors.max'_mem ne
    have largest (q) (hq : q ∈ n.primeFactors) : q ≤ p := n.primeFactors.le_max' q hq
    have pp := Nat.prime_of_mem_primeFactors pmem
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors pmem
    have mpos : 0 < m := by by_contra! z; simp [show m = 0 by omega] at hm; omega
    dsimp only [Δ] at least
    rw [hm] at ab gap largest odd card deficient least ⊢
    let e := (∑ u ∈ (p * m).properDivisors, u) - p * m
    let w := ordCompl[p] (p * m)
    apply (residue_test p m pp mpos ab.le).mpr
    by_cases hit : ∃ U ⊆ w.divisors, ∑ u ∈ U, u = e
    · exact ⟨0, Nat.zero_le _, ⟨∅, empty_subset _, by simp⟩, by simpa using hit⟩
    · by_cases below : e < p
      · exact (hit (low p m pp mpos largest odd ab card deficient gap least below)).elim
      · obtain ⟨b, _, bound, left, right⟩ := high p m pp mpos largest odd ab card deficient gap
          (le_of_not_gt below) hit
        exact ⟨b, bound, left, right⟩
  · exact central_coverage hn3 e3 total gap

end OMA.R_oeis_a122036_R1_H3_R1
