import OMAStatements.S_oeis_a374575

-- Reduction oeis-a374575.R1 of A374575: Lexicographically earliest infinite sequence of distinct positive integers having the property that for any triple i,j,k of consec
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a374575_R1

open OMA.S_oeis_a374575 (a next rad terms)

/-- Every nontrivial prime factor pattern is compatible with the last two terms
at arbitrarily late stages. This condition ignores whether a value is fresh. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ bound : ℕ, ∃ i : ℕ, bound ≤ i ∧
    Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) k ∧
    ∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
      (terms i).getD ((terms i).length - 1) 0 * k) = primorial m

/-- If a prime is eligible while a smaller prime is still unused, some
smaller fresh value must also be eligible. -/
def H2 : Prop :=
  ∀ i p q : ℕ, p.Prime → q.Prime → p < q → p ∉ terms i → q ∉ terms i →
    Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) q →
    (∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
      (terms i).getD ((terms i).length - 1) 0 * q) = primorial m) →
    ∃ k : ℕ, k < q ∧ 0 < k ∧ k ∉ terms i ∧
      Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) k ∧
      ∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
        (terms i).getD ((terms i).length - 1) 0 * k) = primorial m

lemma terms_length' (i : ℕ) : (terms i).length = i + 2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [terms, List.length_append, List.length_singleton, ih]

lemma terms_read_stable' {i j t : ℕ} (hij : i ≤ j) (ht : t < i + 2) :
    (terms j).getD t 0 = (terms i).getD t 0 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [terms, List.getD_append _ _ _ _ (by rw [terms_length']; omega)]
      exact ih h
    · have : i = j + 1 := by omega
      subst i
      rfl

lemma a_read' (i m : ℕ) (hm : 1 ≤ m) (hb : m ≤ i + 2) :
    (terms i).getD (m - 1) 0 = a m := by
  unfold a
  by_cases h : m ≤ i
  · exact terms_read_stable' h (by omega)
  · exact (terms_read_stable' (i := i) (j := m) (t := m - 1) (by omega) (by omega)).symm

lemma a_next' (i : ℕ) : a (i + 3) = next (terms i) := by
  rw [← a_read' (i + 1) (i + 3) (by omega) (by omega)]
  rw [terms, List.getD_append_right _ _ _ _ (by rw [terms_length']; omega), terms_length']
  simp

lemma mem_terms_a' {p i : ℕ} (hp : p ∈ terms i) :
    ∃ m, 1 ≤ m ∧ m ≤ i + 2 ∧ a m = p := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
  have bound : j + 1 ≤ i + 2 := by rw [← terms_length']; omega
  refine ⟨j + 1, by omega, bound, ?_⟩
  rw [← a_read' i (j + 1) (by omega) bound, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj]
  exact he

lemma exists_legal_large (u v bound : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ∃ k, bound < k ∧ 0 < k ∧ Nat.Coprime v k ∧ ∃ m, rad (u * v * k) = primorial m := by
  obtain ⟨q, hq, primeq⟩ := Nat.exists_infinite_primes (max (u * v) bound + 1)
  have hprod : u * v < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hq
  have hbound : bound < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hq
  let S := Nat.primesLE q \ (u * v).primeFactors
  let k := S.prod id
  have pf : k.primeFactors = S := by
    apply Nat.primeFactors_prod
    intro p hp
    exact Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hmq : q ∈ S := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨le_rfl, primeq⟩,
      fun h => (not_le_of_gt hprod) (Nat.le_of_mem_primeFactors h)⟩
  have qlek : q ≤ k := Nat.le_of_mem_primeFactors (pf ▸ hmq)
  have hk : 0 < k := primeq.pos.trans_le qlek
  have sub : (u * v).primeFactors ⊆ Nat.primesLE q := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hprod.le, Nat.prime_of_mem_primeFactors hp⟩
  refine ⟨k, hbound.trans_le qlek, hk, ?_, q, ?_⟩
  · apply (Nat.disjoint_primeFactors hv.ne' hk.ne').mp
    rw [pf, Finset.disjoint_left]
    intro p hvp hSp
    have hp : p ∈ (u * v).primeFactors := by
      rw [Nat.primeFactors_mul hu.ne' hv.ne']
      exact Finset.mem_union_right _ hvp
    exact (Finset.mem_sdiff.mp hSp).2 hp
  · rw [rad, Nat.primeFactors_mul (Nat.mul_pos hu hv).ne' hk.ne', pf,
      Finset.union_sdiff_of_subset sub, primorial_eq_prod_primesLE]
    rfl

lemma legal_in_prefix (i : ℕ) (positive : ∀ x ∈ terms i, 0 < x) :
    Set.Nonempty {k | 0 < k ∧ k ∉ terms i ∧
      Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) k ∧
      ∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
        (terms i).getD ((terms i).length - 1) 0 * k) = primorial m} := by
  let L := terms i
  have llen : 2 ≤ L.length := by change 2 ≤ (terms i).length; rw [terms_length']; omega
  have hp (n : ℕ) (hn : n < L.length) : 0 < L.getD n 0 := by
    rw [List.getD_eq_getElem _ _ hn]
    exact positive _ (List.getElem_mem hn)
  obtain ⟨k, hk, pos, co, rad_eq⟩ := exists_legal_large
    (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) L.sum
    (hp _ (by omega)) (hp _ (by omega))
  exact ⟨k, pos, fun mem => (not_le_of_gt hk) (List.le_sum_of_mem mem), co, rad_eq⟩

lemma terms_pos (i : ℕ) : ∀ x ∈ terms i, 0 < x := by
  induction i with
  | zero =>
    intro x hx
    simp [terms] at hx
    omega
  | succ i ih =>
    have h := Nat.sInf_mem (legal_in_prefix i ih)
    intro x hx
    rw [terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · subst x
      exact h.1

lemma next_legal (i : ℕ) :
    0 < next (terms i) ∧ next (terms i) ∉ terms i ∧
    Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) (next (terms i)) ∧
    ∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
      (terms i).getD ((terms i).length - 1) 0 * next (terms i)) = primorial m :=
  Nat.sInf_mem (legal_in_prefix i (terms_pos i))

lemma terms_nodup (i : ℕ) : (terms i).Nodup := by
  induction i with
  | zero => simp [terms]
  | succ i ih =>
    rw [terms, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    exact (next_legal i).2.1 ((heq.trans hy) ▸ hx)

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  have hi : n - 1 < (terms n).length := by rw [terms_length']; omega
  rw [a, List.getD_eq_getElem _ _ hi]
  exact terms_pos n _ (List.getElem_mem hi)

lemma a_injOn : Set.InjOn a {n | 1 ≤ n} := by
  intro m hm n hn heq
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  let k := max m n
  have hmk : m ≤ k := Nat.le_max_left ..
  have hnk : n ≤ k := Nat.le_max_right ..
  have hm' : m - 1 < (terms k).length := by rw [terms_length']; omega
  have hn' : n - 1 < (terms k).length := by rw [terms_length']; omega
  have hrm := a_read' k m hm (by omega)
  have hrn := a_read' k n hn (by omega)
  have he : m - 1 = n - 1 :=
    (List.getD_inj hm' hn' (terms_nodup k)).mp (hrm.trans (heq.trans hrn.symm))
  omega

lemma greedy_le {i k : ℕ} (pos : 0 < k) (fresh : k ∉ terms i)
    (coprime : Nat.Coprime ((terms i).getD ((terms i).length - 1) 0) k)
    (primorialRad : ∃ m, rad ((terms i).getD ((terms i).length - 2) 0 *
      (terms i).getD ((terms i).length - 1) 0 * k) = primorial m) : next (terms i) ≤ k :=
  Nat.sInf_le ⟨pos, fresh, coprime, primorialRad⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374575.main := by
  intro recurring blockers
  refine ⟨⟨fun _ hn => a_pos hn, a_injOn, ?_⟩, ?_⟩
  · intro k hk
    change 1 ≤ k at hk
    change ∃ i : ℕ, 1 ≤ i ∧ a i = k
    by_cases one : k = 1
    · exact ⟨1, by decide, by simp [one, a, terms]⟩
    by_contra! absent
    have missing (i : ℕ) : k ∉ terms i := by
      intro member
      obtain ⟨j, hj, _, value⟩ := mem_terms_a' member
      exact absent j hj value
    have injective : Function.Injective (fun i : ℕ => a (i + 3)) := by
      intro i j equal
      have indices := a_injOn (show 1 ≤ i + 3 by omega)
        (show 1 ≤ j + 3 by omega) equal
      omega
    have small : {i : ℕ | a (i + 3) ≤ k}.Finite :=
      (Set.finite_le_nat k).preimage injective.injOn
    obtain ⟨bound, hbound⟩ := small.bddAbove
    obtain ⟨i, hi, coprime, primorialRad⟩ := recurring k (by omega) (bound + 1)
    have le : a (i + 3) ≤ k := by
      rw [a_next']
      exact greedy_le (by omega) (missing i) coprime primorialRad
    have := hbound le
    omega
  · intro m n hm hn hpm hpn increasing
    by_contra! reverseIndex
    have hn3 : 3 ≤ n := by
      by_contra! small
      interval_cases n
      · have first : a 1 = 1 := by simp [a, terms]
        rw [first] at hpn
        exact Nat.not_prime_one hpn
      · have second : a 2 = 2 := by simp [a, terms]
        rw [second] at increasing
        exact (not_lt_of_ge hpm.two_le) increasing
    let i := n - 3
    have ni : i + 3 = n := by dsimp [i]; omega
    have selected : next (terms i) = a n := by rw [← a_next', ni]
    have fresh : a m ∉ terms i := by
      intro member
      obtain ⟨j, hj, upper, value⟩ := mem_terms_a' member
      have indices := a_injOn hj hm value
      omega
    have legal := next_legal i
    rw [selected] at legal
    obtain ⟨k, hk, pos, unused, coprime, primorialRad⟩ :=
      blockers i (a m) (a n) hpm hpn increasing fresh legal.2.1 legal.2.2.1 legal.2.2.2
    have tooSmall := greedy_le pos unused coprime primorialRad
    rw [selected] at tooSmall
    omega

end OMA.R_oeis_a374575_R1
