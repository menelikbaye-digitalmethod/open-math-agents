import OMAStatements.S_oeis_a284049
import Mathlib
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Normed

section

namespace C1.A284049

open OMA.S_oeis_a284049

private def admissible (L : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ L ∧ IsPrimePow (m + L.getLastD 0)}

private theorem le_sum_of_member {x : ℕ} {L : List ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons, List.sum_cons] at hx ⊢
      rcases hx with rfl | hx
      · omega
      · have := ih hx
        omega

private theorem admissible_nonempty (L : List ℕ) : (admissible L).Nonempty := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (L.sum + L.getLastD 0 + 1)
  refine ⟨p - L.getLastD 0, ?_, ?_, ?_⟩
  · omega
  · intro h
    have := le_sum_of_member h
    omega
  · rw [Nat.sub_add_cancel (by omega : L.getLastD 0 ≤ p)]
    exact hprime.isPrimePow

private theorem next_mem (L : List ℕ) : next L ∈ admissible L :=
  Nat.sInf_mem (admissible_nonempty L)

private theorem next_le {L : List ℕ} {m : ℕ} (hm : m ∈ admissible L) : next L ≤ m :=
  Nat.sInf_le hm

theorem a_succ_succ (n : ℕ) : a (n + 2) = next (terms n) := by
  change (terms (n + 2 - 1)).getLastD 0 = _
  rw [show n + 2 - 1 = n + 1 by omega, terms]
  simp

theorem a_mem_terms {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) : a i ∈ terms n := by
  induction n with
  | zero =>
      have : i = 1 := by omega
      subst i
      simp [a, terms]
  | succ n ih =>
      rw [terms, List.mem_append]
      by_cases h : i = n + 2
      · subst i
        right
        rw [a_succ_succ]
        simp
      · exact Or.inl (ih (by omega))

theorem a_inj_on_positive {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  suffices hne : ∀ {x y : ℕ}, 1 ≤ x → x < y → a x ≠ a y by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hne hi hij h).elim
    · exact hij
    · exact (hne hj hji h.symm).elim
  intro x y hx hxy eq
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n + 2 := ⟨y - 2, by omega⟩
  have hxmem := a_mem_terms (n := n) hx (by omega)
  rw [eq, a_succ_succ] at hxmem
  exact (next_mem (terms n)).2.1 hxmem

theorem consecutive_prime_power (n : ℕ) : IsPrimePow (a (n + 2) + a (n + 1)) := by
  rw [a_succ_succ]
  have hn : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  simpa only [a, hn] using (next_mem (terms n)).2.2

private theorem index_of_mem_terms {x n : ℕ} (hx : x ∈ terms n) :
    ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  induction n with
  | zero =>
      change x ∈ ([1] : List ℕ) at hx
      simp only [List.mem_singleton] at hx
      exact ⟨1, by omega, by omega, hx.symm⟩
  | succ n ih =>
      rw [terms, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · obtain ⟨i, hi, hin, hix⟩ := ih hx
        exact ⟨i, hi, by omega, hix⟩
      · exact ⟨n + 2, by omega, by omega, (a_succ_succ n).trans hx.symm⟩

private theorem eventually_gt (bound : ℕ) : ∃ n, ∀ j, n ≤ j → bound < a (j + 1) := by
  induction bound with
  | zero =>
      refine ⟨0, ?_⟩
      intro j _
      cases j with
      | zero => decide
      | succ j =>
          change 0 < a (j + 2)
          rw [a_succ_succ]
          exact (next_mem (terms j)).1
  | succ bound ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases h : ∃ k : ℕ, a (k + 1) = bound + 1
      · obtain ⟨k, hk⟩ := h
        refine ⟨max n (k + 1), ?_⟩
        intro j hj
        have hgt := hn j (by omega)
        have hne : a (j + 1) ≠ bound + 1 := by
          intro hj'
          have hindex := a_inj_on_positive (i := j + 1) (j := k + 1)
            (by omega) (by omega) (hj'.trans hk.symm)
          omega
        omega
      · refine ⟨n, ?_⟩
        intro j hj
        have hgt := hn j hj
        have hne : a (j + 1) ≠ bound + 1 := fun hj' => h ⟨j, hj'⟩
        omega

private theorem next_lt_omitted_of_admissible {m j : ℕ} (hm : 0 < m)
    (hmissing : ∀ i, 1 ≤ i → a i ≠ m) (hsum : IsPrimePow (m + a (j + 1))) :
    a (j + 2) < m := by
  have hunused : m ∉ terms j := by
    intro hmem
    obtain ⟨i, hi, _, him⟩ := index_of_mem_terms hmem
    exact hmissing i hi him
  have hcand : m ∈ admissible (terms j) := ⟨hm, hunused, by simpa [a] using hsum⟩
  apply lt_of_le_of_ne _ (hmissing (j + 2) (by omega))
  simpa only [a_succ_succ] using next_le hcand

theorem omitted_limits_admissible_positions {m : ℕ} (hm : 0 < m)
    (hmissing : ∀ i, 1 ≤ i → a i ≠ m) (S : Finset ℕ)
    (hS : ∀ j ∈ S, IsPrimePow (m + a (j + 1))) : S.card ≤ m - 1 := by
  have hmaps : Set.MapsTo (fun j => a (j + 2)) (S : Set ℕ) (Finset.Ico 1 m : Set ℕ) := by
    intro j hj
    refine Finset.mem_Ico.mpr ⟨?_, next_lt_omitted_of_admissible hm hmissing (hS j hj)⟩
    change 1 ≤ a (j + 2)
    rw [a_succ_succ]
    exact (next_mem (terms j)).1
  have hinj : Set.InjOn (fun j => a (j + 2)) (S : Set ℕ) := by
    intro i _ j _ hij
    have he := a_inj_on_positive (i := i + 2) (j := j + 2) (by omega) (by omega) hij
    omega
  simpa using Finset.card_le_card_of_injOn (fun j => a (j + 2)) hmaps hinj

private noncomputable def visitIndex (x : ℕ) : ℕ := sInf {j : ℕ | a (j + 1) = x}

private theorem visitIndex_eq {x : ℕ} (hx : ∃ i, 1 ≤ i ∧ a i = x) :
    a (visitIndex x + 1) = x := by
  obtain ⟨i, hi, hix⟩ := hx
  have hnonempty : ({j : ℕ | a (j + 1) = x} : Set ℕ).Nonempty := by
    refine ⟨i - 1, ?_⟩
    change a (i - 1 + 1) = x
    rwa [show i - 1 + 1 = i by omega]
  exact Nat.sInf_mem hnonempty

theorem omitted_limits_visited_neighbors {m : ℕ} (hm : 0 < m)
    (hmissing : ∀ i, 1 ≤ i → a i ≠ m) (S : Finset ℕ)
    (hS : ∀ x ∈ S, IsPrimePow (m + x))
    (hvisited : ∀ x ∈ S, ∃ i, 1 ≤ i ∧ a i = x) : S.card ≤ m - 1 := by
  have hindex {x : ℕ} (hx : x ∈ S) : a (visitIndex x + 1) = x :=
    visitIndex_eq (hvisited x hx)
  have hinj : Set.InjOn visitIndex (S : Set ℕ) := by
    intro x hx y hy hxy
    calc
      x = a (visitIndex x + 1) := (hindex hx).symm
      _ = a (visitIndex y + 1) := by rw [hxy]
      _ = y := hindex hy
  rw [← Finset.card_image_iff.mpr hinj]
  apply omitted_limits_admissible_positions hm hmissing
  intro j hj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
  rw [hindex hx]
  exact hS x hx

theorem successor_small_of_many_common_neighbors {m j B : ℕ} (hm : 0 < m)
    (hmissing : ∀ i, 1 ≤ i → a i ≠ m) (S : Finset ℕ) (hcard : m ≤ S.card)
    (hS : ∀ x ∈ S,
      0 < x ∧ x ≤ B ∧ IsPrimePow (m + x) ∧ IsPrimePow (x + a (j + 1))) :
    a (j + 2) ≤ B := by
  by_contra! hlarge
  have hvisited (x : ℕ) (hx : x ∈ S) : ∃ i, 1 ≤ i ∧ a i = x := by
    by_contra! hxmissing
    obtain ⟨hxpos, hxB, _, hxsum⟩ := hS x hx
    have hlt := next_lt_omitted_of_admissible hxpos hxmissing hxsum
    omega
  have hle := omitted_limits_visited_neighbors hm hmissing S
    (fun x hx => (hS x hx).2.2.1) hvisited
  omega

theorem successor_small_of_many_prime_pairs {m j B : ℕ} (hm : 0 < m)
    (hmissing : ∀ i, 1 ≤ i → a i ≠ m) (hmx : m ≤ a (j + 1))
    (Q : Finset ℕ) (hcard : 2 * m ≤ Q.card)
    (hQ : ∀ q ∈ Q, q ≤ B ∧ q.Prime ∧ (q + (a (j + 1) - m)).Prime) :
    a (j + 2) ≤ B := by
  let S := Q.filter (fun q => m < q)
  have hsmall : Q.filter (fun q => ¬m < q) ⊆ Finset.Icc 1 m := by
    intro q hq
    obtain ⟨hqQ, hqm⟩ := Finset.mem_filter.mp hq
    have hpos := (hQ q hqQ).2.1.pos
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsmallcard : (Q.filter (fun q => ¬m < q)).card ≤ m := by
    simpa using Finset.card_le_card hsmall
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => m < q)
  change S.card + (Q.filter (fun q => ¬m < q)).card = Q.card at hsplit
  have hinj : Set.InjOn (fun q : ℕ => q - m) (S : Set ℕ) := by
    intro q hq r hr he
    have hqm := (Finset.mem_filter.mp hq).2
    have hrm := (Finset.mem_filter.mp hr).2
    change q - m = r - m at he
    omega
  apply successor_small_of_many_common_neighbors hm hmissing (S.image fun q => q - m)
  · rw [Finset.card_image_iff.mpr hinj]
    omega
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hqQ, hqm⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqB, hqprime, hpair⟩ := hQ q hqQ
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simpa only [show m + (q - m) = q by omega] using hqprime.isPrimePow
    · simpa only [show q - m + a (j + 1) = q + (a (j + 1) - m) by omega]
        using hpair.isPrimePow

noncomputable def visitedBelow (B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 B).filter fun x => ∃ i, 1 ≤ i ∧ a i = x

private theorem mem_visitedBelow {B x : ℕ} :
    x ∈ visitedBelow B ↔ 1 ≤ x ∧ x ≤ B ∧ ∃ i, 1 ≤ i ∧ a i = x := by
  classical
  simp only [visitedBelow, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem card_visitedBelow_le_of_small_successors {X B : ℕ} (E : Finset ℕ)
    (hsmall : ∀ j, a (j + 1) ∈ visitedBelow X → a (j + 1) ∉ E → a (j + 2) ≤ B) :
    (visitedBelow X).card ≤ (visitedBelow B).card + E.card := by
  let S := visitedBelow X \ E
  let successor (x : ℕ) := a (visitIndex x + 2)
  have hindex {x : ℕ} (hx : x ∈ S) : a (visitIndex x + 1) = x :=
    visitIndex_eq (mem_visitedBelow.mp (Finset.mem_sdiff.mp hx).1).2.2
  have hmaps : Set.MapsTo successor (S : Set ℕ) (visitedBelow B : Set ℕ) := by
    intro x hx
    obtain ⟨hxX, hxE⟩ := Finset.mem_sdiff.mp hx
    have hB : successor x ≤ B := by
      apply hsmall (visitIndex x) <;> rw [hindex hx] <;> assumption
    have hpos : 1 ≤ successor x := by
      change 0 < a (visitIndex x + 2)
      rw [a_succ_succ]
      exact (next_mem (terms (visitIndex x))).1
    exact mem_visitedBelow.mpr ⟨hpos, hB, visitIndex x + 2, by omega, rfl⟩
  have hinj : Set.InjOn successor (S : Set ℕ) := by
    intro x hx y hy hxy
    have he := a_inj_on_positive (i := visitIndex x + 2) (j := visitIndex y + 2)
      (by omega) (by omega) hxy
    have hi : visitIndex x = visitIndex y := by omega
    rw [← hindex hx, ← hindex hy, hi]
  have hS := Finset.card_le_card_of_injOn successor hmaps hinj
  have hE := Finset.card_le_card
    (Finset.inter_subset_right : visitedBelow X ∩ E ⊆ E)
  have hsplit := Finset.card_sdiff_add_card_inter (visitedBelow X) E
  change S.card + (visitedBelow X ∩ E).card = (visitedBelow X).card at hsplit
  omega

theorem card_visitedBelow_le_of_prime_pair_cover {X B : ℕ} (E : Finset ℕ)
    (hcover : ∀ x, 1 ≤ x → x ≤ X → x ∉ E →
      ∃ m : ℕ, 0 < m ∧ m ≤ x ∧ (∀ i, 1 ≤ i → a i ≠ m) ∧
        ∃ Q : Finset ℕ, 2 * m ≤ Q.card ∧
          ∀ q ∈ Q, q ≤ B ∧ q.Prime ∧ (q + (x - m)).Prime) :
    (visitedBelow X).card ≤ (visitedBelow B).card + E.card := by
  apply card_visitedBelow_le_of_small_successors E
  intro j hj hjE
  obtain ⟨hjpos, hjX, _⟩ := mem_visitedBelow.mp hj
  obtain ⟨m, hm, hmx, hmissing, Q, hcard, hQ⟩ := hcover _ hjpos hjX hjE
  exact successor_small_of_many_prime_pairs hm hmissing hmx Q hcard hQ

theorem le_card_visitedBelow_of_many_neighbors {B K : ℕ} (hB : 1 ≤ B)
    (hneighbors : ∀ x, 1 ≤ x → x ≤ B → ∃ S : Finset ℕ,
      K ≤ S.card ∧ ∀ y ∈ S, 0 < y ∧ y ≤ B ∧ IsPrimePow (y + x)) :
    K ≤ (visitedBelow B).card := by
  have hlength (j : ℕ) : (terms j).length = j + 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [terms, ih, Nat.add_assoc]
  have hprefix (j : ℕ) : j < K → 1 ≤ a (j + 1) ∧ a (j + 1) ≤ B := by
    induction j with
    | zero =>
        intro _
        change 1 ≤ 1 ∧ 1 ≤ B
        exact ⟨le_rfl, hB⟩
    | succ j ih =>
        intro hj
        have ⟨hxpos, hxB⟩ := ih (by omega)
        obtain ⟨S, hcard, hS⟩ := hneighbors _ hxpos hxB
        have hle := (terms j).toFinset_card_le
        rw [hlength] at hle
        obtain ⟨y, hy, hynot⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (terms j).toFinset.card < S.card by omega)
        obtain ⟨hypos, hyB, hysum⟩ := hS y hy
        have hcand : y ∈ admissible (terms j) :=
          ⟨hypos, fun hy' => hynot (List.mem_toFinset.mpr hy'), by simpa [a] using hysum⟩
        change 1 ≤ a (j + 2) ∧ a (j + 2) ≤ B
        rw [a_succ_succ]
        exact ⟨(next_mem (terms j)).1, (next_le hcand).trans hyB⟩
  have hmaps : Set.MapsTo (fun j => a (j + 1)) (Finset.range K : Set ℕ)
      (visitedBelow B : Set ℕ) := by
    intro j hj
    have ⟨hjpos, hjB⟩ := hprefix j (Finset.mem_range.mp hj)
    exact mem_visitedBelow.mpr ⟨hjpos, hjB, j + 1, by omega, rfl⟩
  have hinj : Set.InjOn (fun j => a (j + 1)) (Finset.range K : Set ℕ) := by
    intro i _ j _ hij
    have he := a_inj_on_positive (i := i + 1) (j := j + 1) (by omega) (by omega) hij
    omega
  simpa using Finset.card_le_card_of_injOn (fun j => a (j + 1)) hmaps hinj

theorem le_card_visitedBelow_of_prime_intervals {B K : ℕ} (hB : 1 ≤ B)
    (hprimes : ∀ x, 1 ≤ x → x ≤ B → ∃ P : Finset ℕ,
      K ≤ P.card ∧ ∀ p ∈ P, x < p ∧ p ≤ x + B ∧ p.Prime) :
    K ≤ (visitedBelow B).card := by
  apply le_card_visitedBelow_of_many_neighbors hB
  intro x hx hxB
  obtain ⟨P, hcard, hP⟩ := hprimes x hx hxB
  have hinj : Set.InjOn (fun p : ℕ => p - x) (P : Set ℕ) := by
    intro p hp q hq he
    have hp' := (hP p hp).1
    have hq' := (hP q hq).1
    change p - x = q - x at he
    omega
  refine ⟨P.image (fun p => p - x), ?_, ?_⟩
  · rwa [Finset.card_image_iff.mpr hinj]
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hpx, hpB, hp'⟩ := hP p hp
    refine ⟨by omega, by omega, ?_⟩
    simpa only [Nat.sub_add_cancel hpx.le] using hp'.isPrimePow

theorem omitted_forbids_all_late_sums {m : ℕ} (hm : 0 < m)
    (hmissing : ∀ j, 1 ≤ j → a j ≠ m) :
    ∃ n, ∀ j, n ≤ j → ¬ IsPrimePow (m + a (j + 1)) := by
  obtain ⟨n, hn⟩ := eventually_gt m
  refine ⟨n, ?_⟩
  intro j hnj hsum
  have hlt := next_lt_omitted_of_admissible hm hmissing hsum
  have hgt := hn (j + 1) (by omega)
  exact (not_lt_of_ge (Nat.le_of_lt hgt)) hlt

theorem omission_forces_opposite_parity_omission {m : ℕ} (hm : 0 < m)
    (hmissing : ∀ j, 1 ≤ j → a j ≠ m) (B : ℕ) :
    ∃ x, B < x ∧ x % 2 ≠ m % 2 ∧ ∀ j, 1 ≤ j → a j ≠ x := by
  obtain ⟨n, hn⟩ := omitted_forbids_all_late_sums hm hmissing
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max B (terms n).sum + m + 3)
  let x := p - m
  have hlarge : max B (terms n).sum < x := by
    dsimp [x]
    omega
  have hxsum : m + x = p := by
    dsimp [x]
    omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨x, by omega, by omega, ?_⟩
  intro j hj hjx
  by_cases h : j ≤ n + 1
  · have hmem := a_mem_terms hj h
    rw [hjx] at hmem
    have := le_sum_of_member hmem
    omega
  · have hforbid := hn (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, hjx, hxsum] at hforbid
    exact hforbid hp.isPrimePow

theorem omission_forces_arbitrarily_large_omissions {m : ℕ} (hm : 0 < m)
    (hmissing : ∀ j, 1 ≤ j → a j ≠ m) (B : ℕ) :
    ∃ x, B < x ∧ ∀ j, 1 ≤ j → a j ≠ x := by
  obtain ⟨x, hx, _, hxmissing⟩ := omission_forces_opposite_parity_omission hm hmissing B
  exact ⟨x, hx, hxmissing⟩

noncomputable def quadraticWeight (k : ℕ) : ℝ := (4 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2

private theorem quadraticWeight_pos (k : ℕ) : 0 < quadraticWeight k := by
  unfold quadraticWeight
  positivity

private theorem quadraticWeight_previous_le {k : ℕ} (hk : 1 ≤ k) :
    quadraticWeight k ≤ (3 / 4 : ℝ) * quadraticWeight (k + 1) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : ((k : ℝ) + 2) ^ 2 ≤ 3 * ((k : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  simp only [quadraticWeight, pow_succ (4 : ℝ) k, Nat.cast_add, Nat.cast_one]
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  rw [← mul_div_assoc, show (3 / 4 : ℝ) * ((4 : ℝ) ^ k * 4) = 3 * 4 ^ k by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (4 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2 ≤ (4 : ℝ) ^ k * (3 * ((k : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (3 * 4 ^ k) * ((k : ℝ) + 1) ^ 2 := by ring

private theorem impossible_geometric_visit_counts (A : ℕ → ℝ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (K : ℕ)
    (hupper : ∀ k, K ≤ k → A (k + 1) ≤ A k + C * quadraticWeight (k + 1))
    (hlower : ∀ k, K ≤ k → c * ((k : ℝ) + 1) * quadraticWeight k ≤ A k) : False := by
  let N := max 1 K
  let D := max (4 * C) (A N / quadraticWeight N)
  have hD : 4 * C ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := by linarith
  have hbound : ∀ k, N ≤ k → A k ≤ D * quadraticWeight k := by
    apply Nat.le_induction
    · exact (div_le_iff₀ (quadraticWeight_pos N)).mp (le_max_right _ _)
    · intro k hk ih
      have hkK : K ≤ k := (le_max_right 1 K).trans hk
      have hk₁ : 1 ≤ k := (le_max_left 1 K).trans hk
      have hdrop := mul_le_mul_of_nonneg_left (quadraticWeight_previous_le hk₁) hD₀
      have hstep : D * (3 / 4 : ℝ) + C ≤ D := by linarith
      calc
        A (k + 1) ≤ A k + C * quadraticWeight (k + 1) := hupper k hkK
        _ ≤ D * quadraticWeight k + C * quadraticWeight (k + 1) := add_le_add_left ih _
        _ ≤ (D * (3 / 4 : ℝ) + C) * quadraticWeight (k + 1) := by
          rw [add_mul, mul_assoc]
          exact add_le_add_left hdrop _
        _ ≤ D * quadraticWeight (k + 1) :=
          mul_le_mul_of_nonneg_right hstep (quadraticWeight_pos _).le
  obtain ⟨t, ht⟩ := exists_nat_gt (D / c)
  let k := max N t
  have hkN : N ≤ k := le_max_left _ _
  have hkK : K ≤ k := (le_max_right 1 K).trans hkN
  have ht' : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right N t)
  have hsmall := le_of_mul_le_mul_right ((hlower k hkK).trans (hbound k hkN))
    (quadraticWeight_pos k)
  have hlarge := (div_lt_iff₀ hc).mp ht
  have hcompare := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (k : ℝ) + 1 by linarith) hc.le
  linarith

/-- Prime differences with many representations below a quarter of the outer scale. -/
def PrimePairEstimate : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ k, K ≤ k →
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * quadraticWeight (k + 1) ∧
      ∀ d, 0 < d → d ≤ 4 ^ (k + 1) → d % 2 = 0 → d ∉ E →
        ∃ Q : Finset ℕ, M ≤ Q.card ∧ ∀ q ∈ Q, q ≤ 4 ^ k ∧ q.Prime ∧ (q + d).Prime

/-- A lower bound for the number of primes in intervals starting below their length. -/
def PrimeIntervalEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k, K ≤ k → ∃ J : ℕ,
    c * ((k : ℝ) + 1) * quadraticWeight k ≤ (J : ℝ) ∧
      ∀ x, 1 ≤ x → x ≤ 4 ^ k → ∃ P : Finset ℕ,
        J ≤ P.card ∧ ∀ p ∈ P, x < p ∧ p ≤ x + 4 ^ k ∧ p.Prime

private theorem one_le_quadraticWeight (k : ℕ) : 1 ≤ quadraticWeight (k + 1) := by
  induction k with
  | zero => norm_num [quadraticWeight]
  | succ k ih =>
      have hstep := quadraticWeight_previous_le (k := k + 1) (by omega)
      have hpos := quadraticWeight_pos (k + 1 + 1)
      linarith

theorem solution_of_prime_estimates (hpairs : PrimePairEstimate) (hintervals : PrimeIntervalEstimate) :
    type_of% @OMA.S_oeis_a284049.main := by
  refine ⟨fun _ _ hn hm h => a_inj_on_positive hn hm h, ?_⟩
  intro m hm
  by_contra! hmissing
  obtain ⟨v, hv, hpar, hvmissing⟩ := omission_forces_opposite_parity_omission hm hmissing 0
  let U := max m v
  obtain ⟨C, hC, K₁, hpairs⟩ := hpairs (2 * U)
  obtain ⟨c, hc, K₂, hintervals⟩ := hintervals
  let A (k : ℕ) : ℝ := (visitedBelow (4 ^ k)).card
  let K := max K₁ K₂
  apply impossible_geometric_visit_counts A (C := 2 * C + U) (c := c) (by positivity) hc K
  · intro k hk
    obtain ⟨E, hE, hgood⟩ := hpairs k ((le_max_left _ _).trans hk)
    let F := Finset.Icc 1 U ∪ (E.image (fun d => m + d) ∪ E.image (fun d => v + d))
    have hcard₀ : F.card ≤ U + 2 * E.card := by
      have hF := Finset.card_union_le (Finset.Icc 1 U)
        (E.image (fun d => m + d) ∪ E.image (fun d => v + d))
      have hU : (Finset.Icc 1 U).card = U := by simp
      have hsum := Finset.card_union_le (E.image (fun d => m + d)) (E.image (fun d => v + d))
      have hmE := Finset.card_image_le (s := E) (f := fun d => m + d)
      have hvE := Finset.card_image_le (s := E) (f := fun d => v + d)
      change F.card ≤ _ at hF
      omega
    have hcard : (F.card : ℝ) ≤ (2 * C + U) * quadraticWeight (k + 1) := by
      have hcard' : (F.card : ℝ) ≤ (U : ℝ) + 2 * (E.card : ℝ) := by exact_mod_cast hcard₀
      have hU := mul_le_mul_of_nonneg_left (one_le_quadraticWeight k)
        (by positivity : 0 ≤ (U : ℝ))
      nlinarith
    have hcover : (visitedBelow (4 ^ (k + 1))).card ≤ (visitedBelow (4 ^ k)).card + F.card := by
      apply card_visitedBelow_le_of_prime_pair_cover F
      intro x hx hxX hxF
      have hxU : U < x := by
        by_contra! h
        exact hxF (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hx, h⟩))
      have hseed (u : ℕ) (hu : 0 < u) (huU : u ≤ U) (hxu : x % 2 = u % 2)
          (humissing : ∀ i, 1 ≤ i → a i ≠ u)
          (himage : E.image (fun d => u + d) ⊆ F) :
          0 < u ∧ u ≤ x ∧ (∀ i, 1 ≤ i → a i ≠ u) ∧
            ∃ Q : Finset ℕ, 2 * u ≤ Q.card ∧
              ∀ q ∈ Q, q ≤ 4 ^ k ∧ q.Prime ∧ (q + (x - u)).Prime := by
        have hd : x - u ∉ E := by
          intro hdE
          apply hxF (himage (Finset.mem_image.mpr ⟨x - u, hdE, by omega⟩))
        obtain ⟨Q, hQ, hp⟩ := hgood (x - u) (by omega) (by omega) (by omega) hd
        exact ⟨hu, by omega, humissing, Q, by omega, hp⟩
      by_cases hxm : x % 2 = m % 2
      · refine ⟨m, hseed m hm (le_max_left _ _) hxm hmissing ?_⟩
        intro y hy
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hy)
      · have hxv : x % 2 = v % 2 := by omega
        refine ⟨v, hseed v hv (le_max_right _ _) hxv hvmissing ?_⟩
        intro y hy
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hy)
    calc
      A (k + 1) ≤ A k + (F.card : ℝ) := by
        change ((visitedBelow (4 ^ (k + 1))).card : ℝ) ≤
          ((visitedBelow (4 ^ k)).card : ℝ) + (F.card : ℝ)
        exact_mod_cast hcover
      _ ≤ A k + (2 * C + U) * quadraticWeight (k + 1) := add_le_add_right hcard _
  · intro k hk
    obtain ⟨J, hJ, hprimes⟩ := hintervals k ((le_max_right _ _).trans hk)
    have hpow : 1 ≤ (4 : ℕ) ^ k := Nat.pow_pos (by decide)
    have hlower := le_card_visitedBelow_of_prime_intervals hpow hprimes
    apply hJ.trans
    change (J : ℝ) ≤ ((visitedBelow (4 ^ k)).card : ℝ)
    exact_mod_cast hlower

private noncomputable def stepSum (n : ℕ) : ℕ := a (n + 2) + a (n + 1)

private theorem stepSum_rises_after (start : ℕ) :
    ∃ j, start ≤ j ∧ stepSum j < stepSum (j + 1) := by
  by_contra! h
  have hdecrease (j : ℕ) (hj : start ≤ j) : stepSum (j + 1) < stepSum j := by
    have hle := h j hj
    have hne : stepSum (j + 1) ≠ stepSum j := by
      intro he
      change a (j + 3) + a (j + 2) = a (j + 2) + a (j + 1) at he
      have ha : a (j + 3) = a (j + 1) := by omega
      have hi := a_inj_on_positive (by omega) (by omega) ha
      omega
    omega
  have hbound (k : ℕ) : stepSum (start + k) + k ≤ stepSum start := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk : stepSum (start + (k + 1)) < stepSum (start + k) := by
          rw [← Nat.add_assoc]
          exact hdecrease (start + k) (by omega)
        omega
  have := hbound (stepSum start + 1)
  omega

private theorem even_prime_power {s : ℕ} (h : IsPrimePow s) (he : s % 2 = 0) :
    ∃ k : ℕ, s = 2 ^ k := by
  obtain ⟨p, k, hp, _, hk⟩ := (isPrimePow_nat_iff s).mp h
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · exact ⟨k, hk.symm⟩
  · have ho : (p ^ k) % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]
      decide
    rw [hk] at ho
    omega

theorem parity_not_eventually_constant (r N : ℕ) : ∃ j, N ≤ j ∧ a (j + 1) % 2 ≠ r := by
  by_contra! htail
  let B : ℕ := max 2 (terms N).sum
  obtain ⟨K, hK⟩ := eventually_gt B
  obtain ⟨j, hj, hrise⟩ := stepSum_rises_after (max N K)
  have hN : N ≤ j := by omega
  have hw := hK j (by omega)
  let x := a (j + 2)
  have hs0 : stepSum j % 2 = 0 := by
    have h1 := htail j hN
    have h2 : a (j + 2) % 2 = r := by
      simpa only [Nat.add_assoc] using htail (j + 1) (by omega)
    change (a (j + 2) + a (j + 1)) % 2 = 0
    omega
  have hs1 : stepSum (j + 1) % 2 = 0 := by
    have h1 : a (j + 2) % 2 = r := by
      simpa only [Nat.add_assoc] using htail (j + 1) (by omega)
    have h2 : a (j + 3) % 2 = r := by
      simpa only [Nat.add_assoc] using htail (j + 2) (by omega)
    change (a (j + 3) + a (j + 2)) % 2 = 0
    omega
  obtain ⟨k, hk⟩ := even_prime_power (s := stepSum j) (consecutive_prime_power j) hs0
  obtain ⟨l, hl⟩ := even_prime_power (s := stepSum (j + 1))
    (consecutive_prime_power (j + 1)) hs1
  have hkl : k + 1 ≤ l := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show l ≤ k by omega)
    rw [hk, hl] at hrise
    omega
  have hdouble : 2 * stepSum j ≤ stepSum (j + 1) := by
    rw [hk, hl, ← Nat.mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hkl
  have hB : 2 ≤ B := le_max_left ..
  obtain ⟨p, hp, hxp, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (x + B) (by omega)
  let u := p - x
  have hu : B < u := by dsimp [u]; omega
  have hsum : u + x = p := Nat.sub_add_cancel (by omega)
  have hsmall : u < a (j + 3) := by
    change 2 * (x + a (j + 1)) ≤ a (j + 3) + x at hdouble
    omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hu_ne : u % 2 ≠ r := by
    have hx := htail (j + 1) (by omega)
    change x % 2 = r at hx
    omega
  have hunused : u ∉ terms (j + 1) := by
    intro hmem
    obtain ⟨i, hi, _, hiu⟩ := index_of_mem_terms hmem
    by_cases hiearly : i ≤ N + 1
    · have hu_mem := a_mem_terms hi hiearly
      rw [hiu] at hu_mem
      have := le_sum_of_member hu_mem
      have hsum_le : (terms N).sum ≤ B := le_max_right ..
      omega
    · have hlate := htail (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, hiu] at hlate
      exact hu_ne hlate
  have hu_admissible : u ∈ admissible (terms (j + 1)) := by
    refine ⟨by omega, hunused, ?_⟩
    change IsPrimePow (u + x)
    rw [hsum]
    exact hp.isPrimePow
  have hle := next_le hu_admissible
  have he : a (j + 3) = next (terms (j + 1)) := by
    simpa only [Nat.add_assoc] using a_succ_succ (j + 1)
  rw [← he] at hle
  exact (not_le_of_gt hsmall) hle

end C1.A284049

end

section

namespace C1.A284049

open Filter
open scoped Asymptotics

private def dyadicPrimes (n : ℕ) : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime

private theorem centralBinom_le_of_dyadicPrimes {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) *
      (2 * n) ^ (dyadicPrimes n).card := by
  let P := (Finset.range (2 * n + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let small := P.filter fun p => p ≤ 2 * n / 3
  have hprod : n.centralBinom = ∏ p ∈ P, f p := by
    calc
      _ = ∏ p ∈ Finset.range (2 * n + 1), f p := n.prod_pow_factorization_centralBinom.symm
      _ = _ := (Finset.prod_filter_of_ne (fun p _ hp => by
        by_contra! hnot
        exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hnot]))).symm
  have hlarge : ∏ p ∈ P.filter (fun p => ¬p ≤ 2 * n / 3), f p = ∏ p ∈ dyadicPrimes n, f p := by
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp2n⟩ := Finset.mem_Ioc.mp hpI
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hprime⟩, by omega⟩
    · intro p hp hpnot
      obtain ⟨hpP, hcut⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpR, hprime⟩ := Finset.mem_filter.mp hpP
      have hp2n : p ≤ 2 * n := by have := Finset.mem_range.mp hpR; omega
      have hpn : p ≤ n := by
        by_contra! h
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hp2n⟩, hprime⟩)
      have hfac := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn
        (show 2 * n < 3 * p by omega)
      simp [f, hfac]
  have hsmall : ∏ p ∈ small, f p ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not small (fun p => p ≤ (2 * n).sqrt)]
    apply mul_le_mul'
    · calc
        _ ≤ ∏ _p ∈ small.filter (fun p => p ≤ (2 * n).sqrt), 2 * n :=
          Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
        _ ≤ _ := by
          rw [Finset.prod_const]
          apply pow_right_mono₀ (by omega)
          have hsub : small.filter (fun p => p ≤ (2 * n).sqrt) ⊆ Finset.Icc 1 (2 * n).sqrt := by
            intro p hp
            obtain ⟨hpS, hpsqrt⟩ := Finset.mem_filter.mp hp
            have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
            exact Finset.mem_Icc.mpr ⟨hprime.pos, hpsqrt⟩
          simpa using Finset.card_le_card hsub
    · calc
        _ ≤ ∏ p ∈ small.filter (fun p => ¬p ≤ (2 * n).sqrt), p := by
          apply Finset.prod_le_prod'
          intro p hp
          obtain ⟨hpS, hpsqrt⟩ := Finset.mem_filter.mp hp
          have hpPrime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
          have hfac : n.centralBinom.factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hpsqrt))
          exact (pow_right_mono₀ hpPrime.pos hfac).trans (pow_one p).le
        _ ≤ primorial (2 * n / 3) := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpP, hpcut⟩ := Finset.mem_filter.mp hpS
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hpP).2⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.pos
        _ ≤ _ := primorial_le_four_pow _
  have hdyadic : ∏ p ∈ dyadicPrimes n, f p ≤ (2 * n) ^ (dyadicPrimes n).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 2 * n / 3), hlarge]
  exact mul_le_mul' hsmall hdyadic

private theorem exists_logarithmic_overhead_bound :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Real.log n + ((2 * n).sqrt : ℝ) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) / 8 := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 : ℝ) R)
  refine ⟨N, by exact_mod_cast (le_max_left (4 : ℝ) R).trans hN, ?_⟩
  intro n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 := (le_max_left (4 : ℝ) R).trans (hN.trans hn')
  let x : ℝ := 2 * (n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hRx : R ≤ x := by
    have hRn := (le_max_right (4 : ℝ) R).trans (hN.trans hn')
    dsimp [x]
    linarith
  have hlog : Real.log x ≤ (1 / 32 : ℝ) * √x := by
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.log_nonneg hx), abs_of_nonneg (Real.sqrt_nonneg x)] using hR x hRx
  have hsqrt : √x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  have hlogn : Real.log n ≤ (n : ℝ) / 16 := by
    calc
      _ ≤ Real.log x := Real.log_le_log (by linarith) (by dsimp [x]; linarith)
      _ ≤ (1 / 32 : ℝ) * √x := hlog
      _ ≤ (1 / 32 : ℝ) * x := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = _ := by dsimp [x]; ring
  have hp : ((2 * n).sqrt : ℝ) ≤ √x := by
    simpa [x] using Real.nat_sqrt_le_real_sqrt (a := 2 * n)
  have hmul : ((2 * n).sqrt : ℝ) * Real.log x ≤ (n : ℝ) / 16 := by
    calc
      _ ≤ √x * Real.log x := mul_le_mul_of_nonneg_right hp (Real.log_nonneg hx)
      _ ≤ √x * ((1 / 32 : ℝ) * √x) := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ = (1 / 32 : ℝ) * (√x) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith)]; dsimp [x]; ring
  linarith

private theorem dyadicPrime_count_lower :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) / 8 ≤ ((dyadicPrimes n).card : ℝ) * Real.log (2 * (n : ℝ)) := by
  obtain ⟨N, hN, hsmall⟩ := exists_logarithmic_overhead_bound
  refine ⟨N, hN, ?_⟩
  intro n hn
  have hn₄ : 4 ≤ n := hN.trans hn
  have hn₀ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt' := (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
    (Nat.mul_le_mul_left n (centralBinom_le_of_dyadicPrimes (by omega : 2 < n)))
  have hlt : (4 : ℝ) ^ n < (n : ℝ) * (((2 * (n : ℝ)) ^ (2 * n).sqrt *
      (4 : ℝ) ^ (2 * n / 3)) * (2 * (n : ℝ)) ^ (dyadicPrimes n).card) := by
    exact_mod_cast hlt'
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  have hfour : 1 ≤ Real.log 4 := by
    have htwo := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at *
    linarith
  have hc : (((2 * n / 3 : ℕ) : ℝ) * 3) ≤ 2 * (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2 * n) 3
  have hterm := mul_le_mul_of_nonneg_right
    (show ((2 * n / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * n by linarith) (by linarith : 0 ≤ Real.log 4)
  have hgap := mul_le_mul_of_nonneg_left hfour
    (by positivity : 0 ≤ (n : ℝ) / 3)
  linarith [hsmall n hn]

theorem prime_interval_estimate : PrimeIntervalEstimate := by
  obtain ⟨N, hN, hcount⟩ := dyadicPrime_count_lower
  have hpower : Tendsto (fun k : ℕ => (4 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hpower) (2 * N))
  refine ⟨1 / 64, by norm_num, K, ?_⟩
  intro k hk
  let B : ℕ := 4 ^ k
  have hBN : 2 * N ≤ B := hK k hk
  have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let r : ℝ := (B : ℝ) / (64 * ((k : ℝ) + 1))
  refine ⟨⌈r⌉₊, ?_, ?_⟩
  · have hEq : (1 / 64 : ℝ) * ((k : ℝ) + 1) * quadraticWeight k = r := by
      simp only [quadraticWeight, r, B, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hEq]
    exact Nat.le_ceil r
  · intro x hx hxB
    change x ≤ B at hxB
    let n := max x (B / 2)
    have hxn : x ≤ n := le_max_left _ _
    have hnB : n ≤ B := max_le hxB (Nat.div_le_self _ _)
    have hnN : N ≤ n := (show N ≤ B / 2 by omega).trans (le_max_right _ _)
    have hnxB : 2 * n ≤ x + B := by
      dsimp [n]
      omega
    refine ⟨dyadicPrimes n, Nat.ceil_le.mpr ?_, ?_⟩
    · have hB4n : B ≤ 4 * n := by
        have hh : B / 2 ≤ n := le_max_right _ _
        omega
      have hB4n' : (B : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hB4n
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnB' : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * ((k : ℝ) + 1) := by
        calc
          _ ≤ Real.log (2 * (B : ℝ)) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + (k : ℝ) * Real.log 4 := by
            simp only [B, Nat.cast_pow, Nat.cast_ofNat]
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          _ ≤ _ := by
            have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have hfour : Real.log 4 ≤ 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
              norm_num
              linarith
            have hk₀ : 0 ≤ (k : ℝ) := by positivity
            have hm := mul_le_mul_of_nonneg_left hfour hk₀
            linarith
      have h := hcount n hnN
      have h' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ((dyadicPrimes n).card : ℝ))
      dsimp [r]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    · intro p hp
      obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp2n⟩ := Finset.mem_Ioc.mp hpI
      exact ⟨hxn.trans_lt hpn, hp2n.trans hnxB, hpprime⟩

theorem solution_of_prime_pairs (hpairs : PrimePairEstimate) :
    type_of% @OMA.S_oeis_a284049.main :=
  solution_of_prime_estimates hpairs prime_interval_estimate

end C1.A284049

end

section

namespace C1.A284049

open MeasureTheory AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Torus := AddCircle (1 : ℝ)

noncomputable def trigSum (S : Finset ℤ) (w : ℤ → ℝ) (t : Torus) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * fourier i t

theorem continuous_trigSum (S : Finset ℤ) (w : ℤ → ℝ) : Continuous (trigSum S w) :=
  continuous_finsetSum S fun i _ => continuous_const.mul (map_continuous (fourier i))

/-- The coefficient of a product against a conjugate counts weighted differences. -/
theorem fourierCoeff_difference (S T : Finset ℤ) (w v : ℤ → ℝ) (d : ℤ) :
    fourierCoeff (fun t : Torus => trigSum S w t * conj (trigSum T v t)) d =
      ∑ i ∈ S, ∑ j ∈ T, if i - j = d then (w i : ℂ) * (v j : ℂ) else 0 := by
  let f (i j : ℤ) (t : Torus) : ℂ := ((w i : ℂ) * (v j : ℂ)) * fourier (i - j) t
  have hmul : (fun t : Torus => trigSum S w t * conj (trigSum T v t)) =
      ∑ i ∈ S, ∑ j ∈ T, f i j := by
    funext t
    simp only [trigSum, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  have hf (i j : ℤ) : Integrable (f i j) haarAddCircle :=
    (continuous_const.mul (map_continuous (fourier (i - j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hmul, fourierCoeff.sum S _ (fun i _ => integrable_finsetSum' T (fun j _ => hf i j))]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierCoeff.sum T _ (fun j _ => hf i j)]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change fourierCoeff (fun t : Torus => ((w i : ℂ) * (v j : ℂ)) * fourier (i - j) t) d = _
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases h : i - j = d
  · simp [Pi.single, h]
  · simp [Pi.single, h, Ne.symm h]

theorem fourierCoeff_difference_on_intervals (X L d : ℤ) (w v : ℤ → ℝ)
    (hd : 0 ≤ d) (hLX : L + d ≤ X) :
    fourierCoeff (fun t : Torus =>
      trigSum (Finset.Icc 1 X) w t * conj (trigSum (Finset.Icc 1 L) v t)) d =
      ∑ j ∈ Finset.Icc 1 L, (w (j + d) : ℂ) * (v j : ℂ) := by
  classical
  rw [fourierCoeff_difference, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hj
  have hmem : j + d ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (j + d)]
  · rw [if_pos (by omega : j + d - j = d)]
  · intro i _ hi
    rw [if_neg (show i - j ≠ d by omega)]
  · exact fun h => (h hmem).elim

theorem integral_trigSum_norm_sq (S : Finset ℤ) (w : ℤ → ℝ) :
    (∫ t : Torus, ‖trigSum S w t‖ ^ 2 ∂haarAddCircle) = ∑ i ∈ S, w i ^ 2 := by
  have h := fourierCoeff_difference S S w w 0
  have hdiag : (∑ i ∈ S, ∑ j ∈ S, if i - j = 0 then (w i : ℂ) * (w j : ℂ) else 0) =
      ∑ i ∈ S, (w i : ℂ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hj
      simp [sub_eq_zero, Ne.symm hj]
    · exact fun h => (h hi).elim
  rw [hdiag, fourierCoeff] at h
  simpa only [neg_zero, fourier_zero, one_smul, Complex.mul_conj, ← Complex.sq_norm,
    integral_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_inj] using h

/-- Any finite set of large coefficients is bounded by the squared integral norm. -/
theorem fourierCoeff_exception_bound {f : Torus → ℂ} (hf : MemLp f 2 haarAddCircle)
    (E : Finset ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ d ∈ E, ε ≤ ‖fourierCoeff f d‖) :
    (E.card : ℝ) * ε ^ 2 ≤ ∫ t : Torus, ‖f t‖ ^ 2 ∂haarAddCircle := by
  let g := hf.toLp f
  have hcoe : (g : Torus → ℂ) =ᵐ[haarAddCircle] f := hf.coeFn_toLp
  have hcoeff (d : ℤ) : fourierCoeff g d = fourierCoeff f d :=
    congrFun (fourierCoeff_congr_ae hcoe) d
  have hnorm : (∫ t : Torus, ‖g t‖ ^ 2 ∂haarAddCircle) =
      ∫ t : Torus, ‖f t‖ ^ 2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hcoe] with t ht
    rw [ht]
  calc
    (E.card : ℝ) * ε ^ 2 = ∑ d ∈ E, ε ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ d ∈ E, ‖fourierCoeff g d‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hcoeff]
      gcongr
      exact hE d hd
    _ ≤ ∑' d : ℤ, ‖fourierCoeff g d‖ ^ 2 :=
      (hasSum_sq_fourierCoeff g).summable.sum_le_tsum E (fun _ _ => by positivity)
    _ = ∫ t : Torus, ‖f t‖ ^ 2 ∂haarAddCircle := (tsum_sq_fourierCoeff g).trans hnorm

/-- A uniform bound on the first factor controls the number of large minor-arc coefficients. -/
theorem minorArc_exception_bound {f g : Torus → ℂ} {minor : Set Torus}
    (hminor : MeasurableSet minor) (hf : AEStronglyMeasurable f haarAddCircle)
    (hg : MemLp g 2 haarAddCircle) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ minor, ‖f t‖ ≤ L) (E : Finset ℤ)
    (hE : ∀ d ∈ E,
      ε ≤ ‖fourierCoeff (minor.indicator fun t => f t * conj (g t)) d‖) :
    (E.card : ℝ) * ε ^ 2 ≤ L ^ 2 * ∫ t : Torus, ‖g t‖ ^ 2 ∂haarAddCircle := by
  let H := minor.indicator fun t => f t * conj (g t)
  have hnorm (t : Torus) : ‖H t‖ ≤ L * ‖g t‖ := by
    change ‖minor.indicator (fun s => f s * conj (g s)) t‖ ≤ L * ‖g t‖
    by_cases ht : t ∈ minor
    · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hgconj : AEStronglyMeasurable (fun t => conj (g t)) haarAddCircle :=
    Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hH : MemLp H 2 haarAddCircle :=
    MemLp.of_le_mul hg ((hf.mul hgconj).indicator hminor) (ae_of_all _ hnorm)
  refine (fourierCoeff_exception_bound hH E hε hE).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun t => sq_nonneg ‖H t‖
  · exact (hg.integrable_norm_pow' (p := 2)).const_mul _
  · apply ae_of_all
    intro t
    change ‖H t‖ ^ 2 ≤ L ^ 2 * ‖g t‖ ^ 2
    rw [← mul_pow]
    gcongr
    exact hnorm t

theorem minorArc_trigSum_exception_bound (S T : Finset ℤ) (w v : ℤ → ℝ) {minor : Set Torus}
    (hminor : MeasurableSet minor) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ minor, ‖trigSum S w t‖ ≤ L) (E : Finset ℤ)
    (hE : ∀ d ∈ E,
      ε ≤ ‖fourierCoeff (minor.indicator fun t => trigSum S w t * conj (trigSum T v t)) d‖) :
    (E.card : ℝ) * ε ^ 2 ≤ L ^ 2 * ∑ j ∈ T, v j ^ 2 := by
  have hf := (continuous_trigSum S w).aestronglyMeasurable (μ := haarAddCircle)
  have hg : MemLp (trigSum T v) 2 haarAddCircle :=
    (continuous_trigSum T v).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [integral_trigSum_norm_sq] using minorArc_exception_bound hminor hf hg hL hε hbound E hE

open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta

theorem sum_vonMangoldt_sq_le (N : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), (Λ j.toNat) ^ 2 ≤ (N : ℝ) * (Real.log N) ^ 2 := by
  calc
    _ ≤ ∑ _j ∈ Finset.Icc (1 : ℤ) (N : ℤ), (Real.log N) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have ⟨hj₁, hjN⟩ := Finset.mem_Icc.mp hj
      have hjpos : 0 < j.toNat := by omega
      have hle : j.toNat ≤ N := by omega
      have hlog := Real.log_le_log (by exact_mod_cast hjpos : 0 < (j.toNat : ℝ))
        (by exact_mod_cast hle : (j.toNat : ℝ) ≤ (N : ℝ))
      have hnonneg : 0 ≤ Λ j.toNat := ArithmeticFunction.vonMangoldt_nonneg
      gcongr
      exact ArithmeticFunction.vonMangoldt_le_log.trans hlog
    _ = _ := by simp [Int.card_Icc, nsmul_eq_mul]

theorem card_nonprime_prime_powers_le (X : ℕ) (H : Finset ℕ)
    (hH : ∀ n ∈ H, n ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime) :
    H.card ≤ (X.sqrt + 1) * (Nat.log 2 X + 1) := by
  let P := Finset.range (X.sqrt + 1) ×ˢ Finset.range (Nat.log 2 X + 1)
  have hsub : H ⊆ P.image (fun t : ℕ × ℕ => t.1 ^ t.2) := by
    intro n hn
    obtain ⟨hnX, hpow, hnp⟩ := hH n hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have h₁ : k = 1 := by omega
      have he : p = n := by simpa [h₁] using hpk
      exact hnp (he ▸ hp)
    have hpX : p ^ k ≤ X := hpk.le.trans hnX
    have hsqrt : p ≤ X.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk₂).trans hpX)
    have hlog : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans hpX)
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  calc
    H.card ≤ (P.image (fun t : ℕ × ℕ => t.1 ^ t.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = _ := by simp [P]

private def truncateArithmetic (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- Vaughan's identity with independent cutoffs for the Möbius and von Mangoldt functions. -/
theorem vaughan_identity (U V : ℕ) :
    let u := truncateArithmetic U (μ : ArithmeticFunction ℝ)
    let v := truncateArithmetic V Λ
    Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ := by
  dsimp only
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    Λ = truncateArithmetic V Λ + ((μ : ArithmeticFunction ℝ) * ζ) *
        (Λ - truncateArithmetic V Λ) := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
      ring
    _ = _ := by ring

end C1.A284049

end

section

namespace C1.A284049

open Filter MeasureTheory AddCircle
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def mangoldtDifference (L d : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 L, Λ q * Λ (q + d)

noncomputable def mangoldtSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun q => Λ q.toNat)

noncomputable def mangoldtProduct (T L : ℕ) (t : Torus) : ℂ :=
  mangoldtSum T t * conj (mangoldtSum L t)

theorem fourierCoeff_mangoldtProduct {T L d : ℕ} (hT : L + d ≤ T) :
    fourierCoeff (mangoldtProduct T L) (d : ℤ) = (mangoldtDifference L d : ℂ) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hI : (Finset.Icc 1 L).map e = Finset.Icc (1 : ℤ) (L : ℤ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      change (n : ℤ) ∈ Finset.Icc 1 (L : ℤ)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    · intro hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hq
      exact Finset.mem_map.mpr ⟨q.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Int.toNat_of_nonneg (by omega)⟩
  have h := fourierCoeff_difference_on_intervals (T : ℤ) (L : ℤ) (d : ℤ)
    (fun q => Λ q.toNat) (fun q => Λ q.toNat) (by positivity) (by exact_mod_cast hT)
  rw [← hI, Finset.sum_map, hI] at h
  have he (n : ℕ) : e n = (n : ℤ) := rfl
  simp only [he, ← Int.natCast_add, Int.toNat_natCast] at h
  unfold mangoldtProduct mangoldtSum
  rw [h, mangoldtDifference, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Complex.ofReal_mul, mul_comm]

private theorem fourierCoeff_indicator_compl {f : Torus → ℂ} (hf : Integrable f haarAddCircle)
    {A : Set Torus} (hA : MeasurableSet A) (d : ℤ) :
    fourierCoeff f d = fourierCoeff (A.indicator f) d + fourierCoeff (Aᶜ.indicator f) d := by
  have hs : f = A.indicator f + Aᶜ.indicator f := by
    funext t
    by_cases ht : t ∈ A <;> simp [ht]
  exact (congrArg (fun g => fourierCoeff g d) hs).trans
    (congrFun (fourierCoeff.add (hf.indicator hA) (hf.indicator hA.compl)) d)

private def primePairs (L d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun q => q.Prime ∧ (q + d).Prime

theorem mangoldtDifference_le {T L d : ℕ} (hT : L + d ≤ T) :
    mangoldtDifference L d ≤
      ((primePairs L d).card + 2 * ((T.sqrt + 1) * (Nat.log 2 T + 1)) : ℝ) * (Real.log T) ^ 2 := by
  classical
  let S := (Finset.Icc 1 L).filter fun q => IsPrimePow q ∧ IsPrimePow (q + d)
  let A := S.filter fun q => ¬q.Prime
  let B := S.filter fun q => ¬(q + d).Prime
  let H := (T.sqrt + 1) * (Nat.log 2 T + 1)
  have hA : A.card ≤ H := by
    apply card_nonprime_prime_powers_le
    intro q hq
    obtain ⟨hqS, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hpow, _⟩ := Finset.mem_filter.mp hqS
    have := (Finset.mem_Icc.mp hqL).2
    exact ⟨by omega, hpow, hqp⟩
  have hB : B.card ≤ H := by
    have hinj : Function.Injective (fun q : ℕ => q + d) := fun _ _ he => Nat.add_right_cancel he
    rw [← Finset.card_image_of_injective B hinj]
    apply card_nonprime_prime_powers_le
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hqS, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, _, hpow⟩ := Finset.mem_filter.mp hqS
    have := (Finset.mem_Icc.mp hqL).2
    exact ⟨by omega, hpow, hqp⟩
  have hS : S.card ≤ (primePairs L d).card + 2 * H := by
    have hsub : S ⊆ primePairs L d ∪ (A ∪ B) := by
      intro q hq
      by_cases hq₁ : q.Prime
      · by_cases hq₂ : (q + d).Prime
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hq₁, hq₂⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hq₂⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hq₁⟩))
    have hunion := Finset.card_union_le (primePairs L d) (A ∪ B)
    have hAB := Finset.card_union_le A B
    have hsubcard := Finset.card_le_card hsub
    omega
  have hrestrict : mangoldtDifference L d = ∑ q ∈ S, Λ q * Λ (q + d) := by
    symm
    apply Finset.sum_filter_of_ne
    intro q _ hq
    exact ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp fun hz => hq (by rw [hz, zero_mul]),
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp fun hz => hq (by rw [hz, mul_zero])⟩
  rw [hrestrict]
  calc
    ∑ q ∈ S, Λ q * Λ (q + d) ≤ ∑ _q ∈ S, (Real.log T) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have ⟨hqpos, hqL⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have hqT : q ≤ T := by omega
      have hqdT : q + d ≤ T := by omega
      have hq₁ : Λ q ≤ Real.log T := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (show 0 < q by omega)
        · exact_mod_cast hqT
      have hq₂ : Λ (q + d) ≤ Real.log T := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (show 0 < q + d by omega)
        · exact_mod_cast hqdT
      rw [pow_two]
      exact mul_le_mul hq₁ hq₂ ArithmeticFunction.vonMangoldt_nonneg
        (ArithmeticFunction.vonMangoldt_nonneg.trans hq₁)
    _ = (S.card : ℝ) * (Real.log T) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg _)

private theorem primePowerCount_le {T : ℕ} (hT : 4 ≤ T) :
    ((T.sqrt + 1) * (Nat.log 2 T + 1) : ℝ) ≤ 6 * √(T : ℝ) * Real.log T := by
  have hT' : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hone : 1 ≤ √(T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs := Real.nat_sqrt_le_real_sqrt (a := T)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfour : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hl : 1 ≤ Real.log T := hfour.trans (Real.log_le_log (by norm_num) hT')
  have hpow : (2 : ℝ) ^ (Nat.log 2 T) ≤ (T : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show T ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf' := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (Nat.log 2 T : ℝ))
  have hcount : (Nat.log 2 T : ℝ) + 1 ≤ 3 * Real.log T := by linarith
  calc
    _ ≤ (2 * √(T : ℝ)) * (3 * Real.log T) := by
      exact mul_le_mul (by linarith : (T.sqrt : ℝ) + 1 ≤ 2 * √(T : ℝ)) hcount
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem eventually_primePairs_of_mangoldt (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ L d, L + d ≤ T → c * (T : ℝ) ≤ mangoldtDifference L d →
      M ≤ (primePairs L d).card := by
  let δ : ℝ := c / (2 * ((M : ℝ) + 12))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 3 (by norm_num)).bound hδ
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 : ℝ) R)
  refine ⟨N, ?_⟩
  intro T hNT L d hLd hlow
  by_contra! hcount
  have hNT' : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hNT
  have hT' := (le_max_left (4 : ℝ) R).trans (hN.trans hNT')
  have hT : 4 ≤ T := by exact_mod_cast hT'
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hRT := (le_max_right (4 : ℝ) R).trans (hN.trans hNT')
  have hs : (Real.log T) ^ 3 ≤ δ * √(T : ℝ) := by
    have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl 3), abs_of_nonneg (Real.sqrt_nonneg _)] using hR (T : ℝ) hRT
  have hone : 1 ≤ √(T : ℝ) * Real.log T := by
    have hsqrt : 1 ≤ √(T : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlogfour : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    exact one_le_mul_of_one_le_of_one_le hsqrt
      (hlogfour.trans (Real.log_le_log (by norm_num) hT'))
  have hP : ((primePairs L d).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcount.le
  have hM := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ (M : ℝ))
  have hH := primePowerCount_le hT
  have hmass : ((primePairs L d).card + 2 * ((T.sqrt + 1) * (Nat.log 2 T + 1)) : ℝ) ≤
      ((M : ℝ) + 12) * (√(T : ℝ) * Real.log T) := by nlinarith
  have hu : mangoldtDifference L d ≤ c * (T : ℝ) / 2 := by
    calc
      _ ≤ _ := mangoldtDifference_le hLd
      _ ≤ (((M : ℝ) + 12) * (√(T : ℝ) * Real.log T)) * (Real.log T) ^ 2 :=
        mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = ((M : ℝ) + 12) * √(T : ℝ) * (Real.log T) ^ 3 := by ring
      _ ≤ ((M : ℝ) + 12) * √(T : ℝ) * (δ * √(T : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = c * (T : ℝ) / 2 := by
        calc
          _ = (((M : ℝ) + 12) * δ) * (√(T : ℝ)) ^ 2 := by ring
          _ = _ := by
            rw [Real.sq_sqrt hTpos.le]
            dsimp [δ]
            field_simp
  linarith [mul_pos hc hTpos]

/-- A lower estimate for weighted differences outside a small set of even shifts. -/
def WeightedPrimeDifferenceEstimate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∃ K : ℕ, ∀ k, K ≤ k →
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * quadraticWeight (k + 1) ∧
      ∀ d, 0 < d → d ≤ 4 ^ (k + 1) → d % 2 = 0 → d ∉ E →
        c * (4 : ℝ) ^ (k + 1) ≤ mangoldtDifference (4 ^ k) d

theorem primePairEstimate_of_weighted (hw : WeightedPrimeDifferenceEstimate) : PrimePairEstimate := by
  intro M
  obtain ⟨c, C, hc, hC, K, hK⟩ := hw
  obtain ⟨N, hN⟩ := eventually_primePairs_of_mangoldt M (show 0 < c / 2 by positivity)
  have hpower : Tendsto (fun k : ℕ => (4 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hpower) N)
  refine ⟨C, hC, max K J, ?_⟩
  intro k hk
  obtain ⟨E, hE, hd⟩ := hK k ((le_max_left K J).trans hk)
  refine ⟨E, hE, ?_⟩
  intro d hdpos hdmax hdeven hdE
  have hL : (4 : ℕ) ^ k ≤ 4 ^ (k + 1) := by rw [pow_succ]; omega
  have hLd : (4 : ℕ) ^ k + d ≤ 2 * 4 ^ (k + 1) := by omega
  have hT : N ≤ 2 * (4 : ℕ) ^ (k + 1) := by
    have := hJ k ((le_max_right K J).trans hk)
    omega
  have hlow : c / 2 * (↑(2 * (4 : ℕ) ^ (k + 1)) : ℝ) ≤ mangoldtDifference (4 ^ k) d := by
    calc
      _ = c * (4 : ℝ) ^ (k + 1) := by push_cast; ring
      _ ≤ _ := hd d hdpos hdmax hdeven hdE
  refine ⟨primePairs (4 ^ k) d, hN _ hT _ _ hLd hlow, ?_⟩
  intro q hq
  obtain ⟨hqL, hqp, hqdp⟩ := Finset.mem_filter.mp hq
  exact ⟨(Finset.mem_Icc.mp hqL).2, hqp, hqdp⟩

theorem solution_of_weighted_prime_difference (hw : WeightedPrimeDifferenceEstimate) :
    type_of% @OMA.S_oeis_a284049.main :=
  solution_of_prime_pairs (primePairEstimate_of_weighted hw)

/-- Major arcs give the main term, and Bessel bounds the exceptional minor-arc coefficients. -/
theorem weightedPrimeDifferenceEstimate_of_arcs {c C D : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (K : ℕ)
    (harcs : ∀ k, K ≤ k → ∃ A : Set Torus, MeasurableSet A ∧
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * quadraticWeight (k + 1) ∧
        (∀ d, 0 < d → d ≤ 4 ^ (k + 1) → d % 2 = 0 → d ∉ E →
          2 * c * (4 : ℝ) ^ (k + 1) ≤
            (fourierCoeff (A.indicator (mangoldtProduct (2 * 4 ^ (k + 1)) (4 ^ k))) (d : ℤ)).re) ∧
        ∀ t ∉ A, ‖mangoldtSum (2 * 4 ^ (k + 1)) t‖ ≤
          D * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 3) :
    WeightedPrimeDifferenceEstimate := by
  refine ⟨c, C + 4 * (D / c) ^ 2, hc, by positivity, K, ?_⟩
  intro k hk
  obtain ⟨A, hA, E, hE, hmajor, hminor⟩ := harcs k hk
  let L : ℕ := 4 ^ k
  let X : ℕ := 4 ^ (k + 1)
  let T : ℕ := 2 * X
  let H : ℝ := (k : ℝ) + 2
  let U : ℝ := D * (X : ℝ) / H ^ 3
  let P := mangoldtProduct T L
  let B := (Finset.Icc 1 X).filter fun (d : ℕ) => c * (X : ℝ) ≤ ‖fourierCoeff (Aᶜ.indicator P) (d : ℤ)‖
  let Bz := B.image (fun d : ℕ => (d : ℤ))
  have hX : 0 < X := by dsimp [X]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : L ≤ X := by dsimp [L, X]; rw [pow_succ]; omega
  have hXcast : (X : ℝ) = (4 : ℝ) ^ (k + 1) := by push_cast [X]; rfl
  have hB : (B.card : ℝ) * (c * (X : ℝ)) ^ 2 ≤ U ^ 2 * (X : ℝ) * (2 * H) ^ 2 := by
    have hBz : Bz.card = B.card :=
      Finset.card_image_of_injective B (fun (_ _ : ℕ) h => Int.ofNat_inj.mp h)
    have hminor' : ∀ t ∈ Aᶜ, ‖mangoldtSum T t‖ ≤ U := by
      intro t ht
      simpa [T, X, U, H, hXcast] using hminor t ht
    have hε : 0 ≤ c * (X : ℝ) := by positivity
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hb (d : ℤ) (hd : d ∈ Bz) : c * (X : ℝ) ≤ ‖fourierCoeff (Aᶜ.indicator P) d‖ := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hi).2
    have h := minorArc_trigSum_exception_bound (Finset.Icc 1 (T : ℤ)) (Finset.Icc 1 (L : ℤ))
      (fun q => Λ q.toNat) (fun q => Λ q.toNat) hA.compl hU hε hminor' Bz hb
    rw [hBz] at h
    have hlog : Real.log L ≤ 2 * H := by
      have hlog₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlog₄ : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith
      dsimp [L, H]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left hlog₄ (by positivity : 0 ≤ (k : ℝ))]
    have hL₁ : 1 ≤ L := Nat.pow_pos (by decide)
    have hlog₀ : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL₁)
    have hlog₂ : (Real.log L) ^ 2 ≤ (2 * H) ^ 2 := by gcongr
    have hsum : (L : ℝ) * (Real.log L) ^ 2 ≤ (X : ℝ) * (2 * H) ^ 2 :=
      mul_le_mul (by exact_mod_cast hL) hlog₂ (sq_nonneg _) (by positivity)
    calc
      _ ≤ U ^ 2 * _ := h
      _ ≤ U ^ 2 * ((L : ℝ) * (Real.log L) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_sq_le L) (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hB' : (B.card : ℝ) ≤ 4 * (D / c) ^ 2 * quadraticWeight (k + 1) := by
    have h := (le_div_iff₀ (by positivity : 0 < (c * (X : ℝ)) ^ 2)).2 hB
    have hweight : quadraticWeight (k + 1) = (X : ℝ) / H ^ 2 := by
      simp [quadraticWeight, hXcast, H, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    have hH₁ : 1 ≤ H := by dsimp [H]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hpow : H ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ hH₁ (by decide)
    calc
      _ ≤ _ := h
      _ = 4 * (D / c) ^ 2 * ((X : ℝ) / H ^ 4) := by
        dsimp [U]
        field_simp; ring
      _ ≤ _ := by
        rw [hweight]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
          (by positivity)
  refine ⟨E ∪ B, ?_, ?_⟩
  · have hcard : ((E ∪ B).card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_le E B
    rw [add_mul]
    linarith
  · intro d hdpos hdmax hdeven hdgood
    have hdE : d ∉ E := fun hd => hdgood (Finset.mem_union_left _ hd)
    have hdB : d ∉ B := fun hd => hdgood (Finset.mem_union_right _ hd)
    have hmaj : 2 * c * (X : ℝ) ≤ (fourierCoeff (A.indicator P) (d : ℤ)).re := by
      simpa [T, L, X, hXcast] using hmajor d hdpos hdmax hdeven hdE
    have hmin : ‖fourierCoeff (Aᶜ.indicator P) (d : ℤ)‖ < c * (X : ℝ) := by
      by_contra! h
      exact hdB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdmax⟩, h⟩)
    have hp : Continuous P :=
      (continuous_trigSum _ _).mul (Complex.continuous_conj.comp (continuous_trigSum _ _))
    have hP : Integrable P haarAddCircle := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit := fourierCoeff_indicator_compl hP hA (d : ℤ)
    have hTL : L + d ≤ T := by dsimp [T]; change d ≤ X at hdmax; omega
    have hcoeff : fourierCoeff P (d : ℤ) = (mangoldtDifference L d : ℂ) := fourierCoeff_mangoldtProduct hTL
    rw [hcoeff] at hsplit
    have hre := congrArg Complex.re hsplit
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have habs := Complex.abs_re_le_norm (fourierCoeff (Aᶜ.indicator P) (d : ℤ))
    rw [← hXcast]
    change c * (X : ℝ) ≤ mangoldtDifference L d
    linarith [neg_abs_le (fourierCoeff (Aᶜ.indicator P) (d : ℤ)).re]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def unweightedSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun _ => 1)

/-- The constant-coefficient model has exactly the required overlap on the full circle. -/
theorem fourierCoeff_unweightedProduct {T L d : ℕ} (hTL : L + d ≤ T) :
    fourierCoeff (fun t : Torus => unweightedSum T t * conj (unweightedSum L t)) (d : ℤ) = (L : ℂ) := by
  simpa [unweightedSum, Int.card_Icc] using
    fourierCoeff_difference_on_intervals (T : ℤ) (L : ℤ) (d : ℤ)
      (fun _ => 1) (fun _ => 1) (by positivity) (by exact_mod_cast hTL)

private theorem norm_fourier_one (i : ℤ) (t : Torus) : ‖fourier i t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem fourier_one_eq_exp (β : ℝ) :
    fourier 1 (β : Torus) = Complex.exp (Complex.I * (↑(2 * Real.pi * β) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem norm_fourier_one_sub_one_le (β : ℝ) :
    ‖fourier 1 (β : Torus) - 1‖ ≤ 2 * Real.pi * |β| := by
  rw [fourier_one_eq_exp]
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * β)
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

private theorem fourier_natCast_eq_pow (n : ℕ) (t : Torus) :
    fourier (n : ℤ) t = fourier 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, pow_succ, ih]

private theorem trigSum_eq_range (N : ℕ) (w : ℤ → ℝ) (t : Torus) :
    trigSum (Finset.Icc 1 (N : ℤ)) w t =
      ∑ i ∈ Finset.range N, (w ((i : ℤ) + 1) : ℂ) * fourier ((i : ℤ) + 1) t := by
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ) + 1, fun i j he => by
    change (i : ℤ) + 1 = (j : ℤ) + 1 at he
    omega⟩
  have hI : (Finset.range N).map e = Finset.Icc (1 : ℤ) (N : ℤ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
      have hiN := Finset.mem_range.mp hi
      change (i : ℤ) + 1 ∈ Finset.Icc 1 (N : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hq
      refine Finset.mem_map.mpr ⟨(q - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change ((q - 1).toNat : ℤ) + 1 = q
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

private theorem unweightedSum_eq_geomSum (N : ℕ) (t : Torus) :
    unweightedSum N t = (∑ i ∈ Finset.range N, fourier 1 t ^ i) * fourier 1 t := by
  rw [unweightedSum, trigSum_eq_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (1 : ℂ) * fourier ((i : ℤ) + 1) t = _
  rw [one_mul, fourier_add, fourier_natCast_eq_pow]

theorem norm_unweightedSum_le_inv (N : ℕ) {β : ℝ} (hβ₀ : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖unweightedSum N (β : Torus)‖ ≤ 1 / (2 * |β|) := by
  let t : Torus := β
  let z := fourier 1 t
  have hz : ‖z‖ = 1 := norm_fourier_one 1 t
  have hsep : 4 * |β| ≤ ‖z - 1‖ := by
    change 4 * |β| ≤ ‖fourier 1 (β : Torus) - 1‖
    rw [fourier_one_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2 * Real.pi * β / 2 = Real.pi * β by ring]
    have hangle : |Real.pi * β| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hβ Real.pi_pos.le]
    have hsin := Real.mul_abs_le_abs_sin hangle
    rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
    have hid : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
      field_simp
    rw [hid] at hsin
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hprod : ‖unweightedSum N t‖ * ‖z - 1‖ ≤ 2 := by
    rw [unweightedSum_eq_geomSum, norm_mul, hz, mul_one, ← norm_mul, geom_sum_mul]
    change ‖z ^ N - 1‖ ≤ 2
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using
      norm_sub_le (z ^ N) (1 : ℂ)
  have hβpos : 0 < |β| := abs_pos.mpr hβ₀
  apply (le_div_iff₀ (by positivity)).2
  have hmul := mul_le_mul_of_nonneg_left hsep (norm_nonneg (unweightedSum N t))
  change ‖unweightedSum N t‖ * (2 * |β|) ≤ 1
  nlinarith

/-- Abel summation propagates a bound at a rational point to a nearby frequency. -/
theorem norm_fourier_weighted_sum_le (w : ℕ → ℂ) (N : ℕ) (β : ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hpartial : ∀ n, n ≤ N → ‖∑ i ∈ Finset.range n, w i‖ ≤ W) :
    ‖∑ i ∈ Finset.range N, fourier ((i : ℤ) + 1) (β : Torus) * w i‖ ≤
      W * (1 + 2 * Real.pi * |β| * (N : ℝ)) := by
  let f (i : ℕ) := fourier ((i : ℤ) + 1) (β : Torus)
  let F (n : ℕ) := ∑ i ∈ Finset.range n, w i
  let D := 2 * Real.pi * |β|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnorm (i : ℕ) : ‖f i‖ = 1 := norm_fourier_one _ _
  have hstep (i : ℕ) : ‖f (i + 1) - f i‖ ≤ D := by
    have hadd : f (i + 1) = f i * fourier 1 (β : Torus) := by
      simp only [f, Nat.cast_add, Nat.cast_one, fourier_add]
    rw [hadd, ← mul_sub_one, norm_mul, hnorm, one_mul]
    exact norm_fourier_one_sub_one_le β
  have habel : (∑ i ∈ Finset.range N, f i * w i) = f (N - 1) * F N -
      ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1) := by
    simpa only [smul_eq_mul, F] using Finset.sum_range_by_parts f w N
  change ‖∑ i ∈ Finset.range N, f i * w i‖ ≤ W * (1 + D * (N : ℝ))
  rw [habel]
  calc
    _ ≤ ‖f (N - 1) * F N‖ + ‖∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1)‖ :=
      norm_sub_le _ _
    _ ≤ W + ∑ i ∈ Finset.range (N - 1), D * W := by
      rw [norm_mul, hnorm, one_mul]
      apply add_le_add (hpartial N le_rfl)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul]
      exact mul_le_mul (hstep i) (hpartial _ hiN) (norm_nonneg _) hD
    _ ≤ _ := by
      have hN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbound := mul_le_mul_of_nonneg_right hN (mul_nonneg hD hW)
      nlinarith

private theorem fourier_at_sum (i : ℤ) (a β : ℝ) :
    fourier i ((a + β : ℝ) : Torus) = fourier i (a : Torus) * fourier i (β : Torus) := by
  rw [AddCircle.coe_add]
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Uniform partial-sum bounds at the arc center imply uniform phase estimates on its arc. -/
theorem norm_mangoldtSum_sub_unweighted_le (T : ℕ) (a β : ℝ) (γ : ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hpartial : ∀ n, n ≤ T → ‖mangoldtSum n (a : Torus) - γ * (n : ℂ)‖ ≤ W) :
    ‖mangoldtSum T ((a + β : ℝ) : Torus) - γ * unweightedSum T (β : Torus)‖ ≤
      W * (1 + 2 * Real.pi * |β| * (T : ℝ)) := by
  let w (i : ℕ) : ℂ := (Λ (i + 1) : ℂ) * fourier ((i : ℤ) + 1) (a : Torus) - γ
  have hnat (i : ℕ) : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have hpartial' (n : ℕ) (hn : n ≤ T) : ‖∑ i ∈ Finset.range n, w i‖ ≤ W := by
    have he : (∑ i ∈ Finset.range n, w i) = mangoldtSum n (a : Torus) - γ * (n : ℂ) := by
      simp [w, Finset.sum_sub_distrib, mangoldtSum, trigSum_eq_range, hnat, nsmul_eq_mul, mul_comm]
    rw [he]
    exact hpartial n hn
  have hsum : mangoldtSum T ((a + β : ℝ) : Torus) - γ * unweightedSum T (β : Torus) =
      ∑ i ∈ Finset.range T, fourier ((i : ℤ) + 1) (β : Torus) * w i := by
    rw [mangoldtSum, trigSum_eq_range, unweightedSum, trigSum_eq_range,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourier_at_sum]
    simp only [hnat, Complex.ofReal_one, one_mul, w]
    ring
  rw [hsum]
  exact norm_fourier_weighted_sum_le w T β hW hpartial'

theorem norm_unweightedSum_le_card (N : ℕ) (t : Torus) : ‖unweightedSum N t‖ ≤ (N : ℝ) := by
  rw [unweightedSum, trigSum_eq_range]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖(↑(1 : ℝ) : ℂ) * fourier ((i : ℤ) + 1) t‖ := norm_sum_le _ _
    _ = _ := by simp only [Complex.ofReal_one, one_mul, norm_fourier_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]

theorem norm_unweightedProduct_tail_le (T L : ℕ) (d : ℤ) {β : ℝ}
    (hβ₀ : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖unweightedSum T (β : Torus) * conj (unweightedSum L (β : Torus)) *
      fourier (-d) (β : Torus)‖ ≤ 1 / (4 * |β| ^ 2) := by
  rw [norm_mul, norm_fourier_one, mul_one, norm_mul, Complex.norm_conj]
  have h := mul_le_mul (norm_unweightedSum_le_inv T hβ₀ hβ) (norm_unweightedSum_le_inv L hβ₀ hβ)
    (norm_nonneg _) (by positivity)
  calc
    _ ≤ (1 / (2 * |β|)) * (1 / (2 * |β|)) := h
    _ = _ := by
      rw [div_mul_div_comm, one_mul]
      congr 1
      ring

/-- Pointwise errors on the two major-arc factors give an error on their product. -/
theorem norm_mangoldtProduct_sub_model_le (T L : ℕ) (t s : Torus) (γ : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hT : ‖mangoldtSum T t - γ * unweightedSum T s‖ ≤ ε)
    (hL : ‖mangoldtSum L t - γ * unweightedSum L s‖ ≤ ε) :
    ‖mangoldtProduct T L t - (γ * conj γ) * (unweightedSum T s * conj (unweightedSum L s))‖ ≤
      ε * (‖γ‖ * ((T : ℝ) + (L : ℝ)) + ε) := by
  let x := mangoldtSum T t
  let y := mangoldtSum L t
  let u := γ * unweightedSum T s
  let v := γ * unweightedSum L s
  have hu : ‖u‖ ≤ ‖γ‖ * (T : ℝ) := by
    dsimp [u]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_unweightedSum_le_card T s) (norm_nonneg _)
  have hv : ‖v‖ ≤ ‖γ‖ * (L : ℝ) := by
    dsimp [v]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_unweightedSum_le_card L s) (norm_nonneg _)
  have hy : ‖y‖ ≤ ε + ‖γ‖ * (L : ℝ) := by
    calc
      _ = ‖(y - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hL hv
  have hsplit : x * conj y - u * conj v = (x - u) * conj y + u * conj (y - v) := by
    rw [map_sub]
    ring
  calc
    _ = ‖x * conj y - u * conj v‖ := by
      unfold mangoldtProduct
      dsimp [x, y, u, v]
      rw [map_mul]
      congr 1
      ring
    _ ≤ ‖(x - u) * conj y‖ + ‖u * conj (y - v)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ ε * (ε + ‖γ‖ * (L : ℝ)) + ‖γ‖ * (T : ℝ) * ε := by
      simp only [norm_mul, Complex.norm_conj]
      exact add_le_add (mul_le_mul hT hy (norm_nonneg _) hε)
        (mul_le_mul hu hL (norm_nonneg _) (by positivity))
    _ = _ := by ring

end C1.A284049

end

section

namespace C1.A284049

open MeasureTheory Set AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def inverseSquareKernel (x : ℝ) : ℝ := (1 / 4 : ℝ) * |x| ^ (-2 : ℝ)

private theorem inverseSquareKernel_even (x : ℝ) : inverseSquareKernel (-x) = inverseSquareKernel x := by
  simp only [inverseSquareKernel, abs_neg]

private theorem inverseSquareKernel_nonneg (x : ℝ) : 0 ≤ inverseSquareKernel x := by
  unfold inverseSquareKernel
  positivity

private theorem inverseSquareKernel_on_pos {δ : ℝ} (hδ : 0 < δ) :
    Set.EqOn inverseSquareKernel (fun x => (1 / 4 : ℝ) * x ^ (-2 : ℝ)) (Ioi δ) := by
  intro x hx
  have hx' : 0 < x := hδ.trans hx
  simp only [inverseSquareKernel, abs_of_pos hx']

private theorem inverseSquareKernel_integrableOn_pos {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn inverseSquareKernel (Ioi δ) := by
  have h : IntegrableOn (fun x : ℝ => (1 / 4 : ℝ) * x ^ (-2 : ℝ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hδ).const_mul (1 / 4 : ℝ)
  exact h.congr_fun (inverseSquareKernel_on_pos hδ).symm measurableSet_Ioi

private theorem inverseSquareKernel_integrableOn_neg {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn inverseSquareKernel (Iic (-δ)) := by
  have hpos : IntegrableOn inverseSquareKernel (Ioi (-(-δ))) := by
    simpa only [neg_neg] using inverseSquareKernel_integrableOn_pos hδ
  have h : IntegrableOn (fun x : ℝ => inverseSquareKernel (-x)) (Iio (-δ)) := hpos.comp_neg_Iio
  have h' : IntegrableOn inverseSquareKernel (Iio (-δ)) := by
    simpa only [inverseSquareKernel_even] using h
  exact Iff.mpr (integrableOn_Iic_iff_integrableOn_Iio
    (μ := volume) (f := inverseSquareKernel) (b := -δ)) h'

private theorem integral_inverseSquareKernel_pos {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in Ioi δ, inverseSquareKernel x) = 1 / (4 * δ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (inverseSquareKernel_on_pos hδ), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hδ]
  norm_num [Real.rpow_neg_one]
  field_simp

/-- Integrating away from the arc center costs at most the inverse of its radius. -/
theorem norm_integral_unweightedProduct_on_tail_le {E : Set ℝ} (hE : MeasurableSet E) {δ : ℝ}
    (hδ : 0 < δ) (htail : ∀ x ∈ E, δ < |x| ∧ |x| ≤ 1 / 2) (T L : ℕ) (d : ℤ) :
    ‖∫ x in E, unweightedSum T (x : Torus) * conj (unweightedSum L (x : Torus)) *
        fourier (-d) (x : Torus)‖ ≤ 1 / (2 * δ) := by
  let U := Ioi δ ∪ Iic (-δ)
  have hsub : E ⊆ U := by
    intro x hx
    have hx' := (htail x hx).1
    by_cases h : 0 ≤ x
    · exact Or.inl (by rwa [abs_of_nonneg h] at hx')
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge h)] at hx'
        exact mem_Iic.mpr (by linarith))
  have hpos := inverseSquareKernel_integrableOn_pos hδ
  have hneg := inverseSquareKernel_integrableOn_neg hδ
  have hInt : IntegrableOn inverseSquareKernel U := hpos.union hneg
  have hnorm (x : ℝ) (hx : x ∈ E) :
      ‖unweightedSum T (x : Torus) * conj (unweightedSum L (x : Torus)) *
        fourier (-d) (x : Torus)‖ ≤ inverseSquareKernel x := by
    obtain ⟨haway, hnear⟩ := htail x hx
    have hx₀ : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at haway
      linarith
    refine (norm_unweightedProduct_tail_le T L d hx₀ hnear).trans_eq ?_
    rw [inverseSquareKernel, Real.rpow_neg (abs_nonneg x), Real.rpow_ofNat]
    have hpos : 0 < |x| := abs_pos.mpr hx₀
    field_simp
  have hdisj : Disjoint (Ioi δ) (Iic (-δ)) := Set.disjoint_left.2 (fun x hx hy => by
    have h₁ := mem_Ioi.mp hx
    have h₂ := mem_Iic.mp hy
    linarith)
  have heq : (∫ x in Iic (-δ), inverseSquareKernel x) = ∫ x in Ioi δ, inverseSquareKernel x := by
    rw [← integral_comp_neg_Ioi]
    simp only [inverseSquareKernel_even]
  calc
    _ ≤ ∫ x in E, inverseSquareKernel x :=
      norm_integral_le_of_norm_le (hInt.mono_set hsub)
        ((ae_restrict_mem hE).mono fun x hx => hnorm x hx)
    _ ≤ ∫ x in U, inverseSquareKernel x :=
      setIntegral_mono_set hInt (Filter.Eventually.of_forall inverseSquareKernel_nonneg)
        (Filter.Eventually.of_forall hsub)
    _ = _ := by
      unfold U
      rw [setIntegral_union hdisj measurableSet_Iic hpos hneg, heq, integral_inverseSquareKernel_pos hδ]
      field_simp
      norm_num

/-- The arc on the circle obtained by projecting the interval of radius `δ` about zero. -/
def centralArc (δ : ℝ) : Set Torus := (fun x : ℝ => (x : Torus)) '' Icc (-δ) δ

theorem isClosed_centralArc (δ : ℝ) : IsClosed (centralArc δ) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

/-- The discarded part of an arc's model has Fourier coefficient at most `1 / (2 * δ)`. -/
theorem norm_fourierCoeff_unweightedProduct_off_centralArc_le {δ : ℝ}
    (hδ : 0 < δ) (T L : ℕ) (d : ℤ) :
    ‖fourierCoeff ((centralArc δ)ᶜ.indicator
      (fun t => unweightedSum T t * conj (unweightedSum L t))) d‖ ≤ 1 / (2 * δ) := by
  let B := (fun x : ℝ => (x : Torus)) ⁻¹' (centralArc δ)ᶜ
  have hB : MeasurableSet B :=
    (isClosed_centralArc δ).measurableSet.compl.preimage (AddCircle.continuous_mk' 1).measurable
  have hfun (x : ℝ) : fourier (-d) (x : Torus) • (centralArc δ)ᶜ.indicator
        (fun t => unweightedSum T t * conj (unweightedSum L t)) (x : Torus) =
      B.indicator (fun y : ℝ => unweightedSum T (y : Torus) * conj (unweightedSum L (y : Torus)) *
        fourier (-d) (y : Torus)) x := by
    by_cases hx : x ∈ B
    · have h := hx
      change (x : Torus) ∈ (centralArc δ)ᶜ at h
      rw [indicator_of_mem h, indicator_of_mem hx, smul_eq_mul, mul_comm]
    · have h := hx
      change (x : Torus) ∉ (centralArc δ)ᶜ at h
      rw [indicator_of_notMem h, indicator_of_notMem hx, smul_zero]
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1 / 2)]
  have hend : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hend, one_div_one, one_smul,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  simp_rw [hfun]
  rw [setIntegral_indicator hB]
  apply norm_integral_unweightedProduct_on_tail_le (measurableSet_Ioc.inter hB) hδ
  intro x hx
  refine ⟨?_, abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩⟩
  by_contra! hclose
  exact hx.2 ⟨x, abs_le.mp hclose, rfl⟩

end C1.A284049

end

section

namespace C1.A284049

open MeasureTheory Set AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The translate of the central arc with center `a`. -/
def shiftedArc (δ : ℝ) (a : Torus) : Set Torus :=
  (fun t => t - a) ⁻¹' centralArc δ

theorem isClosed_shiftedArc (δ : ℝ) (a : Torus) : IsClosed (shiftedArc δ a) :=
  (isClosed_centralArc δ).preimage (continuous_id.sub continuous_const)

/-- A short arc of radius `δ` has normalized Haar measure `2 * δ`. -/
theorem haarAddCircle_real_shiftedArc {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ < 1 / 2) (a : Torus) :
    haarAddCircle.real (shiftedArc δ a) = 2 * δ := by
  change (haarAddCircle ((fun t : Torus => t - a) ⁻¹' centralArc δ)).toReal = _
  simp_rw [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  have hv : (volume : Measure Torus) = haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  rw [← hv, AddCircle.add_projection_respects_measure 1 (-1 / 2)
    (isClosed_centralArc δ).measurableSet]
  have hsub : Icc (-δ) δ ⊆ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq : QuotientAddGroup.mk ⁻¹' centralArc δ ∩ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) =
      Icc (-δ) δ := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, he⟩, hx⟩
      have hyx := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub hy) hx).mp he
      exact hyx ▸ hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hsub hx⟩
  rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ)]
  ring

private theorem fourier_mul_add (d : ℤ) (a t : Torus) :
    fourier d (a + t) = fourier d a * fourier d t := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem norm_fourier_mul (d : ℤ) (t : Torus) (z : ℂ) :
    ‖fourier d t * z‖ = ‖z‖ := by
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

private theorem fourierCoeff_indicator_eq_setIntegral {A : Set Torus} (hA : MeasurableSet A)
    (f : Torus → ℂ) (d : ℤ) :
    fourierCoeff (A.indicator f) d = ∫ t in A, fourier (-d) t * f t ∂haarAddCircle := by
  unfold fourierCoeff
  have h (t : Torus) : fourier (-d) t • A.indicator f t =
      A.indicator (fun u => fourier (-d) u * f u) t := by
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  simp_rw [h, integral_indicator hA]

/-- Translation of the arc model contributes only the character at the center. -/
theorem fourierCoeff_shiftedArc {δ : ℝ} (a : Torus) (f : Torus → ℂ) (d : ℤ) :
    fourierCoeff ((shiftedArc δ a).indicator (fun t => f (t - a))) d =
      fourier (-d) a * fourierCoeff ((centralArc δ).indicator f) d := by
  unfold fourierCoeff
  conv_lhs =>
    rw [← integral_add_left_eq_self a (μ := haarAddCircle)
      (f := fun t => fourier (-d) t • (shiftedArc δ a).indicator (fun u => f (u - a)) t)]
  have h (t : Torus) :
      (shiftedArc δ a).indicator (fun u => f (u - a)) (a + t) = (centralArc δ).indicator f t := by
    have hmem : a + t ∈ shiftedArc δ a ↔ t ∈ centralArc δ := by
      change a + t - a ∈ centralArc δ ↔ t ∈ centralArc δ
      rw [add_comm a t, add_sub_cancel_right]
    by_cases ht : t ∈ centralArc δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, add_comm a t, add_sub_cancel_right]
    · rw [indicator_of_notMem (hmem.not.mpr ht), indicator_of_notMem ht]
  simp_rw [h, fourier_mul_add, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Restricting the finite model to the central arc changes its exact coefficient by a tail term. -/
theorem norm_fourierCoeff_centralArc_sub_length_le {δ : ℝ} (hδ : 0 < δ) {T L d : ℕ}
    (hTL : L + d ≤ T) :
    ‖fourierCoeff ((centralArc δ).indicator
      (fun t => unweightedSum T t * conj (unweightedSum L t))) (d : ℤ) - (L : ℂ)‖ ≤
        1 / (2 * δ) := by
  let f : Torus → ℂ := fun t => unweightedSum T t * conj (unweightedSum L t)
  let A := centralArc δ
  have hA : MeasurableSet A := (isClosed_centralArc δ).measurableSet
  have hf (n : ℕ) : Continuous (unweightedSum n) := continuous_trigSum _ _
  have hcont : Continuous (fun t => fourier (-(d : ℤ)) t * f t) :=
    (fourier (-(d : ℤ))).continuous.mul ((hf T).mul (Complex.continuous_conj.comp (hf L)))
  have hInt : Integrable (fun t => fourier (-(d : ℤ)) t * f t) haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfull : (∫ t, fourier (-(d : ℤ)) t * f t ∂haarAddCircle) = (L : ℂ) := by
    exact fourierCoeff_unweightedProduct hTL
  have hdiff : fourierCoeff (Aᶜ.indicator f) (d : ℤ) =
      (L : ℂ) - fourierCoeff (A.indicator f) (d : ℤ) := by
    rw [fourierCoeff_indicator_eq_setIntegral hA.compl, fourierCoeff_indicator_eq_setIntegral hA,
      setIntegral_compl hA hInt, hfull]
  rw [norm_sub_rev, ← hdiff]
  exact norm_fourierCoeff_unweightedProduct_off_centralArc_le hδ T L d

private theorem norm_fourierCoeff_indicator_sub_le {A : Set Torus} (hA : MeasurableSet A)
    {f g : Torus → ℂ} (hf : Continuous f) (hg : Continuous g) {E : ℝ}
    (hE : ∀ t ∈ A, ‖f t - g t‖ ≤ E) (d : ℤ) :
    ‖fourierCoeff (A.indicator f) d - fourierCoeff (A.indicator g) d‖ ≤
      E * haarAddCircle.real A := by
  have hInt (u : Torus → ℂ) (hu : Continuous u) :
      IntegrableOn (fun t => fourier (-d) t * u t) A haarAddCircle :=
    ((fourier (-d)).continuous.mul hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
  rw [fourierCoeff_indicator_eq_setIntegral hA, fourierCoeff_indicator_eq_setIntegral hA,
    ← integral_sub (hInt f hf) (hInt g hg)]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro t ht
  change ‖fourier (-d) t * f t - fourier (-d) t * g t‖ ≤ E
  rw [← mul_sub, norm_fourier_mul]
  exact hE t ht

private theorem fourierCoeff_indicator_const_mul {A : Set Torus} (hA : MeasurableSet A)
    (f : Torus → ℂ) (c : ℂ) (d : ℤ) :
    fourierCoeff (A.indicator (fun t => c * f t)) d = c * fourierCoeff (A.indicator f) d := by
  rw [fourierCoeff_indicator_eq_setIntegral hA, fourierCoeff_indicator_eq_setIntegral hA,
    ← integral_const_mul]
  simp only [mul_left_comm _ c]

/-- Pointwise approximation on one arc gives its coefficient with an explicit Fourier tail error. -/
theorem norm_fourierCoeff_shiftedArc_sub_main_le {δ : ℝ} (hδ : 0 < δ) {T L d : ℕ}
    (hTL : L + d ≤ T) (a : Torus) (γ : ℂ) {E : ℝ}
    (hE : ∀ t ∈ shiftedArc δ a,
      ‖mangoldtProduct T L t - (γ * conj γ) *
        (unweightedSum T (t - a) * conj (unweightedSum L (t - a)))‖ ≤ E) :
    ‖fourierCoeff ((shiftedArc δ a).indicator (mangoldtProduct T L)) (d : ℤ) -
      (γ * conj γ) * fourier (-(d : ℤ)) a * (L : ℂ)‖ ≤
        E * haarAddCircle.real (shiftedArc δ a) + ‖γ‖ ^ 2 * (1 / (2 * δ)) := by
  let A := shiftedArc δ a
  let f : Torus → ℂ := fun t => unweightedSum T t * conj (unweightedSum L t)
  let g : Torus → ℂ := fun t => (γ * conj γ) * f (t - a)
  let c := (γ * conj γ) * fourier (-(d : ℤ)) a
  let M := fourierCoeff (A.indicator (mangoldtProduct T L)) (d : ℤ)
  let J := fourierCoeff (A.indicator g) (d : ℤ)
  let K := fourierCoeff ((centralArc δ).indicator f) (d : ℤ)
  have hA : MeasurableSet A := (isClosed_shiftedArc δ a).measurableSet
  have hcont₁ (n : ℕ) : Continuous (mangoldtSum n) := continuous_trigSum _ _
  have hcont₂ (n : ℕ) : Continuous (unweightedSum n) := continuous_trigSum _ _
  have hM : Continuous (mangoldtProduct T L) :=
    (hcont₁ T).mul (Complex.continuous_conj.comp (hcont₁ L))
  have hf : Continuous f := (hcont₂ T).mul (Complex.continuous_conj.comp (hcont₂ L))
  have hg : Continuous g := continuous_const.mul (hf.comp (continuous_id.sub continuous_const))
  have herr : ‖M - J‖ ≤ E * haarAddCircle.real A :=
    norm_fourierCoeff_indicator_sub_le hA hM hg hE _
  have hJ : J = c * K := by
    dsimp only [J, g, c, K, A]
    rw [fourierCoeff_indicator_const_mul hA, fourierCoeff_shiftedArc]
    ring
  have hc : ‖c‖ = ‖γ‖ ^ 2 := by
    dsimp only [c]
    rw [mul_comm (γ * conj γ), norm_fourier_mul, norm_mul, Complex.norm_conj, pow_two]
  have htail : ‖K - (L : ℂ)‖ ≤ 1 / (2 * δ) :=
    norm_fourierCoeff_centralArc_sub_length_le hδ hTL
  change ‖M - c * (L : ℂ)‖ ≤ _
  have hsplit : M - c * (L : ℂ) = M - J + c * (K - (L : ℂ)) := by
    rw [hJ]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖M - J‖ + ‖c * (K - (L : ℂ))‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, hc]
      exact add_le_add herr (mul_le_mul_of_nonneg_left htail (sq_nonneg _))

/-- Integrating over a finite set of disjoint arcs adds their Fourier coefficients. -/
theorem fourierCoeff_biUnion_indicator {ι : Type*} (I : Finset ι) (A : ι → Set Torus)
    (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hdisj : (↑I : Set ι).Pairwise (fun i j => Disjoint (A i) (A j)))
    {f : Torus → ℂ} (hf : Continuous f) (d : ℤ) :
    fourierCoeff ((⋃ i ∈ I, A i).indicator f) d =
      ∑ i ∈ I, fourierCoeff ((A i).indicator f) d := by
  classical
  rw [fourierCoeff_indicator_eq_setIntegral (Finset.measurableSet_biUnion _ hA)]
  rw [integral_biUnion_finset I hA hdisj]
  · exact Finset.sum_congr rfl (fun i hi => (fourierCoeff_indicator_eq_setIntegral (hA i hi) f d).symm)
  · intro i _
    exact ((fourier (-d)).continuous.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn

/-- The major-arc main term is the sum of the translated model coefficients. -/
theorem norm_fourierCoeff_majorUnion_sub_main_le {ι : Type*} (I : Finset ι)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) {T L d : ℕ} (hTL : L + d ≤ T)
    (a : ι → Torus) (γ : ι → ℂ) (E : ι → ℝ)
    (hdisj : (↑I : Set ι).Pairwise (fun i j => Disjoint (shiftedArc δ (a i)) (shiftedArc δ (a j))))
    (hE : ∀ i ∈ I, ∀ t ∈ shiftedArc δ (a i),
      ‖mangoldtProduct T L t - (γ i * conj (γ i)) *
        (unweightedSum T (t - a i) * conj (unweightedSum L (t - a i)))‖ ≤ E i) :
    ‖fourierCoeff ((⋃ i ∈ I, shiftedArc δ (a i)).indicator (mangoldtProduct T L)) (d : ℤ) -
      ∑ i ∈ I, (γ i * conj (γ i)) * fourier (-(d : ℤ)) (a i) * (L : ℂ)‖ ≤
        ∑ i ∈ I, (E i * (2 * δ) + ‖γ i‖ ^ 2 * (1 / (2 * δ))) := by
  have hc (n : ℕ) : Continuous (mangoldtSum n) := continuous_trigSum _ _
  have hM : Continuous (mangoldtProduct T L) :=
    (hc T).mul (Complex.continuous_conj.comp (hc L))
  rw [fourierCoeff_biUnion_indicator I _ (fun i _ => (isClosed_shiftedArc δ (a i)).measurableSet)
    hdisj hM, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  simpa only [haarAddCircle_real_shiftedArc hδ.le hhalf (a i)] using
    norm_fourierCoeff_shiftedArc_sub_main_le hδ hTL (a i) (γ i) (hE i hi)

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def twinFactor (i : ℕ) : ℝ := 1 - 1 / ((i : ℝ) + 2) ^ 2

private theorem twinFactor_nonneg (i : ℕ) : 0 ≤ twinFactor i := by
  unfold twinFactor
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity)).2
  have h : 0 ≤ (i : ℝ) := by positivity
  nlinarith [sq_nonneg (i : ℝ)]

private theorem prod_twinFactor_range (N : ℕ) :
    (∏ i ∈ Finset.range N, twinFactor i) = ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [twinFactor, Nat.cast_succ]
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

private theorem prod_twinFactor_ge_half (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  let N : ℕ := S.sup id + 1
  let K := S.image (fun p => p - 3)
  have hsub : K ⊆ Finset.range N := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by dsimp [N]; omega)
  have hprod : (∏ i ∈ K, twinFactor i) = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      have h : ((p - 3 : ℕ) : ℝ) + 2 = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (hS p hp), Nat.cast_ofNat]
        ring
      simp only [twinFactor, h]
    · intro p hp q hq he
      have hp' := hS p hp
      have hq' := hS q hq
      change p - 3 = q - 3 at he
      omega
  calc
    _ ≤ ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith
    _ = ∏ i ∈ Finset.range N, twinFactor i := (prod_twinFactor_range N).symm
    _ ≤ ∏ i ∈ K, twinFactor i := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub (fun i _ => twinFactor_nonneg i)
      intro i _ _
      unfold twinFactor
      exact sub_le_self _ (by positivity)
    _ = _ := hprod

noncomputable def primeDifferenceFactor (p d : ℕ) : ℝ :=
  if p ∣ d then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- The finite Euler products in the singular series stay bounded away from zero. -/
theorem finite_primeDifferenceFactor_prod_ge_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (h₂ : 2 ∈ P) {d : ℕ} (hd : 2 ∣ d) : (1 : ℝ) ≤ ∏ p ∈ P, primeDifferenceFactor p d := by
  let S := P.erase 2
  have hS (p : ℕ) (hp : p ∈ S) : 3 ≤ p := by
    obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp hp
    have := (hP p hmem).two_le
    omega
  have hprod : (1 / 2 : ℝ) ≤ ∏ p ∈ S, primeDifferenceFactor p d := by
    refine (prod_twinFactor_ge_half S hS).trans ?_
    apply Finset.prod_le_prod
    · intro p hp
      have hp₀ : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p from (by decide : 2 ≤ 3).trans (hS p hp))
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by linarith [sq_nonneg ((p : ℝ) - 2)])).2
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    · intro p hp
      have hp₀ : 0 < (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
        linarith
      unfold primeDifferenceFactor
      split_ifs
      · linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) by positivity,
          show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
      · exact le_rfl
  have hfactor₂ : primeDifferenceFactor 2 d = 2 := by norm_num [primeDifferenceFactor, hd]
  rw [← Finset.prod_erase_mul _ _ h₂, hfactor₂]
  change (1 : ℝ) ≤ (∏ p ∈ S, primeDifferenceFactor p d) * 2
  linarith

/-- The divisor expression for the Ramanujan sum. -/
def ramanujanDivisorSum (q d : ℕ) : ℤ :=
  ∑ e ∈ q.divisors, if e ∣ d then (e : ℤ) * μ (q / e) else 0

noncomputable def ramanujanPhase (q a d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * d : ℕ) : ℂ) / (q : ℂ))

noncomputable def ramanujanPhaseSum (q d : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ramanujanPhase q a d

private theorem sum_ramanujanPhase (q d : ℕ) (hq : 0 < q) :
    (∑ a ∈ Finset.range q, ramanujanPhase q a d) = if q ∣ d then (q : ℂ) else 0 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let e := ZMod.finEquiv q
  have he (a : Fin q) : e.toEquiv a = (a.val : ZMod q) := by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast_of_lt a.isLt]
    cases q with
    | zero => exact Fin.elim0 a
    | succ n => rfl
  have hcast : ((d : ℕ) : ZMod q) = 0 ↔ q ∣ d := ZMod.natCast_eq_zero_iff d q
  calc
    _ = ∑ a : Fin q, ramanujanPhase q a d := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ a : ZMod q, ZMod.stdAddChar ((d : ZMod q) * a) := by
      apply Fintype.sum_equiv e.toEquiv
      intro a
      rw [he]
      rw [mul_comm, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
      simp only [ramanujanPhase, Int.cast_natCast]
    _ = _ := by
      by_cases h : q ∣ d
      · simp [h, hcast.mpr h, nsmul_eq_mul]
      · rw [if_neg h]
        have hd0 : (d : ZMod q) ≠ 0 := fun hd => h (hcast.mp hd)
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hd0)

private theorem sum_ramanujanPhase_multiples {q e : ℕ} (he : e ∈ q.divisors) (d : ℕ) :
    (∑ a ∈ Finset.range q, if e ∣ a then ramanujanPhase q a d else 0) =
      if q / e ∣ d then ((q / e : ℕ) : ℂ) else 0 := by
  have hepos := Nat.pos_of_mem_divisors he
  obtain ⟨hedvd, hq⟩ := Nat.mem_divisors.mp he
  have hqeq : q / e * e = q := Nat.div_mul_cancel hedvd
  have hdpos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hedvd) hepos
  let g (a : ℕ) := a * e
  have hG : (Finset.range (q / e)).image g = (Finset.range q).filter (fun a => e ∣ a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hlt := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk) hepos
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqeq ▸ hlt), dvd_mul_left _ _⟩
    · intro ha
      obtain ⟨haR, haD⟩ := Finset.mem_filter.mp ha
      have haeq := Nat.div_mul_cancel haD
      have hlt : a / e * e < q / e * e := by simpa only [haeq, hqeq] using Finset.mem_range.mp haR
      exact Finset.mem_image.mpr ⟨a / e, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt), haeq⟩
  rw [← Finset.sum_filter, ← hG, Finset.sum_image]
  · rw [← sum_ramanujanPhase (q / e) d hdpos]
    apply Finset.sum_congr rfl
    intro a _
    unfold ramanujanPhase g
    congr 1
    have hc : ((q / e : ℕ) : ℂ) * (e : ℂ) = (q : ℂ) := by exact_mod_cast hqeq
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr hdpos.ne')).2
    push_cast
    rw [← hc]
    ring
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hepos hab

private theorem sum_moebius_common_divisors (q a : ℕ) (hq : 0 < q) :
    (∑ e ∈ q.divisors, if e ∣ a then (μ e : ℂ) else 0) = if a.Coprime q then 1 else 0 := by
  have hG : q.divisors.filter (fun e => e ∣ a) = (a.gcd q).divisors := by
    ext e
    have hq0 : q ≠ 0 := hq.ne'
    have hg0 : a.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right a hq).ne'
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [← Finset.sum_filter, hG, ← Int.cast_sum]
  have hz := congrArg (fun f : ArithmeticFunction ℤ => f (a.gcd q))
    ArithmeticFunction.moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) (a.gcd q) = (1 : ArithmeticFunction ℤ) (a.gcd q) at hz
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  simp only [hz, Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem sum_divisor_complement (q : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ e ∈ q.divisors, f e (q / e)) = ∑ e ∈ q.divisors, f (q / e) e := by
  calc
    _ = ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2 := by
      rw [← Nat.map_div_right_divisors, Finset.sum_map]
      rfl
    _ = _ := by
      rw [← Nat.map_div_left_divisors, Finset.sum_map]
      rfl

/-- The finite rational-frequency sum equals its integer Möbius divisor expression. -/
theorem ramanujanPhaseSum_eq_divisorSum {q : ℕ} (hq : 0 < q) (d : ℕ) :
    ramanujanPhaseSum q d = (ramanujanDivisorSum q d : ℂ) := by
  unfold ramanujanPhaseSum
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ Finset.range q, ramanujanPhase q a d *
        ∑ e ∈ q.divisors, if e ∣ a then (μ e : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_moebius_common_divisors q a hq]
      split_ifs <;> simp
    _ = ∑ e ∈ q.divisors, (μ e : ℂ) *
        ∑ a ∈ Finset.range q, if e ∣ a then ramanujanPhase q a d else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp [mul_comm]
    _ = ∑ e ∈ q.divisors, if q / e ∣ d then (μ e : ℂ) * (q / e : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [sum_ramanujanPhase_multiples he]
      split_ifs <;> simp
    _ = ∑ e ∈ q.divisors, if e ∣ d then (μ (q / e) : ℂ) * (e : ℂ) else 0 :=
      sum_divisor_complement q (fun e j => if j ∣ d then (μ e : ℂ) * (j : ℂ) else 0)
    _ = _ := by
      simp only [ramanujanDivisorSum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp [mul_comm]

private theorem sum_mul_of_dvd_le (X e : ℕ) (he : 0 < e) :
    (∑ d ∈ Finset.Icc 1 X, if e ∣ d then (e : ℤ) else 0) ≤ (X : ℤ) := by
  let V := (Finset.Icc 1 X).filter fun d => e ∣ d
  have hmaps : Set.MapsTo (fun d : ℕ => d / e) (V : Set ℕ) (Finset.Icc 1 (X / e) : Set ℕ) := by
    intro d hd
    obtain ⟨hdI, hdiv⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdpos, hdX⟩ := Finset.mem_Icc.mp hdI
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos hdiv) he, Nat.div_le_div_right hdX⟩
  have hinj : Set.InjOn (fun d : ℕ => d / e) (V : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    change a / e = b / e at hab
    rw [← ha', ← hb', hab]
  have hcard : V.card ≤ X / e := by
    simpa using Finset.card_le_card_of_injOn (fun d : ℕ => d / e) hmaps hinj
  have hsum : (∑ d ∈ Finset.Icc 1 X, if e ∣ d then (e : ℤ) else 0) = (V.card : ℤ) * (e : ℤ) := by
    rw [← Finset.sum_filter]
    change (∑ _d ∈ V, (e : ℤ)) = _
    simp
  rw [hsum]
  exact_mod_cast (Nat.mul_le_mul_right e hcard).trans (Nat.div_mul_le_self X e)

/-- The absolute mean of the Ramanujan divisor expression is bounded by the divisor count. -/
theorem sum_abs_ramanujanDivisorSum_le (X q : ℕ) :
    ∑ d ∈ Finset.Icc 1 X, |ramanujanDivisorSum q d| ≤ (X : ℤ) * (q.divisors.card : ℤ) := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 X, ∑ e ∈ q.divisors, if e ∣ d then (e : ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro d _
      unfold ramanujanDivisorSum
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro e _
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (e : ℤ))]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ArithmeticFunction.abs_moebius_le_one
          (by positivity : 0 ≤ (e : ℤ))
      · simp
    _ = ∑ e ∈ q.divisors, ∑ d ∈ Finset.Icc 1 X, if e ∣ d then (e : ℤ) else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ q.divisors, (X : ℤ) := by
      apply Finset.sum_le_sum
      intro e he
      exact sum_mul_of_dvd_le X e (Nat.pos_of_mem_divisors he)
    _ = _ := by simp [mul_comm]

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.Moebius

private def divisorWeight (d : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => if q ∣ d then (q : ℤ) else 0, by simp⟩

private theorem divisorWeight_apply (d q : ℕ) :
    divisorWeight d q = if q ∣ d then (q : ℤ) else 0 := rfl

private theorem divisorWeight_mult (d : ℕ) : (divisorWeight d).IsMultiplicative := by
  refine ⟨by simp [divisorWeight_apply], ?_⟩
  intro m n hmn
  rw [divisorWeight_apply, divisorWeight_apply, divisorWeight_apply, Nat.cast_mul]
  have h : m * n ∣ d ↔ m ∣ d ∧ n ∣ d := by
    constructor
    · intro hd
      exact ⟨(dvd_mul_right m n).trans hd, (dvd_mul_left n m).trans hd⟩
    · exact fun hp => hmn.mul_dvd_of_dvd_of_dvd hp.1 hp.2
  by_cases hm : m ∣ d <;> by_cases hn : n ∣ d <;> simp [h, hm, hn]

private theorem mul_divisorWeight_moebius_eq (q d : ℕ) :
    (divisorWeight d * μ) q = ramanujanDivisorSum q d := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun e f => divisorWeight d e * μ f)]
  unfold ramanujanDivisorSum
  apply Finset.sum_congr rfl
  intro e _
  rw [divisorWeight_apply]
  split_ifs <;> simp

private theorem ramanujanDivisorSum_mul {m n : ℕ} (hmn : m.Coprime n) (d : ℕ) :
    ramanujanDivisorSum (m * n) d = ramanujanDivisorSum m d * ramanujanDivisorSum n d := by
  rw [← mul_divisorWeight_moebius_eq, ← mul_divisorWeight_moebius_eq, ← mul_divisorWeight_moebius_eq]
  exact ((divisorWeight_mult d).mul ArithmeticFunction.isMultiplicative_moebius).map_mul_of_coprime hmn

noncomputable def singularWeight (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => (μ q : ℝ) ^ 2 * (ramanujanDivisorSum q d : ℝ) / (q.totient : ℝ) ^ 2, by simp⟩

theorem singularWeight_apply (d q : ℕ) :
    singularWeight d q = (μ q : ℝ) ^ 2 * (ramanujanDivisorSum q d : ℝ) / (q.totient : ℝ) ^ 2 := rfl

private theorem singularWeight_mult (d : ℕ) : (singularWeight d).IsMultiplicative := by
  refine ⟨by simp [singularWeight_apply, ramanujanDivisorSum], ?_⟩
  intro m n hmn
  simp only [singularWeight_apply, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    ramanujanDivisorSum_mul hmn, Nat.totient_mul hmn, Int.cast_mul, Nat.cast_mul, mul_pow]
  rw [div_mul_div_comm]
  ring

private theorem ramanujanDivisorSum_prime {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ramanujanDivisorSum p d = if p ∣ d then (p : ℤ) - 1 else -1 := by
  unfold ramanujanDivisorSum
  rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]), Finset.sum_singleton]
  simp only [one_dvd, if_true, Nat.div_one,
    ArithmeticFunction.moebius_apply_prime hp, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_one, mul_one]
  split_ifs <;> ring

private theorem primeDifferenceFactor_eq_one_add {p : ℕ} (hp : p.Prime) (d : ℕ) :
    primeDifferenceFactor p d = 1 + singularWeight d p := by
  have hp₁ : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [primeDifferenceFactor, singularWeight_apply, ramanujanDivisorSum_prime hp,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  split_ifs <;> push_cast
  all_goals field_simp
  all_goals ring

private theorem singularWeight_zero_of_not_squarefree (d : ℕ) {q : ℕ} (hq : ¬Squarefree q) :
    singularWeight d q = 0 := by
  simp [singularWeight_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

theorem one_le_singularWeight_sum_primorial {Q d : ℕ} (hQ : 2 ≤ Q) (hd : 2 ∣ d) :
    (1 : ℝ) ≤ ∑ b ∈ (primorial Q).divisors, singularWeight d b := by
  have h2 : 2 ∈ (primorial Q).primeFactors := by
    rw [primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨hQ, Nat.prime_two⟩
  calc
    _ ≤ ∏ p ∈ (primorial Q).primeFactors, primeDifferenceFactor p d :=
      finite_primeDifferenceFactor_prod_ge_one _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) h2 hd
    _ = ∏ p ∈ (primorial Q).primeFactors, (1 + singularWeight d p) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact primeDifferenceFactor_eq_one_add (Nat.prime_of_mem_primeFactors hp) d
    _ = _ := (singularWeight_mult d).prodPrimeFactors_one_add_of_squarefree (squarefree_primorial Q)

theorem singularWeight_sum_primorial_eq (Q d : ℕ) :
    (∑ b ∈ (primorial Q).divisors, singularWeight d b) =
      (∑ b ∈ Finset.Icc 1 Q, singularWeight d b) +
        ∑ b ∈ (primorial Q).divisors.filter (fun b => Q < b), singularWeight d b := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := (primorial Q).divisors) (fun b => b ≤ Q)]
  simp only [Nat.not_le]
  congr 1
  apply Finset.sum_subset
  · intro b hb
    obtain ⟨hbdiv, hbQ⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hbdiv, hbQ⟩
  · intro b hb hbnot
    have hbQ := (Finset.mem_Icc.mp hb).2
    apply singularWeight_zero_of_not_squarefree
    intro hsq
    have hdiv : b ∣ primorial Q := hsq.dvd_primorial.trans (primorial_dvd_primorial hbQ)
    exact hbnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, (primorial_pos Q).ne'⟩, hbQ⟩)

theorem singularWeight_truncated_ge {Q d : ℕ} (hQ : 2 ≤ Q) (hd : 2 ∣ d)
    (htail : |∑ b ∈ (primorial Q).divisors.filter (fun b => Q < b), singularWeight d b| ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ ∑ b ∈ Finset.Icc 1 Q, singularWeight d b := by
  have h := one_le_singularWeight_sum_primorial hQ hd
  rw [singularWeight_sum_primorial_eq] at h
  linarith [(abs_le.mp htail).2]

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.Moebius

private theorem divisor_card_prod_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (q.divisors.card : ℝ) = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).prod_primeFactors hq
  have hσ (p : ℕ) (hp : p ∈ q.primeFactors) : ArithmeticFunction.sigma 0 p = 2 := by
    rw [ArithmeticFunction.sigma_zero_apply, (Nat.prime_of_mem_primeFactors hp).divisors]
    simp [(Nat.prime_of_mem_primeFactors hp).ne_one.symm]
  have hNat : q.divisors.card = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by
    rw [← ArithmeticFunction.sigma_zero_apply, ← h]
    exact Finset.prod_congr rfl hσ
  exact_mod_cast hNat

private theorem totient_prod_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  have hn : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq.ne_zero)
    simpa only [mul_comm q] using h
  rw [hn, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

private def smallPrimeFactor (p : ℕ) : ℝ := if p < 64 then 8 else 1

private theorem prime_divisor_ratio_le {p : ℕ} (hp : p.Prime) :
    2 / ((p : ℝ) - 1) ^ 2 ≤ smallPrimeFactor p / ((p : ℝ) * √(p : ℝ)) := by
  have hp₂ : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < (p : ℝ) := by linarith
  have hs₀ := Real.sqrt_pos.mpr hp₀
  have hhalf : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
    gcongr
    linarith
  calc
    _ ≤ 2 / ((p : ℝ) / 2) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hhalf
    _ = 8 / (p : ℝ) ^ 2 := by
      field_simp
      all_goals ring
    _ ≤ _ := by
      unfold smallPrimeFactor
      split_ifs with h
      · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))) hp₀.le
      · have h64 : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 64 ≤ p by omega)
        have hs : (8 : ℝ) ≤ √(p : ℝ) := by
          have h' := Real.sqrt_le_sqrt h64
          norm_num at h'
          exact h'
        have hf := mul_le_mul_of_nonneg_right hs hs₀.le
        rw [← pow_two, Real.sq_sqrt hp₀.le] at hf
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        rw [one_mul, pow_two]
        calc
          _ = (p : ℝ) * (8 * √(p : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hf hp₀.le

private theorem prod_smallPrimeFactor_le (P : Finset ℕ) :
    ∏ p ∈ P, smallPrimeFactor p ≤ (8 : ℝ) ^ 64 := by
  have hsub : P.filter (fun p => p < 64) ⊆ Finset.range 64 := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard : (P.filter (fun p => p < 64)).card ≤ 64 := by simpa using Finset.card_le_card hsub
  calc
    _ = (8 : ℝ) ^ (P.filter (fun p => p < 64)).card := by
      simp [smallPrimeFactor, Finset.prod_ite]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard

private theorem prod_sqrt_natCast (P : Finset ℕ) :
    (∏ p ∈ P, √(p : ℝ)) = √(∏ p ∈ P, (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih => simp [Finset.prod_insert hp, ih, Real.sqrt_mul (Nat.cast_nonneg p)]

theorem divisorRatio_le {q : ℕ} (hq : Squarefree q) :
    (q.divisors.card : ℝ) / (q.totient : ℝ) ^ 2 ≤
      (8 : ℝ) ^ 64 / ((q : ℝ) * √(q : ℝ)) := by
  let P := q.primeFactors
  have hprod : (∏ p ∈ P, (p : ℝ)) = (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun x : ℕ => (x : ℝ)) (Nat.prod_primeFactors_of_squarefree hq)
  calc
    _ = ∏ p ∈ P, 2 / ((p : ℝ) - 1) ^ 2 := by
      rw [divisor_card_prod_of_squarefree hq, totient_prod_of_squarefree hq, Finset.prod_div_distrib,
        Finset.prod_pow]
    _ ≤ ∏ p ∈ P, smallPrimeFactor p / ((p : ℝ) * √(p : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      exact prime_divisor_ratio_le (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ P, smallPrimeFactor p) / ((q : ℝ) * √(q : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_sqrt_natCast, hprod]
    _ ≤ _ := div_le_div_of_nonneg_right (prod_smallPrimeFactor_le P) (by positivity)

private theorem reciprocalSqrt_step {q : ℕ} (hq : 2 ≤ q) :
    1 / ((q : ℝ) * √(q : ℝ)) ≤
      2 * (1 / √((q - 1 : ℕ) : ℝ) - 1 / √(q : ℝ)) := by
  have hq₂ : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let r := √((q : ℝ) - 1)
  let s := √(q : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hr₂ : r ^ 2 = (q : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs₂ : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have hrs : r ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hid : 1 / r - 1 / s = 1 / (r * s * (r + s)) := by
    field_simp
    nlinarith
  have hden : r * s * (r + s) ≤ 2 * ((q : ℝ) * s) := by
    calc
      _ ≤ s * s * (s + s) := by gcongr
      _ = _ := by
        rw [← pow_two, hs₂]
        ring
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  change 1 / ((q : ℝ) * s) ≤ 2 * (1 / r - 1 / s)
  rw [hid, mul_one_div]
  calc
    _ = 2 / (2 * ((q : ℝ) * s)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

private theorem sum_reciprocalSqrt_tail_le (F : Finset ℕ) {Q : ℕ} (hQ : 0 < Q)
    (hF : ∀ q ∈ F, Q < q) :
    (∑ q ∈ F, 1 / ((q : ℝ) * √(q : ℝ))) ≤ 2 / √(Q : ℝ) := by
  let N := max Q (F.sup id)
  let U := (Finset.range (N - Q)).image (fun i => Q + i + 1)
  have hsub : F ⊆ U := by
    intro q hq
    have hq₁ := hF q hq
    have hqSup : q ≤ F.sup id := by simpa only [id_eq] using Finset.le_sup (f := id) hq
    have hq₂ : q ≤ N := hqSup.trans (le_max_right Q (F.sup id))
    exact Finset.mem_image.mpr ⟨q - Q - 1, Finset.mem_range.mpr (by omega), by omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  rw [Finset.sum_image]
  · let f (i : ℕ) := 1 / √((Q + i : ℕ) : ℝ)
    calc
      _ ≤ ∑ i ∈ Finset.range (N - Q), 2 * (f i - f (i + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        have h := reciprocalSqrt_step (q := Q + i + 1) (by omega)
        rw [show Q + i + 1 - 1 = Q + i by omega] at h
        simpa only [f, Nat.add_assoc] using h
      _ = 2 * (f 0 - f (N - Q)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := by
        have h : 0 ≤ f (N - Q) := by dsimp [f]; positivity
        rw [mul_sub]
        change 2 * (1 / √((Q + 0 : ℕ) : ℝ)) - 2 * f (N - Q) ≤ _
        rw [Nat.add_zero, mul_one_div]
        linarith
  · intro i _ j _ h
    change Q + i + 1 = Q + j + 1 at h
    omega

private theorem sum_abs_singularWeight_le (X q : ℕ) (hq : Squarefree q) :
    (∑ d ∈ Finset.Icc 1 X, |singularWeight d q|) ≤
      (X : ℝ) * ((q.divisors.card : ℝ) / (q.totient : ℝ) ^ 2) := by
  have hm : (μ q : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
  simp only [singularWeight_apply, hm, one_mul, abs_div, abs_of_nonneg (sq_nonneg (q.totient : ℝ))]
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [← Int.cast_abs, ← Int.cast_sum]
  exact_mod_cast sum_abs_ramanujanDivisorSum_le X q

private noncomputable def singularTail (Q d : ℕ) : ℝ :=
  ∑ b ∈ (primorial Q).divisors.filter (fun b => Q < b), singularWeight d b

theorem sum_abs_singularTail_le (X : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    (∑ d ∈ Finset.Icc 1 X, |singularTail Q d|) ≤
      (X : ℝ) * (8 : ℝ) ^ 64 * (2 / √(Q : ℝ)) := by
  let F := (primorial Q).divisors.filter (fun b => Q < b)
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 X, ∑ b ∈ F, |singularWeight d b| := by
      apply Finset.sum_le_sum
      intro d _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b ∈ F, ∑ d ∈ Finset.Icc 1 X, |singularWeight d b| := Finset.sum_comm
    _ ≤ ∑ b ∈ F, (X : ℝ) * ((8 : ℝ) ^ 64 / ((b : ℝ) * √(b : ℝ))) := by
      apply Finset.sum_le_sum
      intro b hb
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1
      have hsq := Squarefree.squarefree_of_dvd hdiv (squarefree_primorial Q)
      exact (sum_abs_singularWeight_le X b hsq).trans
        (mul_le_mul_of_nonneg_left (divisorRatio_le hsq) (by positivity))
    _ = (X : ℝ) * (8 : ℝ) ^ 64 * ∑ b ∈ F, 1 / ((b : ℝ) * √(b : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [div_eq_mul_inv, one_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_reciprocalSqrt_tail_le F hQ (fun _ hb => (Finset.mem_filter.mp hb).2)) (by positivity)

/-- The truncated singular series is bounded below outside an explicit finite exception set. -/
theorem exists_singularWeight_exceptions (X : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 8 * (8 : ℝ) ^ 64 * (X : ℝ) / √(Q : ℝ) ∧
      ∀ d, 0 < d → d ≤ X → 2 ∣ d → d ∉ E →
        (3 / 4 : ℝ) ≤ ∑ b ∈ Finset.Icc 1 Q, singularWeight d b := by
  classical
  let E := (Finset.Icc 1 X).filter fun d => (1 / 4 : ℝ) < |singularTail Q d|
  refine ⟨E, ?_, ?_⟩
  · have h : (E.card : ℝ) * (1 / 4 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 X, |singularTail Q d| := by
      calc
        _ = ∑ _d ∈ E, (1 / 4 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ d ∈ E, |singularTail Q d| :=
          Finset.sum_le_sum fun _ hd => (Finset.mem_filter.mp hd).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    have hb := h.trans (sum_abs_singularTail_le X (by omega : 0 < Q))
    calc
      _ ≤ 4 * ((X : ℝ) * (8 : ℝ) ^ 64 * (2 / √(Q : ℝ))) := by linarith
      _ = _ := by ring
  · intro d hd₀ hdX htwo hdE
    apply singularWeight_truncated_ge hQ htwo
    change |singularTail Q d| ≤ 1 / 4
    by_contra! h
    exact hdE (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₀, hdX⟩, h⟩)

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open MeasureTheory Set
open scoped ArithmeticFunction.Moebius ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A denominator and reduced residue indexing a major arc. -/
def primeArcIndices (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma fun q => (Finset.range q).filter (fun a => a.Coprime q)

noncomputable def primeArcCenter (i : Σ _ : ℕ, ℕ) : Torus :=
  ((i.2 : ℝ) / (i.1 : ℝ) : ℝ)

noncomputable def primeArcWeight (q : ℕ) : ℝ := (μ q : ℝ) / (q.totient : ℝ)

private theorem neg_fourier_primeArcCenter (q a d : ℕ) :
    fourier (-(d : ℤ)) (primeArcCenter ⟨q, a⟩) = conj (ramanujanPhase q a d) := by
  rw [primeArcCenter, fourier_coe_apply, ramanujanPhase, ← Complex.exp_conj]
  congr 1
  simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, div_one, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast, Nat.cast_mul]
  ring

private theorem sum_neg_fourier_primeArcCenter {q : ℕ} (hq : 0 < q) (d : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      fourier (-(d : ℤ)) (primeArcCenter ⟨q, a⟩)) = (ramanujanDivisorSum q d : ℂ) := by
  simp_rw [neg_fourier_primeArcCenter, ← map_sum]
  change conj (ramanujanPhaseSum q d) = _
  rw [ramanujanPhaseSum_eq_divisorSum hq, map_intCast]

/-- The sum of the full-circle main terms is the truncated singular series times the overlap. -/
theorem sum_primeArc_main_eq (Q L d : ℕ) :
    (∑ i ∈ primeArcIndices Q, (primeArcWeight i.1 : ℂ) * conj (primeArcWeight i.1 : ℂ) *
      fourier (-(d : ℤ)) (primeArcCenter i) * (L : ℂ)) =
        ((∑ q ∈ Finset.Icc 1 Q, singularWeight d q : ℝ) : ℂ) * (L : ℂ) := by
  rw [primeArcIndices, Finset.sum_sigma, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
  simp only [Complex.conj_ofReal]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_neg_fourier_primeArcCenter hq₀,
    singularWeight_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_intCast,
    Complex.ofReal_natCast, primeArcWeight, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  ring

theorem abs_primeArcWeight_le_one {q : ℕ} (hq : 0 < q) : |primeArcWeight q| ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ₀ : (0 : ℝ) < q.totient := zero_lt_one.trans_le hφ
  have hμ : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [primeArcWeight, abs_div, abs_of_pos hφ₀]
  exact (div_le_one hφ₀).2 (hμ.trans hφ)

/-- A complete reduced-residue set contributes at most one to the squared coefficient weights. -/
theorem sum_primeArcWeight_sq_le (Q : ℕ) :
    (∑ i ∈ primeArcIndices Q, primeArcWeight i.1 ^ 2) ≤ (Q : ℝ) := by
  rw [primeArcIndices, Finset.sum_sigma]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
      have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
        simp only [Nat.totient_eq_card_coprime, Nat.coprime_comm]
      change (∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q), primeArcWeight q ^ 2) ≤ 1
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq₀
      have hφ₀ : (0 : ℝ) < q.totient := zero_lt_one.trans_le hφ
      have hμ : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hμ₂ : (μ q : ℝ) ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hμ 2
      have he : (q.totient : ℝ) * (primeArcWeight q) ^ 2 = (μ q : ℝ) ^ 2 / q.totient := by
        rw [primeArcWeight]
        field_simp
      rw [he]
      exact (div_le_one hφ₀).2 (hμ₂.trans hφ)
    _ = _ := by simp

theorem card_primeArcIndices_le (Q : ℕ) : (primeArcIndices Q).card ≤ Q ^ 2 := by
  rw [primeArcIndices, Finset.card_sigma]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q := by
      apply Finset.sum_le_sum
      intro q hq
      exact (Finset.card_filter_le _ _).trans (by simpa using (Finset.mem_Icc.mp hq).2)
    _ = _ := by simp [pow_two]

def primeMajorArcs (Q : ℕ) (δ : ℝ) : Set Torus :=
  ⋃ i ∈ primeArcIndices Q, shiftedArc δ (primeArcCenter i)

theorem measurableSet_primeMajorArcs (Q : ℕ) (δ : ℝ) : MeasurableSet (primeMajorArcs Q δ) :=
  Finset.measurableSet_biUnion _ (fun i _ => (isClosed_shiftedArc δ (primeArcCenter i)).measurableSet)

/-- Rational-center prefix estimates yield the truncated singular series with explicit error. -/
theorem norm_fourierCoeff_primeMajorArcs_sub_main_le (Q : ℕ) {δ W : ℝ}
    (hδ : 0 < δ) (hhalf : δ < 1 / 2) (hW : 0 ≤ W) {T L d : ℕ} (hTL : L + d ≤ T)
    (hdisj : (↑(primeArcIndices Q) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun i j => Disjoint (shiftedArc δ (primeArcCenter i)) (shiftedArc δ (primeArcCenter j))))
    (hprefix : ∀ i ∈ primeArcIndices Q, ∀ n ≤ T,
      ‖mangoldtSum n (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (n : ℂ)‖ ≤ W) :
    let ε := W * (1 + 2 * Real.pi * δ * (T : ℝ))
    ‖fourierCoeff ((primeMajorArcs Q δ).indicator (mangoldtProduct T L)) (d : ℤ) -
      ((∑ q ∈ Finset.Icc 1 Q, singularWeight d q : ℝ) : ℂ) * (L : ℂ)‖ ≤
        (Q : ℝ) ^ 2 * (ε * ((T : ℝ) + (L : ℝ) + ε) * (2 * δ)) +
          (Q : ℝ) * (1 / (2 * δ)) := by
  intro ε
  let E : ℝ := ε * ((T : ℝ) + (L : ℝ) + ε)
  have hε : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hE : 0 ≤ E := by positivity
  have hpoint (i : Σ _ : ℕ, ℕ) (hi : i ∈ primeArcIndices Q)
      (t : Torus) (ht : t ∈ shiftedArc δ (primeArcCenter i)) :
      ‖mangoldtProduct T L t - ((primeArcWeight i.1 : ℂ) * conj (primeArcWeight i.1 : ℂ)) *
        (unweightedSum T (t - primeArcCenter i) * conj (unweightedSum L (t - primeArcCenter i)))‖ ≤ E := by
    let a : ℝ := (i.2 : ℝ) / (i.1 : ℝ)
    let γ : ℂ := (primeArcWeight i.1 : ℂ)
    obtain ⟨β, hβ, hβt⟩ := ht
    change (β : Torus) = t - primeArcCenter i at hβt
    have hβabs := abs_le.mpr hβ
    have ht' : t = ((a + β : ℝ) : Torus) := by
      rw [AddCircle.coe_add]
      have hsub : (β : Torus) = t - (a : Torus) := hβt
      rw [add_comm, hsub, sub_add_cancel]
    have hL : L ≤ T := by omega
    have hmodel (N : ℕ) (hN : N ≤ T) :
        ‖mangoldtSum N t - γ * unweightedSum N (t - primeArcCenter i)‖ ≤ ε := by
      have h := norm_mangoldtSum_sub_unweighted_le N a β γ hW
        (fun n hn => hprefix i hi n (hn.trans hN))
      rw [← ht', hβt] at h
      apply h.trans
      change _ ≤ W * (1 + 2 * Real.pi * δ * (T : ℝ))
      gcongr
    have hq : 0 < i.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hi).1).1
    have hγ : ‖γ‖ ≤ 1 := by
      simpa only [γ, Complex.norm_real, Real.norm_eq_abs] using abs_primeArcWeight_le_one hq
    refine (norm_mangoldtProduct_sub_model_le T L t _ γ hε (hmodel T le_rfl) (hmodel L hL)).trans ?_
    change _ ≤ ε * ((T : ℝ) + (L : ℝ) + ε)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hε
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ (T : ℝ) + L)
  have hbound := norm_fourierCoeff_majorUnion_sub_main_le (primeArcIndices Q)
    hδ hhalf hTL primeArcCenter (fun i => (primeArcWeight i.1 : ℂ)) (fun _ => E) hdisj hpoint
  rw [sum_primeArc_main_eq] at hbound
  refine hbound.trans ?_
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hcard : ((primeArcIndices Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast card_primeArcIndices_le Q
  exact add_le_add
    (mul_le_mul_of_nonneg_right hcard (by positivity))
    (mul_le_mul_of_nonneg_right (sum_primeArcWeight_sq_le Q) (by positivity))

end C1.A284049

end

section

namespace C1.A284049

def rationalArc (a : ℚ) (δ : ℝ) : Set ℝ := {t | |t - (a : ℝ)| ≤ δ}

theorem isClosed_rationalArc (a : ℚ) (δ : ℝ) : IsClosed (rationalArc a δ) :=
  isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const

/-- A frequency outside the major arcs has a Dirichlet approximation with a larger denominator. -/
theorem exists_minorArc_approximation {α δ : ℝ} {Q N : ℕ} (hN : 0 < N)
    (hδ : 1 / ((N : ℝ) + 1) ≤ δ)
    (hminor : ∀ a : ℚ, a.den ≤ Q → α ∉ rationalArc a δ) :
    ∃ a : ℚ, Q < a.den ∧ a.den ≤ N ∧ |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 := by
  obtain ⟨a, hdist, haN⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hden : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hone : (1 : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hN₀ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hbound : 1 / (((N : ℝ) + 1) * (a.den : ℝ)) ≤ δ := by
    apply le_trans _ hδ
    apply one_div_le_one_div_of_le hN₀
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hN₀.le
  have haQ : Q < a.den := by
    by_contra! h
    exact hminor a h (hdist.trans hbound)
  refine ⟨a, haQ, haN, hdist.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  have hdenN : (a.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
  exact mul_le_mul_of_nonneg_right (by linarith) hden.le

private theorem rational_separation {a b : ℚ} (hab : a ≠ b) :
    1 / ((a.den : ℝ) * (b.den : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  let z : ℤ := a.num * (b.den : ℤ) - b.num * (a.den : ℤ)
  have hz : z ≠ 0 := by
    intro h
    have he : (a : ℝ) = (b : ℝ) := by
      rw [Rat.cast_def, Rat.cast_def, div_eq_div_iff ha₀.ne' hb₀.ne']
      exact_mod_cast sub_eq_zero.mp h
    exact hab (by exact_mod_cast he)
  have hz₁ : (1 : ℤ) ≤ |z| := by have := abs_pos.mpr hz; omega
  have hsub : (a : ℝ) - (b : ℝ) = (z : ℝ) / ((a.den : ℝ) * (b.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [z]
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos (mul_pos ha₀ hb₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)

theorem rationalArcs_disjoint {a b : ℚ} {δ : ℝ} {Q : ℕ}
    (ha : a.den ≤ Q) (hb : b.den ≤ Q) (hab : a ≠ b)
    (hδ : 0 ≤ δ) (hsize : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    Disjoint (rationalArc a δ) (rationalArc b δ) := by
  rw [Set.disjoint_left]
  intro α hαa hαb
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  have hden : (a.den : ℝ) * (b.den : ℝ) ≤ (Q : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) hb₀.le (by positivity)
  have hsep : 2 * δ < 1 / ((a.den : ℝ) * (b.den : ℝ)) := by
    apply (lt_div_iff₀ (mul_pos ha₀ hb₀)).2
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans_lt hsize
  have hclose : |(a : ℝ) - (b : ℝ)| ≤ 2 * δ := by
    have hl : |(a : ℝ) - α| ≤ δ := by rwa [abs_sub_comm]
    have hr : |α - (b : ℝ)| ≤ δ := hαb
    calc
      _ ≤ |(a : ℝ) - α| + |α - (b : ℝ)| := abs_sub_le _ _ _
      _ ≤ 2 * δ := by linarith
  exact (not_lt_of_ge ((rational_separation hab).trans hclose)) hsep

/-- Frequencies with a good rational approximation are separated within blocks of half its denominator. -/
theorem rationalApprox_mul_sub_int_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {n : ℕ}
    (hn : 0 < n) (hnq : 2 * n ≤ a.den) (m : ℤ) :
    1 / (2 * (a.den : ℝ)) ≤ |(n : ℝ) * α - (m : ℝ)| := by
  let b : ℚ := (m : ℚ) / (n : ℚ)
  have hden_dvd : b.den ∣ n := by
    have hb : b = Rat.divInt m (n : ℤ) := by
      simpa only [b, Int.cast_natCast] using Rat.intCast_div_eq_divInt m (n : ℤ)
    rw [hb]
    exact_mod_cast Rat.den_dvd m (n : ℤ)
  have hbden : b.den ≤ n := Nat.le_of_dvd hn hden_dvd
  have hab : a ≠ b := by
    intro hab
    have h := hab ▸ hnq
    omega
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  have hn₀ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnq' : 2 * (n : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast hnq
  have hsep : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
    apply le_trans _ (rational_separation hab)
    apply one_div_le_one_div_of_le (mul_pos ha₀ hb₀)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbden) ha₀.le
  have htri := abs_sub_le (a : ℝ) α (b : ℝ)
  have hnear : |(a : ℝ) - α| ≤ 1 / (a.den : ℝ) ^ 2 := by rwa [abs_sub_comm]
  have hdist : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ 1 / (a.den : ℝ) ^ 2 + |α - (b : ℝ)| := by
    linarith
  have hr : (n : ℝ) * |α - (b : ℝ)| = |(n : ℝ) * α - (m : ℝ)| := by
    have hb : (b : ℝ) = (m : ℝ) / (n : ℝ) := by simp [b]
    calc
      _ = |(n : ℝ) * (α - (b : ℝ))| := by rw [abs_mul, abs_of_pos hn₀]
      _ = _ := by
        congr 1
        rw [hb]
        field_simp
  have hmul := mul_le_mul_of_nonneg_left hdist hn₀.le
  rw [mul_add, hr] at hmul
  have hcancel : (n : ℝ) * (1 / ((a.den : ℝ) * (n : ℝ))) = 1 / (a.den : ℝ) := by
    field_simp
  rw [hcancel, mul_one_div] at hmul
  have hsmall : (n : ℝ) / (a.den : ℝ) ^ 2 ≤ 1 / (2 * (a.den : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hnq' ha₀.le]
  have hhalf : 1 / (a.den : ℝ) = 2 * (1 / (2 * (a.den : ℝ))) := by field_simp
  linarith

end C1.A284049

end

section

namespace C1.A284049

open AddCircle Set

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem of_mem_primeArcIndices {Q : ℕ} {i : Σ _ : ℕ, ℕ} (hi : i ∈ primeArcIndices Q) :
    0 < i.1 ∧ i.1 ≤ Q ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
  obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hq₀, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨haq, hcop⟩ := Finset.mem_filter.mp ha
  exact ⟨hq₀, hqQ, Finset.mem_range.mp haq, hcop⟩

private theorem reducedFractions_ne {Q : ℕ} {i j : Σ _ : ℕ, ℕ}
    (hi : i ∈ primeArcIndices Q) (hj : j ∈ primeArcIndices Q) (hij : i ≠ j) :
    (i.2 : ℝ) / i.1 ≠ (j.2 : ℝ) / j.1 := by
  obtain ⟨q, a⟩ := i
  obtain ⟨r, b⟩ := j
  obtain ⟨hq, _, _, ha⟩ := of_mem_primeArcIndices hi
  obtain ⟨hr, _, _, hb⟩ := of_mem_primeArcIndices hj
  change (a : ℝ) / q ≠ (b : ℝ) / r
  intro he
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr₀ : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcross : a * r = b * q := by
    exact_mod_cast (div_eq_div_iff hq₀ hr₀).mp he
  have hd₁ : q ∣ a * r := hcross ▸ dvd_mul_left q b
  have hd₂ : r ∣ b * q := hcross ▸ dvd_mul_left r a
  have heq : q = r := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left hd₁) (hb.symm.dvd_of_dvd_mul_left hd₂)
  subst r
  have hab : a = b := Nat.eq_of_mul_eq_mul_right hq hcross
  subst b
  exact hij rfl

/-- Two distinct reduced fractions stay separated after any integer shift. -/
theorem primeArcCenters_separation {Q : ℕ} {i j : Σ _ : ℕ, ℕ}
    (hi : i ∈ primeArcIndices Q) (hj : j ∈ primeArcIndices Q) (hij : i ≠ j) (k : ℤ) :
    1 / ((i.1 : ℝ) * (j.1 : ℝ)) ≤ |(i.2 : ℝ) / i.1 - (j.2 : ℝ) / j.1 - (k : ℝ)| := by
  obtain ⟨hq, _, ha, _⟩ := of_mem_primeArcIndices hi
  obtain ⟨hr, _, hb, _⟩ := of_mem_primeArcIndices hj
  have hq₀ : (0 : ℝ) < i.1 := by exact_mod_cast hq
  have hr₀ : (0 : ℝ) < j.1 := by exact_mod_cast hr
  let x : ℝ := (i.2 : ℝ) / i.1
  let y : ℝ := (j.2 : ℝ) / j.1
  have hx₀ : 0 ≤ x := by positivity
  have hy₀ : 0 ≤ y := by positivity
  have hx₁ : x < 1 := (div_lt_one hq₀).mpr (by exact_mod_cast ha)
  have hy₁ : y < 1 := (div_lt_one hr₀).mpr (by exact_mod_cast hb)
  let z : ℤ := (i.2 : ℤ) * (j.1 : ℤ) - (j.2 : ℤ) * (i.1 : ℤ) - k * (i.1 : ℤ) * (j.1 : ℤ)
  have he : x - y - (k : ℝ) = (z : ℝ) / ((i.1 : ℝ) * (j.1 : ℝ)) := by
    dsimp [x, y, z]
    push_cast
    field_simp
  have hz : z ≠ 0 := by
    intro hz
    have hk : (k : ℝ) = x - y := by rw [hz, Int.cast_zero, zero_div] at he; linarith
    have hklo : (-1 : ℝ) < k := by linarith
    have hkhi : (k : ℝ) < 1 := by linarith
    have hlo : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hhi : k < 1 := by exact_mod_cast hkhi
    have hk₀ : k = 0 := by omega
    rw [hk₀, Int.cast_zero] at hk
    exact reducedFractions_ne hi hj hij (by change x = y; linarith)
  have hz₁ : (1 : ℤ) ≤ |z| := by have := abs_pos.mpr hz; omega
  change _ ≤ |x - y - (k : ℝ)|
  rw [he, abs_div, abs_of_pos (mul_pos hq₀ hr₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)

theorem primeMajorArcs_pairwiseDisjoint {Q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    (↑(primeArcIndices Q) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun i j => Disjoint (shiftedArc δ (primeArcCenter i)) (shiftedArc δ (primeArcCenter j))) := by
  intro i hi j hj hij
  rw [Set.disjoint_left]
  intro t hti htj
  obtain ⟨β, hβ, hti⟩ := hti
  obtain ⟨η, hη, htj⟩ := htj
  change (β : Torus) = t - primeArcCenter i at hti
  change (η : Torus) = t - primeArcCenter j at htj
  let x : ℝ := (i.2 : ℝ) / i.1
  let y : ℝ := (j.2 : ℝ) / j.1
  have hzero : ((x - y + β - η : ℝ) : Torus) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_sub]
    change primeArcCenter i - primeArcCenter j + (β : Torus) - (η : Torus) = 0
    rw [hti, htj]
    abel
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  have hk' : (k : ℝ) = x - y + β - η := by simpa only [zsmul_eq_mul, mul_one] using hk
  have hnear : |x - y - (k : ℝ)| ≤ 2 * δ := by
    rw [show x - y - (k : ℝ) = η - β by linarith]
    calc
      _ ≤ |η| + |β| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le η (0 : ℝ) β
      _ ≤ _ := by linarith [abs_le.mpr hβ, abs_le.mpr hη]
  obtain ⟨hq, hqQ, _, _⟩ := of_mem_primeArcIndices hi
  obtain ⟨hr, hrQ, _, _⟩ := of_mem_primeArcIndices hj
  have hprod : (i.1 : ℝ) * (j.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hqQ hrQ
  have hpos : 0 < (i.1 : ℝ) * (j.1 : ℝ) := by positivity
  have hsmall : 2 * δ < 1 / ((i.1 : ℝ) * (j.1 : ℝ)) :=
    (lt_div_iff₀ hpos).2 ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_lt hsize)
  exact (not_lt_of_ge ((primeArcCenters_separation hi hj hij k).trans hnear)) hsmall

/-- Every rational center of a permitted denominator is one of the reduced residues on the circle. -/
theorem exists_primeArcCenter_of_rat {Q : ℕ} {a : ℚ} (ha : a.den ≤ Q) :
    ∃ i ∈ primeArcIndices Q, primeArcCenter i = ((a : ℝ) : Torus) := by
  let b := Int.fract a
  let i : Σ _ : ℕ, ℕ := ⟨b.den, b.num.natAbs⟩
  have hden : b.den = a.den := Rat.den_intFract a
  have hnum : 0 ≤ b.num := Rat.num_nonneg.mpr (Int.fract_nonneg a)
  have hbnum : (b.num.natAbs : ℝ) = (b.num : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) (Int.natAbs_of_nonneg hnum)
  have hb : (b : ℝ) = (b.num.natAbs : ℝ) / b.den := by
    rw [Rat.cast_def, hbnum]
  have hb₁ : (b : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one a
  have hbden : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hab : b.num.natAbs < b.den := by
    rw [hb, div_lt_one hbden] at hb₁
    exact_mod_cast hb₁
  have hle : i.1 ≤ Q := by
    change b.den ≤ Q
    rwa [hden]
  refine ⟨i, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨b.den_pos, hle⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, b.reduced⟩⟩, ?_⟩
  change (((b.num.natAbs : ℝ) / b.den : ℝ) : Torus) = _
  rw [← hb]
  have hcast : (b : ℝ) = (a : ℝ) - (⌊a⌋ : ℤ) := by
    simp only [b, Int.fract, Rat.cast_sub, Rat.cast_intCast]
  have hfloor : (((⌊a⌋ : ℤ) : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊a⌋, by simp [zsmul_eq_mul]⟩
  rw [hcast, AddCircle.coe_sub, hfloor, sub_zero]

theorem coe_mem_primeMajorArcs_of_rationalArc {Q : ℕ} {a : ℚ} {α δ : ℝ}
    (ha : a.den ≤ Q) (hα : α ∈ rationalArc a δ) :
    (α : Torus) ∈ primeMajorArcs Q δ := by
  obtain ⟨i, hi, hc⟩ := exists_primeArcCenter_of_rat ha
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
  refine ⟨α - (a : ℝ), abs_le.mp hα, ?_⟩
  change (((α - (a : ℝ)) : ℝ) : Torus) = (α : Torus) - primeArcCenter i
  rw [hc, AddCircle.coe_sub]

/-- Frequencies outside the circle's major arcs have Dirichlet denominators larger than the cutoff. -/
theorem exists_primeMinorArc_approximation {α δ : ℝ} {Q N : ℕ} (hN : 0 < N)
    (hδ : 1 / ((N : ℝ) + 1) ≤ δ) (hminor : (α : Torus) ∉ primeMajorArcs Q δ) :
    ∃ a : ℚ, Q < a.den ∧ a.den ≤ N ∧ |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 :=
  exists_minorArc_approximation hN hδ
    (fun _ ha hα => hminor (coe_mem_primeMajorArcs_of_rationalArc ha hα))

/-- Uniform prefix control gives a positive major-arc coefficient for almost all even shifts. -/
theorem exists_primeMajorArc_lower_of_prefix (X Q : ℕ) (hQ : 2 ≤ Q)
    {δ W : ℝ} (hδ : 0 < δ) (hW : 0 ≤ W) {T L : ℕ} (hTL : L + X ≤ T)
    (hsize : 2 * δ * (Q : ℝ) ^ 2 < 1)
    (hprefix : ∀ i ∈ primeArcIndices Q, ∀ n ≤ T,
      ‖mangoldtSum n (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (n : ℂ)‖ ≤ W)
    (herror : let ε := W * (1 + 2 * Real.pi * δ * (T : ℝ))
      (Q : ℝ) ^ 2 * (ε * ((T : ℝ) + (L : ℝ) + ε) * (2 * δ)) +
        (Q : ℝ) * (1 / (2 * δ)) ≤ (L : ℝ) / 4) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 8 * (8 : ℝ) ^ 64 * (X : ℝ) / √(Q : ℝ) ∧
      ∀ d, 0 < d → d ≤ X → 2 ∣ d → d ∉ E → (L : ℝ) / 2 ≤
        (fourierCoeff ((primeMajorArcs Q δ).indicator (mangoldtProduct T L)) (d : ℤ)).re := by
  have hq : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq₂ : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hhalf : δ < 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ 2 * δ by positivity)]
  have hdisj := primeMajorArcs_pairwiseDisjoint hδ.le hsize
  obtain ⟨E, hE, hs⟩ := exists_singularWeight_exceptions X hQ
  refine ⟨E, hE, ?_⟩
  intro d hd hdx hde hdn
  let S := ∑ q ∈ Finset.Icc 1 Q, singularWeight d q
  let z := fourierCoeff ((primeMajorArcs Q δ).indicator (mangoldtProduct T L)) (d : ℤ)
  have hbound : ‖z - (S : ℂ) * (L : ℂ)‖ ≤ (L : ℝ) / 4 :=
    (norm_fourierCoeff_primeMajorArcs_sub_main_le Q hδ hhalf hW
      ((Nat.add_le_add_left hdx L).trans hTL) hdisj hprefix).trans herror
  have hre : |z.re - S * (L : ℝ)| ≤ (L : ℝ) / 4 := by
    have h := (Complex.abs_re_le_norm (z - (S : ℂ) * (L : ℂ))).trans hbound
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] using h
  have hmain : (3 / 4 : ℝ) * (L : ℝ) ≤ S * (L : ℝ) :=
    mul_le_mul_of_nonneg_right (hs d hd hdx hde hdn) (Nat.cast_nonneg _)
  linarith [(abs_le.mp hre).1]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The representative of a frequency after subtracting its nearest integer. -/
noncomputable def centeredFrequency (β : ℝ) : ℝ := β - (round β : ℤ)

theorem abs_centeredFrequency_le_half (β : ℝ) : |centeredFrequency β| ≤ 1 / 2 :=
  abs_sub_round β

theorem coe_centeredFrequency (β : ℝ) : (centeredFrequency β : Torus) = (β : Torus) := by
  have hz : (((round β : ℤ) : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round β, by simp [zsmul_eq_mul]⟩
  rw [centeredFrequency, AddCircle.coe_sub, hz, sub_zero]

/-- A geometric sum is bounded by both its cardinality and the inverse distance to the integers. -/
theorem norm_unweightedSum_centered_le (N : ℕ) {β : ℝ} (hβ : centeredFrequency β ≠ 0) :
    ‖unweightedSum N (β : Torus)‖ ≤ min (N : ℝ) (1 / (2 * |centeredFrequency β|)) := by
  refine le_min (norm_unweightedSum_le_card N _) ?_
  rw [← coe_centeredFrequency β]
  exact norm_unweightedSum_le_inv N hβ (abs_centeredFrequency_le_half β)

/-- Shifting the summation interval multiplies the geometric sum by a unit character. -/
theorem norm_shiftedUnweightedSum_eq (N : ℕ) (m : ℤ) (t : Torus) :
    ‖∑ j ∈ Finset.Icc 1 (N : ℤ), fourier (m + j) t‖ = ‖unweightedSum N t‖ := by
  simp_rw [fourier_add, ← Finset.mul_sum, norm_mul]
  have h : ‖fourier m t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [h, one_mul]
  simp only [unweightedSum, trigSum, Complex.ofReal_one, one_mul]

/-- Centered frequencies in a short block are separated by the reciprocal Dirichlet denominator. -/
theorem centeredFrequency_mul_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {u v : ℕ}
    (huv : u < v) (hblock : 2 * (v - u) ≤ a.den) :
    1 / (2 * (a.den : ℝ)) ≤ |centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α)| := by
  let m : ℤ := round ((v : ℝ) * α) - round ((u : ℝ) * α)
  have h := rationalApprox_mul_sub_int_separation a happrox (Nat.sub_pos_of_lt huv) hblock m
  have he : ((v - u : ℕ) : ℝ) * α - (m : ℝ) =
      centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α) := by
    simp only [Nat.cast_sub huv.le, m, Int.cast_sub, centeredFrequency]
    ring
  rwa [← he]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_geometricSums_of_absolute_separation {α : ℝ} {q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      1 / (2 * (q : ℝ)) ≤
        abs (|centeredFrequency ((u : ℝ) * α)| - |centeredFrequency ((v : ℝ) * α)|)) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      N + (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let b (n : ℕ) := ⌊2 * (q : ℝ) * |f n|⌋₊
  let g (j : ℕ) : ℝ := if j = 0 then N else (q : ℝ) / (j : ℝ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscaled (n : ℕ) : 0 ≤ 2 * (q : ℝ) * |f n| := by positivity
  have hb (n : ℕ) : (b n : ℝ) ≤ 2 * (q : ℝ) * |f n| := Nat.floor_le (hscaled n)
  have hlt (n : ℕ) : 2 * (q : ℝ) * |f n| < (b n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcap (n : ℕ) : b n ≤ q := by
    apply Nat.floor_le_of_le
    calc
      _ ≤ 2 * (q : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (abs_centeredFrequency_le_half _) (by positivity)
      _ = _ := by ring
  have hinj : Set.InjOn b ↑S := by
    intro u hu v hv he
    by_contra hne
    have hlo := hb u
    have hhi := hlt u
    rw [he] at hlo hhi
    have hvlo := hb v
    have hvhi := hlt v
    have hclose : abs (2 * (q : ℝ) * |f u| - 2 * (q : ℝ) * |f v|) < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (q : ℝ))] at hclose
    have hfar := mul_le_mul_of_nonneg_left (hsep u hu v hv hne) (by positivity : 0 ≤ 2 * (q : ℝ))
    change 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) ≤ 2 * (q : ℝ) * abs (|f u| - |f v|) at hfar
    have hone : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
    linarith
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ g (b n) := by
    by_cases hb₀ : b n = 0
    · simp only [g, if_pos hb₀]
      exact hN n hn
    · simp only [g, if_neg hb₀]
      have hbpos : 0 < (b n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb₀
      have hf₀ : f n ≠ 0 := by
        intro he
        have h := hb n
        rw [he, abs_zero, mul_zero] at h
        linarith
      refine (norm_unweightedSum_centered_le (M n) hf₀).trans ((min_le_right _ _).trans ?_)
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * |f n|) hbpos).2
      nlinarith only [hb n]
  have himage : S.image b ⊆ insert 0 (Finset.Icc 1 q) := by
    intro j hj
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
    by_cases hn : b n = 0
    · simp [hn]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hcap n⟩)
  calc
    _ ≤ ∑ n ∈ S, g (b n) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ S.image b, g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ insert 0 (Finset.Icc 1 q), g j :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun j _ _ => by dsimp [g]; split_ifs <;> positivity)
    _ = _ := by
      have hz : g 0 = N := by simp [g]
      rw [Finset.sum_insert (by simp), hz, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [g, if_neg hj₀]
      ring

private theorem sum_norm_unweightedSum_shortBlock_of_bound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * N + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let P : Finset ℕ := S.filter (fun n => 0 ≤ f n)
  let C : Finset ℕ := S.filter (fun n => ¬ 0 ≤ f n)
  have hsep (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (hne : u ≠ v) :
      1 / (2 * (a.den : ℝ)) ≤ |f u - f v| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      exact centeredFrequency_mul_separation a happrox h (hblock u hu v hv h)
    · exact centeredFrequency_mul_separation a happrox h (hblock v hv u hu h)
  have hP := sum_geometricSums_of_absolute_separation (α := α) a.den_pos P N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_nonneg hu₀, abs_of_nonneg hv₀]
      exact hsep u huS v hvS hne)
  have hC := sum_geometricSums_of_absolute_separation (α := α) a.den_pos C N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_neg (lt_of_not_ge hu₀), abs_of_neg (lt_of_not_ge hv₀)]
      rw [show -f u - -f v = -(f u - f v) by ring, abs_neg]
      exact hsep u huS v hvS hne)
  have hsum := add_le_add hP hC
  dsimp only [P, C] at hsum
  rw [Finset.sum_filter_add_sum_filter_not] at hsum
  exact hsum.trans_eq (by ring)

/-- A short block of geometric sums costs two peak terms and a harmonic sum. -/
theorem sum_norm_unweightedSum_shortBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℕ) (M : ℕ → ℕ) (hM : ∀ n ∈ S, M n ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (N : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
  sum_norm_unweightedSum_shortBlock_of_bound a happrox S N M (by positivity)
    (fun n hn => (norm_unweightedSum_le_card _ _).trans (by exact_mod_cast hM n hn)) hblock

private theorem sum_reciprocal_le_one_add_log (q : ℕ) :
    (∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
  have h := harmonic_le_one_add_log q
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

/-- Short blocks of positive multiples next to zero have no large peak term. -/
theorem sum_norm_unweightedSum_initialBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (M : ℕ → ℕ) (hsmall : ∀ n ∈ S, 0 < n ∧ 2 * n ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (a.den : ℝ) * (2 + Real.log (a.den : ℝ)) := by
  have hq : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hnorm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ (a.den : ℝ) := by
    obtain ⟨hp, hb⟩ := hsmall n hn
    have hgap := centeredFrequency_mul_separation a happrox hp (by simpa only [Nat.sub_zero] using hb)
    have hzero : centeredFrequency 0 = 0 := by simp [centeredFrequency]
    simp only [Nat.cast_zero, zero_mul, hzero, sub_zero] at hgap
    have hne : centeredFrequency ((n : ℝ) * α) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hgap
      exact (not_lt_of_ge hgap) (by positivity)
    have hmain := (norm_unweightedSum_centered_le (M n) hne).trans (min_le_right _ _)
    refine hmain.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (a.den : ℝ))).1 hgap
    nlinarith only [h]
  have hblock (u : ℕ) (_ : u ∈ S) (v : ℕ) (hv : v ∈ S) (_ : u < v) :
      2 * (v - u) ≤ a.den :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hsmall v hv).2
  calc
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
      sum_norm_unweightedSum_shortBlock_of_bound a happrox S a.den M hq.le hnorm hblock
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)) := by
      gcongr
      exact sum_reciprocal_le_one_add_log a.den
    _ = _ := by ring

/-- Splitting an interval into blocks of half the denominator gives a uniform geometric-sum bound. -/
theorem sum_norm_unweightedSum_le_of_dirichlet {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (U N : ℕ) (M : ℕ → ℕ)
    (hU : ∀ n ∈ S, n ≤ U) (hM : ∀ n ∈ S, M n ≤ N) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((U / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let w := a.den / 2 + 1
  let B := Finset.range (U / w + 1)
  let g (n : ℕ) := n / w
  have hw : 0 < w := by dsimp [w]; omega
  have hmaps (n : ℕ) (hn : n ∈ S) : g n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hU n hn)))
  have hblock (b u v : ℕ) (hu : u ∈ S.filter (fun n => g n = b))
      (hv : v ∈ S.filter (fun n => g n = b)) (huv : u < v) : 2 * (v - u) ≤ a.den := by
    have he : u / w = v / w := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have hu' := Nat.mod_add_div u w
    have hv' := Nat.mod_add_div v w
    rw [he] at hu'
    have hrem := Nat.mod_lt v hw
    have hdiff : v - u ≤ w - 1 := by omega
    have hwidth : 2 * (w - 1) ≤ a.den := by dsimp [w]; omega
    exact (Nat.mul_le_mul_left 2 hdiff).trans hwidth
  have hharm := sum_reciprocal_le_one_add_log a.den
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _b ∈ B, (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      refine (sum_norm_unweightedSum_shortBlock_le a happrox _ N M
        (fun n hn => hM n (Finset.mem_filter.mp hn).1)
        (fun u hu v hv huv => hblock b u v hu hv huv)).trans ?_
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, w]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A dyadic block in a Type I sum has a uniform bound even when each prefix
length is chosen independently. -/
theorem sum_norm_unweightedSum_dyadicBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T L : ℕ) (hL : 0 < L) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, L ≤ n ∧ n ≤ 2 * L) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      16 * ((T : ℝ) / (a.den : ℝ)) +
        (8 * (L : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ)) := by
  let q := a.den
  let w := q / 2 + 1
  let H := 1 + Real.log (q : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast a.den_pos
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast a.den_pos)
  have hH : 0 ≤ H := by dsimp [H]; linarith
  by_cases hsmall : 4 * L ≤ q
  · have hs (n : ℕ) (hn : n ∈ S) : 0 < n ∧ 2 * n ≤ a.den := by
      obtain ⟨hnL, hnU⟩ := hS n hn
      exact ⟨hL.trans_le hnL, by change _ ≤ q; omega⟩
    calc
      _ ≤ 2 * (q : ℝ) * (2 + Real.log (q : ℝ)) :=
        sum_norm_unweightedSum_initialBlock_le a happrox S P hs
      _ ≤ 4 * (q : ℝ) * H := by dsimp [H]; nlinarith only [mul_nonneg hq.le hlog]
      _ ≤ _ := by
        change 4 * (q : ℝ) * H ≤ 16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        have h₁ : 0 ≤ (T : ℝ) / (q : ℝ) := by positivity
        have h₂ : 0 ≤ (L : ℝ) * H := by positivity
        nlinarith only [h₁, h₂]
  · have hP' (n : ℕ) (hn : n ∈ S) : P n ≤ T / L :=
      (hP n hn).trans (Nat.div_le_div_left (hS n hn).1 hL)
    have hraw := sum_norm_unweightedSum_le_of_dirichlet a happrox S (2 * L) (T / L) P
      (fun n hn => (hS n hn).2) hP'
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hnum : ((2 * L) / w) * q ≤ 4 * L := by
      calc
        _ ≤ ((2 * L) / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * (((2 * L) / w) * w) := by ring
        _ ≤ _ := by
          have h := Nat.div_mul_le_self (2 * L) w
          omega
    have hcount : (((2 * L) / w + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (q : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      exact (le_div_iff₀ hq).2 (by exact_mod_cast hnum)
    have hlen : ((T / L : ℕ) : ℝ) ≤ (T : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL').2 (by exact_mod_cast Nat.div_mul_le_self T L)
    have hpeak : 4 * (L : ℝ) / (q : ℝ) + 1 ≤ 8 * (L : ℝ) / (q : ℝ) := by
      have hlt : (q : ℝ) < 4 * (L : ℝ) := by exact_mod_cast lt_of_not_ge hsmall
      have hone := (le_div_iff₀ hq).2 (show (1 : ℝ) * (q : ℝ) ≤ 4 * (L : ℝ) by linarith)
      calc
        _ ≤ 4 * (L : ℝ) / (q : ℝ) + 4 * (L : ℝ) / (q : ℝ) := add_le_add le_rfl hone
        _ = _ := by ring
    change _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) at hraw
    calc
      _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) := hraw
      _ ≤ (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ)) + 2 * (q : ℝ) * H) := by
        gcongr
      _ = (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 2 * (q : ℝ)) * H := by
        field_simp; ring
      _ ≤ (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 4 * (q : ℝ)) * H := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hpeak (by positivity)
        · apply mul_le_mul_of_nonneg_right _ hH
          linarith
      _ = _ := by
        change (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
          (8 * (L : ℝ) + 4 * (q : ℝ)) * H =
          16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        field_simp; ring

/-- Summing the dyadic block estimate gives a Type I bound for arbitrary prefix lengths. -/
theorem sum_norm_unweightedSum_typeI_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ D) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) *
        (16 * ((T : ℝ) / (a.den : ℝ)) +
          (8 * (D : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let B := Finset.range (Nat.log 2 D + 1)
  let H := 1 + Real.log (a.den : ℝ)
  let C := 16 * ((T : ℝ) / (a.den : ℝ)) + (8 * (D : ℝ) + 4 * (a.den : ℝ)) * H
  have hH : 0 ≤ H := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ a.den by exact_mod_cast a.den_pos)
    dsimp [H]
    linarith
  by_cases hD : D = 0
  · have hS₀ : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
      have := hS n hn
      omega
    rw [hS₀, Finset.sum_empty]
    positivity
  have hmaps (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS n hn).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ B, C := by
      apply Finset.sum_le_sum
      intro k hk
      let L := 2 ^ k
      have hL : 0 < L := by dsimp [L]; positivity
      have hLD : L ≤ D := by
        have hk' : k ≤ Nat.log 2 D := by
          have h := Finset.mem_range.mp hk
          omega
        exact (Nat.pow_le_pow_right (by decide) hk').trans (Nat.pow_log_le_self 2 hD)
      have hb (n : ℕ) (hn : n ∈ S.filter (fun n => Nat.log 2 n = k)) :
          L ≤ n ∧ n ≤ 2 * L := by
        obtain ⟨hnS, he⟩ := Finset.mem_filter.mp hn
        have h₁ := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hS n hnS).1)
        have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        rw [he] at h₁ h₂
        exact ⟨h₁, by rw [Nat.pow_succ, Nat.mul_comm] at h₂; exact h₂.le⟩
      refine (sum_norm_unweightedSum_dyadicBlock_le a happrox _ T L hL P hb
        (fun n hn => hP n (Finset.mem_filter.mp hn).1)).trans ?_
      change 16 * _ + (8 * (L : ℝ) + 4 * (a.den : ℝ)) * H ≤ C
      dsimp [C]
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, C, H]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def arithmeticExpSum (T : ℕ) (f : ArithmeticFunction ℝ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 T, (f n : ℂ) * fourier (n : ℤ) t

private theorem natSum_eq_trigSum (T : ℕ) (w : ℕ → ℝ) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 T, (w n : ℂ) * fourier (n : ℤ) t) =
      trigSum (Finset.Icc 1 (T : ℤ)) (fun n => w n.toNat) t := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hI : (Finset.Icc 1 T).map e = Finset.Icc (1 : ℤ) (T : ℤ) := by
    ext n
    constructor
    · intro hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      change (k : ℤ) ∈ Finset.Icc 1 (T : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_map.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change (n.toNat : ℤ) = n
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

theorem arithmeticExpSum_vonMangoldt (T : ℕ) (t : Torus) :
    arithmeticExpSum T Λ t = mangoldtSum T t :=
  natSum_eq_trigSum T _ t

theorem unweightedSum_eq_natSum (T : ℕ) (t : Torus) :
    unweightedSum T t = ∑ n ∈ Finset.Icc 1 T, fourier (n : ℤ) t := by
  simpa only [Complex.ofReal_one, one_mul, unweightedSum] using
    (natSum_eq_trigSum T (fun _ => 1) t).symm

theorem arithmeticExpSum_add (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f + g) t = arithmeticExpSum T f t + arithmeticExpSum T g t := by
  simp only [arithmeticExpSum, ArithmeticFunction.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib]

theorem arithmeticExpSum_sub (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f - g) t = arithmeticExpSum T f t - arithmeticExpSum T g t := by
  have h (n : ℕ) : (f - g) n = f n - g n := rfl
  simp only [arithmeticExpSum, h, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]

/-- Dirichlet convolution under a finite exponential sum becomes a sum over a hyperbola. -/
theorem arithmeticExpSum_mul (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f * g) t =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) *
        ∑ e ∈ Finset.Icc 1 (T / d), (g e : ℂ) * fourier ((d : ℤ) * (e : ℤ)) t := by
  let S := (Finset.Icc 1 T).sigma (fun n => n.divisorsAntidiagonal)
  let R := (Finset.Icc 1 T).sigma (fun d => Finset.Icc 1 (T / d))
  let φ (p : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.2.1, p.2.2⟩
  have hS (p : Σ _ : ℕ, ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ T ∧ p.2.1 * p.2.2 = p.1 := by
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hl, hu, (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
  calc
    _ = ∑ p ∈ S, ((f p.2.1 : ℂ) * (g p.2.2 : ℂ)) * fourier (p.1 : ℤ) t := by
      dsimp only [arithmeticExpSum, S]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    _ = ∑ p ∈ R, ((f p.1 : ℂ) * (g p.2 : ℂ)) * fourier ((p.1 : ℤ) * (p.2 : ℤ)) t := by
      refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hn, hT, heq⟩ := hS p hp
        have hprod : 0 < p.2.1 * p.2.2 := by rwa [heq]
        have hd := Nat.pos_of_mul_pos_right hprod
        have he := Nat.pos_of_mul_pos_left hprod
        have hdT : p.2.1 ≤ T := (Nat.le_mul_of_pos_right _ he).trans (heq ▸ hT)
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd, hdT⟩, Finset.mem_Icc.mpr ⟨he, ?_⟩⟩
        apply (Nat.le_div_iff_mul_le hd).2
        change p.2.2 * p.2.1 ≤ T
        simpa only [mul_comm p.2.2 p.2.1, heq] using hT
      · intro p hp z hz he
        have hpair₁ := congrArg (fun s : Σ _ : ℕ, ℕ => s.1) he
        have hpair₂ := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
        change p.2.1 = z.2.1 at hpair₁
        change p.2.2 = z.2.2 at hpair₂
        have hfirst : p.1 = z.1 := by
          rw [← (hS p hp).2.2, ← (hS z hz).2.2, hpair₁, hpair₂]
        exact Sigma.ext hfirst (heq_of_eq (Prod.ext hpair₁ hpair₂))
      · intro p hp
        obtain ⟨hd, he⟩ := Finset.mem_sigma.mp hp
        have hd₀ := (Finset.mem_Icc.mp hd).1
        obtain ⟨he₀, heT⟩ := Finset.mem_Icc.mp he
        have hprod : 0 < p.1 * p.2 := Nat.mul_pos hd₀ he₀
        have hT : p.1 * p.2 ≤ T := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hd₀).mp heT
        refine ⟨⟨p.1 * p.2, p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_Icc.mpr ⟨hprod, hT⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩
      · intro p hp
        dsimp only [φ]
        rw [← Nat.cast_mul, (hS p hp).2.2]
    _ = _ := by
      dsimp only [R]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Truncate the support of an arithmetic function at a natural-number cutoff. -/
def vaughanCutoff (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- The four sums in Vaughan's identity with their exact finite cutoffs. -/
theorem mangoldtSum_vaughan (T U V : ℕ) (t : Torus) :
    let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
    let v := vaughanCutoff V Λ
    mangoldtSum T t =
      arithmeticExpSum T v t +
      arithmeticExpSum T (u * ArithmeticFunction.log) t -
      arithmeticExpSum T (u * v * ζ) t +
      arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t := by
  intro u v
  rw [← arithmeticExpSum_vonMangoldt]
  have hv : Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ :=
    vaughan_identity U V
  calc
    _ = arithmeticExpSum T (v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ) t :=
      congrArg (fun f => arithmeticExpSum T f t) hv
    _ = _ := by
      simp only [arithmeticExpSum_add, arithmeticExpSum_sub, mul_assoc]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def residueMangoldtPrefix (N q r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N with n % q = r, Λ n

noncomputable def residueMangoldtMean (N q r : ℕ) : ℝ :=
  if r.Coprime q then (N : ℝ) / (q.totient : ℝ) else 0

private theorem fourier_primeArcCenter_eq_phase (q a n : ℕ) :
    fourier (n : ℤ) (primeArcCenter ⟨q, a⟩) = ramanujanPhase q n a := by
  rw [primeArcCenter, fourier_coe_apply, ramanujanPhase]
  apply congrArg Complex.exp
  simp only [Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, div_one, Nat.cast_mul]
  ring

private theorem ramanujanPhase_mod (q a n : ℕ) (hq : 0 < q) :
    ramanujanPhase q (n % q) a = ramanujanPhase q n a := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have phase (r : ℕ) : ramanujanPhase q r a = ZMod.stdAddChar ((r : ZMod q) * (a : ZMod q)) := by
    rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [ramanujanPhase, Int.cast_natCast]
  rw [phase, phase, ZMod.natCast_mod]

theorem mangoldtSum_primeArcCenter_eq_residuePrefix (N q a : ℕ) (hq : 0 < q) :
    mangoldtSum N (primeArcCenter ⟨q, a⟩) =
      ∑ r ∈ Finset.range q, (residueMangoldtPrefix N q r : ℂ) * ramanujanPhase q r a := by
  rw [← arithmeticExpSum_vonMangoldt]
  have hm (n : ℕ) (_ : n ∈ Finset.Icc 1 N) : n % q ∈ Finset.range q :=
    Finset.mem_range.mpr (Nat.mod_lt n hq)
  unfold arithmeticExpSum
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [residueMangoldtPrefix, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have he := (Finset.mem_filter.mp hn).2
  rw [fourier_primeArcCenter_eq_phase, ← ramanujanPhase_mod q a n hq, he]

private theorem ramanujanPhaseSum_of_coprime {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ramanujanPhaseSum q a = (μ q : ℂ) := by
  rw [ramanujanPhaseSum_eq_divisorSum hq, ramanujanDivisorSum]
  have hq₀ : q ≠ 0 := hq.ne'
  have hs : (∑ e ∈ q.divisors, if e ∣ a then (e : ℤ) * μ (q / e) else 0) = μ q := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro e he hne
      have hd : ¬e ∣ a := by
        intro hd
        have hg := Nat.dvd_gcd hd (Nat.mem_divisors.mp he).1
        change a.gcd q = 1 at ha
        rw [ha] at hg
        exact hne (Nat.dvd_one.mp hg)
      simp only [if_neg hd]
    · intro hmiss
      exact (hmiss (Nat.mem_divisors.mpr ⟨one_dvd _, hq₀⟩)).elim
  exact congrArg (fun z : ℤ => (z : ℂ)) hs

private theorem sum_residueMangoldtMean_phase (N q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    (∑ r ∈ Finset.range q, (residueMangoldtMean N q r : ℂ) * ramanujanPhase q r a) =
      (primeArcWeight q : ℂ) * (N : ℂ) := by
  have he (r : ℕ) : (residueMangoldtMean N q r : ℂ) * ramanujanPhase q r a =
      if r.Coprime q then ((N : ℂ) / (q.totient : ℂ)) * ramanujanPhase q r a else 0 := by
    by_cases hr : r.Coprime q
    · simp only [residueMangoldtMean, if_pos hr, Complex.ofReal_div, Complex.ofReal_natCast]
    · simp only [residueMangoldtMean, if_neg hr, Complex.ofReal_zero, zero_mul]
  simp_rw [he]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change ((N : ℂ) / (q.totient : ℂ)) * ramanujanPhaseSum q a = _
  rw [ramanujanPhaseSum_of_coprime hq ha, primeArcWeight]
  simp only [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  ring

/-- A uniform progression-prefix error controls the rational-center error. -/
theorem norm_mangoldtSum_primeArcCenter_sub_le_of_residue (N q a : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    {B : ℝ} (hB : ∀ r < q, |residueMangoldtPrefix N q r - residueMangoldtMean N q r| ≤ B) :
    ‖mangoldtSum N (primeArcCenter ⟨q, a⟩) - (primeArcWeight q : ℂ) * (N : ℂ)‖ ≤ (q : ℝ) * B := by
  rw [mangoldtSum_primeArcCenter_eq_residuePrefix N q a hq, ← sum_residueMangoldtMean_phase N q a hq ha,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.range q, ‖(residueMangoldtPrefix N q r : ℂ) * ramanujanPhase q r a -
        (residueMangoldtMean N q r : ℂ) * ramanujanPhase q r a‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range q, B := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hp : ‖ramanujanPhase q r a‖ = 1 := by
        rw [← fourier_primeArcCenter_eq_phase, fourier_apply, Circle.norm_coe]
      rw [← sub_mul, norm_mul, hp, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hB r (Finset.mem_range.mp hr)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.vonMangoldt

noncomputable def noncoprimeMangoldtPrefix (N q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N with ¬n.Coprime q, Λ n

theorem noncoprimeMangoldtPrefix_nonneg (N q : ℕ) : 0 ≤ noncoprimeMangoldtPrefix N q :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- Outside the units modulo q, only powers of primes dividing q contribute. -/
theorem noncoprimeMangoldtPrefix_le (N q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    noncoprimeMangoldtPrefix N q ≤ ((q : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬n.Coprime q)
  let S' := S.filter IsPrimePow
  let P := Finset.range (q + 1) ×ˢ Finset.range (Nat.log 2 N + 1)
  have hcut : (∑ n ∈ S', Λ n) = ∑ n ∈ S, Λ n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hmiss => ?_
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hp => hmiss (Finset.mem_filter.mpr ⟨hn, hp⟩))
  have himage : S' ⊆ P.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hS, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, hnc⟩ := Finset.mem_filter.mp hS
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpd : p ∣ q := by
      by_contra hnd
      have hc := Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hnd)
      exact hnc (hpk ▸ hc)
    have hpq := Nat.le_of_dvd hq hpd
    have htop : p ^ k ≤ N := hpk.le.trans (Finset.mem_Icc.mp hI).2
    have hkN : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans htop)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpq), Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)⟩, hpk⟩
  have hcard : S'.card ≤ (q + 1) * (Nat.log 2 N + 1) := by
    calc
      _ ≤ (P.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := Finset.card_le_card himage
      _ ≤ P.card := Finset.card_image_le
      _ = _ := by simp [P]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  change (∑ n ∈ S, Λ n) ≤ _
  rw [← hcut]
  calc
    _ ≤ ∑ _n ∈ S', Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hu))
    _ = (S'.card : ℝ) * Real.log (N : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog

theorem abs_residueMangoldtPrefix_sub_mean_le_of_not_coprime (N q r : ℕ) (hr : ¬r.Coprime q) :
    |residueMangoldtPrefix N q r - residueMangoldtMean N q r| ≤ noncoprimeMangoldtPrefix N q := by
  have hN : 0 ≤ residueMangoldtPrefix N q r := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [residueMangoldtMean, if_neg hr, sub_zero, abs_of_nonneg hN]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hnI, hnr⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnI, fun hcop => hr ?_⟩
    rw [← hnr, ZMod.coprime_mod_iff_coprime]
    exact hcop
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.vonMangoldt

noncomputable def twistedMangoldtPrefix (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Λ n : ℂ)

private noncomputable def principalTerm (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then N else 0

noncomputable def twistedMangoldtError (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  twistedMangoldtPrefix N χ - principalTerm N χ

/-- Character orthogonality turns a uniform twisted-sum estimate into a residue-class estimate. -/
theorem abs_residueMangoldtPrefix_sub_mean_le_of_characters (N q r : ℕ) (hq : 0 < q)
    (hr : r < q) (hc : r.Coprime q)
    {B : ℝ} (hB : ∀ χ : DirichletCharacter ℂ q, ‖twistedMangoldtError N χ‖ ≤ B) :
    |residueMangoldtPrefix N q r - residueMangoldtMean N q r| ≤ B := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let φ := q.totient
  have hφ : 0 < (φ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφ₀ : (φ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  let u := (r : ZMod q)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime r q).mpr hc
  have huinv : IsUnit u⁻¹ := by
    obtain ⟨v, hv⟩ := hu
    rw [← hv, ZMod.inv_coe_unit]
    exact (v⁻¹).isUnit
  have hres (n : ℕ) : u = (n : ZMod q) ↔ n % q = r := by
    change (r : ZMod q) = (n : ZMod q) ↔ _
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, eq_comm]
  have hprefix : (∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * twistedMangoldtPrefix N χ) =
      (φ : ℂ) * (residueMangoldtPrefix N q r : ℂ) := by
    unfold twistedMangoldtPrefix
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    rw [residueMangoldtPrefix, Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n % q = r
    · simp only [if_pos hn, if_pos ((hres n).2 hn), φ]
    · have hz : u ≠ (n : ZMod q) := fun he => hn ((hres n).1 he)
      simp only [if_neg hn, if_neg hz, Complex.ofReal_zero, zero_mul, mul_zero]
  have hprincipal : (∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * principalTerm N χ) = (N : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · simp only [principalTerm, if_true, MulChar.one_apply huinv, one_mul]
    · intro χ _ hχ
      simp only [principalTerm, if_neg hχ, mul_zero]
    · simp
  have hsum : (∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * twistedMangoldtError N χ) =
      (φ : ℂ) * (↑(residueMangoldtPrefix N q r - residueMangoldtMean N q r) : ℂ) := by
    simp_rw [twistedMangoldtError, mul_sub, Finset.sum_sub_distrib, hprefix, hprincipal]
    simp only [residueMangoldtMean, if_pos hc, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, mul_sub]
    congr 1
    change (N : ℂ) = (φ : ℂ) * ((N : ℂ) / (φ : ℂ))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hφ₀]
  have hupper : ‖∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * twistedMangoldtError N χ‖ ≤ (φ : ℝ) * B := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ u⁻¹ * twistedMangoldtError N χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hB χ)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hupper
  exact (mul_le_mul_iff_of_pos_left hφ).1 hupper

/-- Inducing a character changes the twisted prefix only outside the units. -/
theorem norm_twistedMangoldtError_le_of_primitive (N q : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) {B : ℝ}
    (hB : ∀ d ≤ q, 0 < d → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      ‖twistedMangoldtError N ψ‖ ≤ B) :
    ‖twistedMangoldtError N χ‖ ≤ B + noncoprimeMangoldtPrefix N q := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let ψ := χ.primitiveCharacter
  have hprincipal : χ = 1 ↔ ψ = 1 := by
    constructor
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
    · intro hψ
      have he := congrArg (DirichletCharacter.changeLevel χ.conductor_dvd_level) hψ
      simpa only [ψ, DirichletCharacter.changeLevel_primitiveCharacter, DirichletCharacter.changeLevel_one] using he
  have hmain : principalTerm N χ = principalTerm N ψ := by
    unfold principalTerm
    by_cases hχ : χ = 1
    · simp only [if_pos hχ, if_pos (hprincipal.mp hχ)]
    · simp only [if_neg hχ, if_neg (fun h => hχ (hprincipal.mpr h))]
  have hdiff : ‖twistedMangoldtPrefix N χ - twistedMangoldtPrefix N ψ‖ ≤
      noncoprimeMangoldtPrefix N q := by
    rw [twistedMangoldtPrefix, twistedMangoldtPrefix, ← Finset.sum_sub_distrib,
      noncoprimeMangoldtPrefix, Finset.sum_filter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases hcop : n.Coprime q
    · have he := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast] at he
      simp only [ψ, he, sub_self, norm_zero, if_neg (not_not_intro hcop)]
      exact le_rfl
    · have hz : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu))
      rw [hz, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, if_pos hcop]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one _)
  have hd : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
  have hψ := hB χ.conductor (Nat.le_of_dvd hq χ.conductor_dvd_level) hd ψ χ.primitiveCharacter_isPrimitive
  have heq : twistedMangoldtError N χ = twistedMangoldtError N ψ +
      (twistedMangoldtPrefix N χ - twistedMangoldtPrefix N ψ) := by
    unfold twistedMangoldtError
    rw [hmain]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hψ hdiff)

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ArithmeticFunction.vonMangoldt

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_mangoldtSum_sub_mean_trivial (N q : ℕ) (hq : 0 < q) (t : Torus) :
    ‖mangoldtSum N t - (primeArcWeight q : ℂ) * (N : ℂ)‖ ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hsum : ‖mangoldtSum N t‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
    rw [← arithmeticExpSum_vonMangoldt, arithmeticExpSum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
        have hphase : ‖fourier (n : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
        rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hu))
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  have hweight : ‖(primeArcWeight q : ℂ) * (N : ℂ)‖ ≤ (N : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_primeArcWeight_le_one hq)
  calc
    _ ≤ ‖mangoldtSum N t‖ + ‖(primeArcWeight q : ℂ) * (N : ℂ)‖ := norm_sub_le _ _
    _ ≤ (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) := add_le_add hsum hweight
    _ = _ := by ring

/-- A primitive character estimate and the nonunit contribution bound the rational prefix. -/
theorem norm_mangoldtSum_primeArcCenter_sub_le_of_primitive (N q a : ℕ)
    (hq : 0 < q) (ha : a.Coprime q) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ d ≤ q, 0 < d → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      ‖twistedMangoldtError N ψ‖ ≤ B) :
    ‖mangoldtSum N (primeArcCenter ⟨q, a⟩) - (primeArcWeight q : ℂ) * (N : ℂ)‖ ≤
      (q : ℝ) * (B + noncoprimeMangoldtPrefix N q) := by
  apply norm_mangoldtSum_primeArcCenter_sub_le_of_residue N q a hq ha
  intro r hr
  by_cases hc : r.Coprime q
  · exact abs_residueMangoldtPrefix_sub_mean_le_of_characters N q r hq hr hc
      (fun χ => norm_twistedMangoldtError_le_of_primitive N q hq χ hB)
  · exact (abs_residueMangoldtPrefix_sub_mean_le_of_not_coprime N q r hc).trans
      (le_add_of_nonneg_left hB₀)

/-- The primitive character estimate needed at the eventual power-of-four scales. -/
def PrimitiveMangoldtEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ, 0 < d →
    (d : ℝ) ≤ Real.log (N : ℝ) ^ 40 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ‖twistedMangoldtError N χ‖ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 240

theorem rational_prefix_large_of_primitive {N₀ N q a : ℕ} {H X C : ℝ}
    (hH : 16 ≤ H) (hX : 0 < X) (hC : 0 ≤ C) (hcoef : 4 * C * (4 : ℝ) ^ 240 ≤ H)
    (hpolynomial : 16 * H ^ 222 ≤ X) (hN : 0 < N) (hNN₀ : N₀ ≤ N)
    (hNX : (N : ℝ) ≤ 2 * X) (hq : 0 < q) (ha : a.Coprime q) (hqH : (q : ℝ) ≤ H ^ 20)
    (hlog₀ : H / 4 ≤ Real.log (N : ℝ)) (hlog₁ : Real.log (N : ℝ) ≤ 2 * H)
    (hcount : (Nat.log 2 N : ℝ) + 1 ≤ 2 * H)
    (hprim : ∀ M ≥ N₀, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ Real.log (M : ℝ) ^ 40 →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖twistedMangoldtError M χ‖ ≤ C * (M : ℝ) / Real.log (M : ℝ) ^ 240) :
    ‖mangoldtSum N (primeArcCenter ⟨q, a⟩) - (primeArcWeight q : ℂ) * (N : ℂ)‖ ≤ X / H ^ 180 := by
  let L := Real.log (N : ℝ)
  let B := C * (N : ℝ) / L ^ 240
  have hHp : 0 < H := by linarith only [hH]
  have hH₁ : 1 ≤ H := by linarith only [hH]
  have hLp : 0 < L := lt_of_lt_of_le (by positivity : 0 < H / 4) hlog₀
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hqL : (q : ℝ) ≤ L ^ 40 := by
    have hsq : H ≤ (H / 4) ^ 2 := by
      have hx := mul_le_mul_of_nonneg_right hH hHp.le
      nlinarith only [hx]
    calc
      _ ≤ H ^ 20 := hqH
      _ ≤ ((H / 4) ^ 2) ^ 20 := pow_le_pow_left₀ hHp.le hsq _
      _ = (H / 4) ^ 40 := by rw [← pow_mul]
      _ ≤ L ^ 40 := pow_le_pow_left₀ (by positivity) hlog₀ _
  have hraw := norm_mangoldtSum_primeArcCenter_sub_le_of_primitive N q a hq ha hB
    (fun d hd hd₀ χ hχ => hprim N hNN₀ d hd₀ ((Nat.cast_le.mpr hd).trans hqL) χ hχ)
  have herr : B ≤ (2 * C * (4 : ℝ) ^ 240) * X / H ^ 240 := by
    calc
      _ ≤ C * (2 * X) / L ^ 240 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNX hC) (by positivity)
      _ ≤ C * (2 * X) / (H / 4) ^ 240 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlog₀ _)
      _ = _ := by rw [div_pow]; field_simp
  have hmain : (q : ℝ) * B ≤ X / (2 * H ^ 180) := by
    calc
      _ ≤ H ^ 20 * ((2 * C * (4 : ℝ) ^ 240) * X / H ^ 240) :=
        mul_le_mul hqH herr hB (by positivity)
      _ ≤ _ := by
        refine (le_div_iff₀ (by positivity : 0 < 2 * H ^ 180)).2 ?_
        have hc : 4 * C * (4 : ℝ) ^ 240 ≤ H ^ 40 := hcoef.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show 1 ≤ 40 by decide))
        calc
          _ = (4 * C * (4 : ℝ) ^ 240) * X / H ^ 40 := by field_simp; ring
          _ ≤ H ^ 40 * X / H ^ 40 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc hX.le) (by positivity)
          _ = _ := by field_simp
  have hbad : noncoprimeMangoldtPrefix N q ≤ 8 * H ^ 22 := by
    have hq' : (q : ℝ) + 1 ≤ 2 * H ^ 20 := by
      have ht : 1 ≤ H ^ 20 := one_le_pow₀ hH₁
      linarith only [hqH, ht]
    refine (noncoprimeMangoldtPrefix_le N q hN hq).trans ?_
    calc
      _ ≤ (2 * H ^ 20) * (2 * H) * (2 * H) :=
        mul_le_mul (mul_le_mul hq' hcount (by positivity) (by positivity)) hlog₁ hLp.le (by positivity)
      _ = _ := by ring
  have hnonunit : (q : ℝ) * noncoprimeMangoldtPrefix N q ≤ X / (2 * H ^ 180) := by
    calc
      _ ≤ H ^ 20 * (8 * H ^ 22) := mul_le_mul hqH hbad (noncoprimeMangoldtPrefix_nonneg _ _) (by positivity)
      _ ≤ _ := by
        refine (le_div_iff₀ (by positivity : 0 < 2 * H ^ 180)).2 ?_
        convert hpolynomial using 1 <;> first | rfl | ring
  refine hraw.trans ?_
  rw [mul_add]
  exact (add_le_add hmain hnonunit).trans_eq (by field_simp; ring)

theorem rational_prefix_small_at_scale {N q a : ℕ} {H Z : ℝ}
    (hH : 1 ≤ H) (hZ : 0 ≤ Z) (hq : 0 < q) (hNZ : (N : ℝ) ≤ Z)
    (hlogN : Real.log (N : ℝ) ≤ 2 * H) (hsmall : 3 * H ^ 181 ≤ Z) :
    ‖mangoldtSum N (primeArcCenter ⟨q, a⟩) - (primeArcWeight q : ℂ) * (N : ℂ)‖ ≤ Z ^ 2 / H ^ 180 := by
  have hlog₀ : 0 ≤ Real.log (N : ℝ) := by
    by_cases hn : N = 0
    · simp [hn]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  calc
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := norm_mangoldtSum_sub_mean_trivial N q hq _
    _ ≤ Z * (3 * H) := mul_le_mul hNZ (by linarith only [hH, hlogN])
      (by linarith only [hlog₀]) hZ
    _ ≤ _ := by
      refine (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hH) _)).2 ?_
      calc
        _ = 3 * H ^ 181 * Z := by ring
        _ ≤ Z * Z := mul_le_mul_of_nonneg_right hsmall hZ
        _ = _ := by ring

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Analytic and scale bounds at one power-of-four scale. -/
structure ScaleArcEstimates (k : ℕ) (D : ℝ) where
  cutoff : ℕ
  dirichletLimit : ℕ
  radius : ℝ
  prefixError : ℝ
  cutoff_ge_two : 2 ≤ cutoff
  cutoff_large : ((k : ℝ) + 2) ^ 2 ≤ √(cutoff : ℝ)
  limit_pos : 0 < dirichletLimit
  radius_pos : 0 < radius
  prefixError_nonneg : 0 ≤ prefixError
  radius_le : 2 * radius * (cutoff : ℝ) ^ 2 < 1
  radius_ge : 1 / ((dirichletLimit : ℝ) + 1) ≤ radius
  prefix_bound : ∀ i ∈ primeArcIndices cutoff, ∀ n ≤ 2 * 4 ^ (k + 1),
    ‖mangoldtSum n (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (n : ℂ)‖ ≤ prefixError
  major_error :
    let X := (4 : ℝ) ^ (k + 1)
    let L := (4 : ℝ) ^ k
    let ε := prefixError * (1 + 2 * Real.pi * radius * (2 * X))
    (cutoff : ℝ) ^ 2 * (ε * (2 * X + L + ε) * (2 * radius)) +
      (cutoff : ℝ) * (1 / (2 * radius)) ≤ L / 4
  minor_bound : ∀ (α : ℝ) (a : ℚ), cutoff < a.den → a.den ≤ dirichletLimit →
    |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 →
    ‖mangoldtSum (2 * 4 ^ (k + 1)) (α : Torus)‖ ≤ D * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 3

/-- Establishing the arc estimates at all sufficiently large scales proves the venue statement. -/
theorem solution_of_scaleArcEstimates {D : ℝ} (hD : 0 ≤ D) (K : ℕ)
    (hscale : ∀ k, K ≤ k → Nonempty (ScaleArcEstimates k D)) :
    type_of% @OMA.S_oeis_a284049.main := by
  apply solution_of_weighted_prime_difference
  refine weightedPrimeDifferenceEstimate_of_arcs (c := 1 / 16) (C := 8 * (8 : ℝ) ^ 64)
    (by norm_num) (by positivity) hD K ?_
  intro k hk
  obtain ⟨B⟩ := hscale k hk
  let X : ℕ := 4 ^ (k + 1)
  let L : ℕ := 4 ^ k
  let H : ℝ := (k : ℝ) + 2
  have hXL : X = 4 * L := by dsimp [X, L]; rw [pow_succ, mul_comm]
  have hTL : L + X ≤ 2 * X := by omega
  have hxcast : (X : ℝ) = (4 : ℝ) ^ (k + 1) := by norm_cast
  have hlcast : (L : ℝ) = (4 : ℝ) ^ k := by norm_cast
  refine ⟨primeMajorArcs B.cutoff B.radius, measurableSet_primeMajorArcs _ _, ?_⟩
  have herror : let ε := B.prefixError * (1 + 2 * Real.pi * B.radius * ((2 * X : ℕ) : ℝ))
      (B.cutoff : ℝ) ^ 2 * (ε * (((2 * X : ℕ) : ℝ) + (L : ℝ) + ε) * (2 * B.radius)) +
        (B.cutoff : ℝ) * (1 / (2 * B.radius)) ≤ (L : ℝ) / 4 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, hxcast, hlcast]
    exact B.major_error
  obtain ⟨E, hE, hmajor⟩ := exists_primeMajorArc_lower_of_prefix X B.cutoff B.cutoff_ge_two
    B.radius_pos B.prefixError_nonneg hTL B.radius_le B.prefix_bound herror
  refine ⟨E, ?_, ?_, ?_⟩
  · have hH : 0 < H := by dsimp [H]; positivity
    have hw : quadraticWeight (k + 1) = (X : ℝ) / H ^ 2 := by
      simp [quadraticWeight, hxcast, H, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [hw]
    calc
      _ ≤ 8 * (8 : ℝ) ^ 64 * (X : ℝ) / √(B.cutoff : ℝ) := hE
      _ ≤ 8 * (8 : ℝ) ^ 64 * (X : ℝ) / H ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) B.cutoff_large
      _ = _ := by ring
  · intro d hd hdx hde hdn
    have he : (2 : ℝ) * (1 / 16) * (4 : ℝ) ^ (k + 1) = (L : ℝ) / 2 := by
      rw [← hxcast, hXL]
      push_cast
      ring
    rw [he]
    exact hmajor d hd hdx (Nat.dvd_of_mod_eq_zero hde) hdn
  · intro t ht
    obtain ⟨α, rfl⟩ : ∃ α : ℝ, (α : Torus) = t := Quotient.exists_rep t
    obtain ⟨a, haQ, haN, hdist⟩ := exists_primeMinorArc_approximation B.limit_pos B.radius_ge ht
    exact B.minor_bound α a haQ haN hdist

end C1.A284049

end

section

namespace C1.A284049

/-- The fixed powers used for the arc width and the prefix error meet the model error budget. -/
theorem major_model_budget {H X : ℝ} (hH : 2 ≤ H) (hX : 0 < X) :
    let δ := H ^ 60 / X
    let ε := (X / H ^ 180) * (1 + 2 * Real.pi * δ * (2 * X))
    (H ^ 20) ^ 2 * (ε * (2 * X + X / 4 + ε) * (2 * δ)) +
      H ^ 20 * (1 / (2 * δ)) ≤ X / 16 := by
  let δ := H ^ 60 / X
  let ε := (X / H ^ 180) * (1 + 2 * Real.pi * δ * (2 * X))
  change (H ^ 20) ^ 2 * (ε * (2 * X + X / 4 + ε) * (2 * δ)) +
      H ^ 20 * (1 / (2 * δ)) ≤ X / 16
  have hH₀ : 0 < H := by linarith only [hH]
  have hH₁ : 1 ≤ H := by linarith only [hH]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hπ := Real.pi_lt_four.le
  have he : ε ≤ 17 * X / H ^ 120 := by
    have hfactor : 1 + 2 * Real.pi * δ * (2 * X) ≤ 17 * H ^ 60 := by
      have heq : 1 + 2 * Real.pi * δ * (2 * X) = 1 + 4 * Real.pi * H ^ 60 := by
        dsimp [δ]
        field_simp
        ring
      rw [heq]
      have h₆₀ : 1 ≤ H ^ 60 := one_le_pow₀ hH₁
      have hp := mul_le_mul_of_nonneg_right hπ (show 0 ≤ H ^ 60 by positivity)
      linarith only [h₆₀, hp]
    calc
      _ ≤ (X / H ^ 180) * (17 * H ^ 60) := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by field_simp
  have hHpow (n : ℕ) : (2 : ℝ) ^ n ≤ H ^ n := pow_le_pow_left₀ (by norm_num) hH n
  have hεX : ε ≤ X := by
    refine he.trans ((div_le_iff₀ (pow_pos hH₀ _)).2 ?_)
    have hpow : 17 ≤ H ^ 120 := (show (17 : ℝ) ≤ 2 ^ 120 by norm_num).trans (hHpow 120)
    have hm := mul_le_mul_of_nonneg_left hpow hX.le
    linarith only [hm]
  have hmain : (H ^ 20) ^ 2 * (ε * (2 * X + X / 4 + ε) * (2 * δ)) ≤ X / 32 := by
    have hX' : 2 * X + X / 4 + ε ≤ 4 * X := by linarith only [hεX, hX]
    have hprod : ε * (2 * X + X / 4 + ε) ≤ (17 * X / H ^ 120) * (4 * X) := by
      exact mul_le_mul he hX' (by positivity) (by positivity)
    calc
      _ ≤ (H ^ 20) ^ 2 * ((17 * X / H ^ 120) * (4 * X) * (2 * δ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (by positivity)) (by positivity)
      _ = 136 * X / H ^ 20 := by dsimp [δ]; field_simp; ring
      _ ≤ _ := by
        refine (div_le_iff₀ (pow_pos hH₀ _)).2 ?_
        have hpow : (4352 : ℝ) ≤ H ^ 20 := (by norm_num : (4352 : ℝ) ≤ 2 ^ 20).trans (hHpow 20)
        have hm := mul_le_mul_of_nonneg_left hpow hX.le
        nlinarith only [hm]
  have htail : H ^ 20 * (1 / (2 * δ)) ≤ X / 32 := by
    calc
      _ = X / (2 * H ^ 40) := by dsimp [δ]; field_simp
      _ ≤ _ := by
        refine (div_le_iff₀ (by positivity : 0 < 2 * H ^ 40)).2 ?_
        have hpow : (16 : ℝ) ≤ H ^ 40 := (by norm_num : (16 : ℝ) ≤ 2 ^ 40).trans (hHpow 40)
        have hm := mul_le_mul_of_nonneg_left hpow hX.le
        nlinarith only [hm]
  exact (add_le_add hmain htail).trans_eq (by ring)

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def hyperbolaLinearAt (T : ℕ) (R : Finset ℕ) (b : ℕ → ℂ)
    (t : Torus) (m : ℕ) : ℂ :=
  ∑ n ∈ R, if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0

noncomputable def hyperbolaKernel (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) : ℂ :=
  ∑ m ∈ S with m * n ≤ T ∧ m * r ≤ T,
    fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t

private theorem norm_sum_weighted_sq_le {ι : Type*} (S : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖b i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa using h)

private theorem sum_hyperbolaNormSq_eq (T : ℕ) (S R : Finset ℕ) (b : ℕ → ℂ) (t : Torus) :
    (↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ R, ∑ r ∈ R, b n * conj (b r) * hyperbolaKernel T S t n r := by
  classical
  let c (m n : ℕ) : ℂ := if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0
  have hLin (m : ℕ) : hyperbolaLinearAt T R b t m = ∑ n ∈ R, c m n := rfl
  calc
    _ = ∑ m ∈ S, ∑ n ∈ R, ∑ r ∈ R, c m n * conj (c m r) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hLin, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ n ∈ R, ∑ r ∈ R, ∑ m ∈ S, c m n * conj (c m r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      rw [hyperbolaKernel, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hn : m * n ≤ T <;> by_cases hr : m * r ≤ T
      · simp only [c, hn, hr, and_self, if_true, map_mul]
        have hf : fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t) =
            fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t := by
          rw [← fourier_neg, ← fourier_add]
          apply congrArg (fun z : ℤ => fourier z t)
          ring
        calc
          _ = b n * conj (b r) *
              (fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t)) := by ring
          _ = _ := by rw [hf]
      · simp [c, hn, hr]
      · simp [c, hn, hr]
      · simp [c, hn, hr]

/-- Cauchy–Schwarz reduces a weighted Type II sum to its geometric kernels. -/
theorem norm_hyperbolaBilinear_sq_le (T : ℕ) (S R : Finset ℕ) (a b : ℕ → ℂ)
    (t : Torus) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B) :
    ‖∑ m ∈ S, a m * hyperbolaLinearAt T R b t m‖ ^ 2 ≤
      (S.card : ℝ) * (B ^ 2 * ∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T S t n r‖) := by
  refine (norm_sum_weighted_sq_le S ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnonneg : (0 : ℝ) ≤ ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ‖(↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ)‖ =
      ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [← he, sum_hyperbolaNormSq_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb r hr) (norm_nonneg _) hB) (norm_nonneg _)

private theorem norm_Ioc_fourier_eq (L U : ℕ) (t : Torus) :
    ‖∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t‖ = ‖unweightedSum (U - L) t‖ := by
  have hindex :
      (∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t) =
        ∑ j ∈ Finset.Icc 1 ((U - L : ℕ) : ℤ), fourier ((L : ℤ) + j) t := by
    refine Finset.sum_bij (fun m _ => (m : ℤ) - (L : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmL, hmU⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m _ n _ h
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      refine ⟨((L : ℤ) + j).toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _
      apply congrArg (fun z : ℤ => fourier z t)
      omega
  rw [hindex, norm_shiftedUnweightedSum_eq]

theorem norm_hyperbolaKernel_swap (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) :
    ‖hyperbolaKernel T S t n r‖ = ‖hyperbolaKernel T S t r n‖ := by
  have h : hyperbolaKernel T S t n r = conj (hyperbolaKernel T S t r n) := by
    unfold hyperbolaKernel
    have hfilter : S.filter (fun m => m * r ≤ T ∧ m * n ≤ T) =
        S.filter (fun m => m * n ≤ T ∧ m * r ≤ T) :=
      Finset.filter_congr fun _ _ => and_comm
    rw [hfilter, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← fourier_neg]
    apply congrArg (fun z : ℤ => fourier z t)
    ring
  rw [h, Complex.norm_conj]

/-- The product constraints cut out an interval, whose Fourier sum depends on the index gap. -/
theorem norm_hyperbolaKernel_Ioc_eq (T L U n r : ℕ) (hn : 0 < n)
    (hrn : r ≤ n) (α : ℝ) :
    ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖ =
      ‖unweightedSum (min U (T / n) - L) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus)‖ := by
  let V := min U (T / n)
  have hindex : (Finset.Ioc L U).filter (fun m => m * n ≤ T ∧ m * r ≤ T) =
      Finset.Ioc L V := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, V, le_min_iff, Nat.le_div_iff_mul_le hn]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, (Nat.mul_le_mul_left m hrn).trans h.2.2⟩⟩
  dsimp only [hyperbolaKernel]
  rw [hindex]
  have hphase (m : ℕ) : fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) (α : Torus) =
      fourier (m : ℤ) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus) := by
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast [Nat.cast_sub hrn]
    apply congrArg Complex.exp
    ring
  simp_rw [hphase]
  exact norm_Ioc_fourier_eq L V _

/-- Summing the kernels with one fixed index reduces to two sums of geometric progressions. -/
theorem sum_norm_hyperbolaKernel_left_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T L U M n : ℕ) (R : Finset ℕ) (hn : 0 < n) (hnM : n ≤ M)
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ M) :
    (∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      2 * (((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))) := by
  let P := R.filter (fun r => r ≤ n)
  let Q := R.filter (fun r => ¬ r ≤ n)
  let gap₁ (r : ℕ) := n - r
  let gap₂ (r : ℕ) := r - n
  let len (r : ℕ) := min U (T / r) - L
  let value (r d : ℕ) := ‖unweightedSum (len r) ((((d : ℝ) * α : ℝ) : Torus))‖
  let K := ((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))
  have hlen (r : ℕ) : len r ≤ U - L := Nat.sub_le_sub_right (min_le_left _ _) _
  have hinj₁ : Set.InjOn gap₁ ↑P := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change n - x = n - y at he
    omega
  have hinj₂ : Set.InjOn gap₂ ↑Q := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change x - n = y - n at he
    omega
  have hcap₁ (d : ℕ) (hd : d ∈ P.image gap₁) : d ≤ M := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans hnM
  have hcap₂ (d : ℕ) (hd : d ∈ Q.image gap₂) : d ≤ M := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans (hR r (Finset.mem_filter.mp hr).1).2
  have hP : (∑ r ∈ P, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ P, value n (gap₁ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        exact norm_hyperbolaKernel_Ioc_eq T L U n r hn (Finset.mem_filter.mp hr).2 α
      _ = ∑ d ∈ P.image gap₁, value n d := (Finset.sum_image hinj₁).symm
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (P.image gap₁) M (U - L)
        (fun _ => len n) hcap₁ (fun _ _ => hlen n)
  have hQ : (∑ r ∈ Q, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ Q, value (n + gap₂ r) (gap₂ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        obtain ⟨hrR, hrn⟩ := Finset.mem_filter.mp hr
        have he : n + gap₂ r = r := by dsimp [gap₂]; omega
        rw [he, norm_hyperbolaKernel_swap]
        exact norm_hyperbolaKernel_Ioc_eq T L U r n (hR r hrR).1 (by omega) α
      _ = ∑ d ∈ Q.image gap₂, value (n + d) d := by rw [Finset.sum_image hinj₂]
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (Q.image gap₂) M (U - L)
        (fun d => len (n + d)) hcap₂ (fun d _ => hlen (n + d))
  have h := add_le_add hP hQ
  dsimp only [P, Q] at h
  rw [Finset.sum_filter_add_sum_filter_not] at h
  exact h.trans_eq (by change K + K = 2 * K; ring)

/-- A quantitative Type II estimate for a block of the first variable. -/
theorem norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T L U M : ℕ) (R : Finset ℕ) (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L U, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B)
    (hR : ∀ n ∈ R, 0 < n ∧ n ≤ M) :
    ‖∑ m ∈ Finset.Ioc L U, a m * hyperbolaLinearAt T R b (α : Torus) m‖ ^ 2 ≤
      ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) *
        (2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
          (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))) := by
  let H := 2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))
  have hsum : (∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      (R.card : ℝ) * H := by
    calc
      _ ≤ ∑ _n ∈ R, H := Finset.sum_le_sum fun n hn =>
        sum_norm_hyperbolaKernel_left_le a₀ happrox T L U M n R (hR n hn).1 (hR n hn).2 hR
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  refine (norm_hyperbolaBilinear_sq_le T (Finset.Ioc L U) R a b (α : Torus) hB ha hb).trans ?_
  rw [Nat.card_Ioc]
  calc
    _ ≤ ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) := by gcongr
    _ = _ := by
      change ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) =
        ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) * H
      ring

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIIBlockBound (T U V q : ℕ) (B : ℝ) : ℝ :=
  8 * (T : ℝ) * B ^ 2 *
    (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem cast_nat_div_le (T n : ℕ) (hn : 0 < n) :
    ((T / n : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn)).2 (by exact_mod_cast Nat.div_mul_le_self T n)

/-- Type II on a short interval, with the bounds imposed by the two Vaughan cutoffs. -/
theorem norm_typeII_block_sq_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V L P : ℕ) (hU : 0 < U) (hV : 0 < V) (hUL : U ≤ L)
    (hP : P ≤ T / (V + 1)) (hspan : P - L ≤ 2 * L)
    (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L P, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Ioc V (T / L), ‖b n‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc L P, a m * hyperbolaLinearAt T (Finset.Ioc V (T / L)) b (α : Torus) m‖ ^ 2 ≤
      typeIIBlockBound T U V a₀.den B := by
  let q := a₀.den
  let w := q / 2 + 1
  let M := T / L
  let S := P - L
  let H := 1 + Real.log (q : ℝ)
  let R := Finset.Ioc V M
  have hL : 0 < L := hU.trans_le hUL
  have hq : 0 < (q : ℝ) := by exact_mod_cast a₀.den_pos
  have hH : 0 ≤ H := by
    dsimp [H]
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast a₀.den_pos)
    linarith
  have hR (n : ℕ) (hn : n ∈ R) : 0 < n ∧ n ≤ M := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    exact ⟨hV.trans hl, hu⟩
  have hraw := norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet a₀ happrox T L P M R a b hB ha hb hR
  have hRC : (R.card : ℝ) ≤ M := by
    rw [show R.card = M - V by exact Nat.card_Ioc V M]
    exact_mod_cast Nat.sub_le M V
  have hSM : (S : ℝ) * (M : ℝ) ≤ 2 * (T : ℝ) := by
    have hNat : S * M ≤ 2 * T := by
      calc
        _ ≤ (2 * L) * M := Nat.mul_le_mul_right _ hspan
        _ = 2 * (M * L) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T L)
    exact_mod_cast hNat
  have hS : (S : ℝ) ≤ (T : ℝ) / (V : ℝ) := by
    have hNat : S ≤ T / V :=
      ((Nat.sub_le P L).trans hP).trans (Nat.div_le_div_left (Nat.le_succ V) hV)
    exact (show (S : ℝ) ≤ ((T / V : ℕ) : ℝ) by exact_mod_cast hNat).trans (cast_nat_div_le T V hV)
  have hM : (M : ℝ) ≤ (T : ℝ) / (U : ℝ) :=
    (show (M : ℝ) ≤ ((T / U : ℕ) : ℝ) by exact_mod_cast Nat.div_le_div_left hUL hU).trans
      (cast_nat_div_le T U hU)
  have hcount : (((M / w + 1 : ℕ) : ℝ)) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    refine (le_div_iff₀ hq).2 ?_
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hn : (M / w) * q ≤ 2 * M := by
      calc
        _ ≤ (M / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * ((M / w) * w) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self M w)
    exact_mod_cast hn
  have hfactor : 2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) ≤
      4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
        (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H) := by
    calc
      _ ≤ 2 * ((2 * (M : ℝ) / (q : ℝ) + 1) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) := by gcongr
      _ = 4 * (2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) + (S : ℝ) + (2 * (M : ℝ) + (q : ℝ)) * H) := by
        field_simp
        ring
      _ ≤ _ := by
        have ht : 2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) ≤ 4 * ((T : ℝ) / (q : ℝ)) := by
          calc
            _ ≤ 2 * (2 * (T : ℝ)) / (q : ℝ) := by gcongr
            _ = _ := by ring
        gcongr
  have houter : (S : ℝ) * B ^ 2 * (R.card : ℝ) ≤ 2 * (T : ℝ) * B ^ 2 := by
    calc
      _ ≤ (S : ℝ) * B ^ 2 * (M : ℝ) := by gcongr
      _ = ((S : ℝ) * (M : ℝ)) * B ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine hraw.trans ?_
  change (S : ℝ) * B ^ 2 * (R.card : ℝ) *
      (2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H))) ≤ _
  calc
    _ ≤ (2 * (T : ℝ) * B ^ 2) * (4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H)) := by gcongr
    _ = _ := by dsimp [typeIIBlockBound, H, q]; ring

end C1.A284049

end

section

namespace C1.A284049

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    vaughanCutoff U f n = if n ≤ U then f n else 0 := rfl

theorem sub_vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f - vaughanCutoff U f) n = if n ≤ U then 0 else f n := by
  change f n - (if n ≤ U then f n else 0) = _
  split <;> simp

private theorem abs_real_moebius_le_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem abs_cutoff_moebius_le_one (U n : ℕ) :
    |vaughanCutoff U (μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [vaughanCutoff_apply]
  split
  · exact abs_real_moebius_le_one n
  · simp

theorem abs_sub_cutoff_moebius_le_one (U n : ℕ) :
    |((μ : ArithmeticFunction ℝ) - vaughanCutoff U μ) n| ≤ 1 := by
  rw [sub_vaughanCutoff_apply]
  split
  · simp
  · exact abs_real_moebius_le_one n

theorem cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ vaughanCutoff V Λ n ∧ vaughanCutoff V Λ n ≤ Λ n := by
  rw [vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem sub_cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ (Λ - vaughanCutoff V Λ) n ∧ (Λ - vaughanCutoff V Λ) n ≤ Λ n := by
  rw [sub_vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem cutoff_moebius_mul_vonMangoldt_support (U V n : ℕ) (hn : U * V < n) :
    (vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hu : p.1 ≤ U
  · have hv : ¬p.2 ≤ V := by
      intro hv
      have h := Nat.mul_le_mul hu hv
      omega
    simp only [vaughanCutoff_apply V, if_neg hv, mul_zero]
  · simp only [vaughanCutoff_apply U, if_neg hu, zero_mul]

theorem abs_cutoff_moebius_mul_vonMangoldt_le (U V n : ℕ) :
    |(vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n| ≤
      Real.log (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖vaughanCutoff U (μ : ArithmeticFunction ℝ) p.1 *
        vaughanCutoff V Λ p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, Λ p.2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hv := cutoff_vonMangoldt_bounds V p.2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv.1]
      simpa only [one_mul] using
        (mul_le_mul (abs_cutoff_moebius_le_one U p.1) hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 1))
    _ = Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d => Λ d), ArithmeticFunction.vonMangoldt_sum]

theorem sub_cutoff_vonMangoldt_mul_zeta_bounds (V n : ℕ) :
    0 ≤ ((Λ - vaughanCutoff V Λ) * ζ) n ∧
      ((Λ - vaughanCutoff V Λ) * ζ) n ≤ Real.log (n : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, ← ArithmeticFunction.vonMangoldt_sum]
  exact ⟨Finset.sum_nonneg fun d _ => (sub_cutoff_vonMangoldt_bounds V d).1,
    Finset.sum_le_sum fun d _ => (sub_cutoff_vonMangoldt_bounds V d).2⟩

theorem sub_cutoff_vonMangoldt_mul_zeta_support (V n : ℕ) (hn : n ≤ V) :
    ((Λ - vaughanCutoff V Λ) * ζ) n = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨hdiv, hn₀⟩ := Nat.mem_divisors.mp hd
  have hdV := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hdiv).trans hn
  rw [sub_vaughanCutoff_apply, if_pos hdV]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem inner_eq_hyperbola (T V L m : ℕ) (hL : 0 < L) (hm : L < m)
    (g : ArithmeticFunction ℝ) (hg : ∀ n ≤ V, g n = 0) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t) =
      hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) t m := by
  let S := Finset.Ioc V (T / m)
  let R := Finset.Ioc V (T / L)
  let a (n : ℕ) := (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t
  have h₁ : (∑ n ∈ S, a n) = ∑ n ∈ Finset.Icc 1 (T / m), a n := by
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt hl, hu⟩
    · have hnV : n ≤ V := by
        have hu := (Finset.mem_Icc.mp hn).2
        by_contra! hl
        exact hmiss (Finset.mem_Ioc.mpr ⟨hl, hu⟩)
      simp [a, hg n hnV]
  have h₂ : R.filter (fun n => m * n ≤ T) = S := by
    have hm₀ := hL.trans hm
    have hq := Nat.div_le_div_left hm.le hL (a := T)
    ext n
    simp only [S, R, Finset.mem_filter, Finset.mem_Ioc]
    rw [mul_comm m n, ← Nat.le_div_iff_mul_le hm₀]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hq⟩, h.2⟩⟩
  change (∑ n ∈ Finset.Icc 1 (T / m), a n) = ∑ n ∈ R, if m * n ≤ T then a n else 0
  rw [← Finset.sum_filter, h₂, h₁]

/-- Finite Type II estimate summed over dyadic intervals of the outside variable. -/
theorem norm_arithmeticExpSum_mul_typeII_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V : ℕ) (hU : 0 < U) (hV : 0 < V) (f g : ArithmeticFunction ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n ≤ T, |g n| ≤ B)
    (hfs : ∀ n ≤ U, f n = 0) (hgs : ∀ n ≤ V, g n = 0) :
    ‖arithmeticExpSum T (f * g) (α : Torus)‖ ≤
      ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
        Real.sqrt (typeIIBlockBound T U V a₀.den B) := by
  let E := T / (V + 1)
  let S := Finset.Ioc U E
  let D := Finset.range (Nat.log 2 E + 1)
  let F (m : ℕ) := (f m : ℂ) * ∑ n ∈ Finset.Icc 1 (T / m),
    (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) (α : Torus)
  have hfull : arithmeticExpSum T (f * g) (α : Torus) = ∑ m ∈ Finset.Icc 1 T, F m :=
    arithmeticExpSum_mul T f g _
  have hcut : (∑ m ∈ S, F m) = ∑ m ∈ Finset.Icc 1 T, F m := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨hU.trans hl, hu.trans (Nat.div_le_self _ _)⟩
    · by_cases hmu : m ≤ U
      · simp [F, hfs m hmu]
      · have hmE : E < m := by
          by_contra! hmE
          exact hmiss (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hmu, hmE⟩)
        have hm₀ := (Finset.mem_Icc.mp hm).1
        have hmul : T < m * (V + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos V)).mp hmE
        have hdiv : T / m < V + 1 :=
          (Nat.div_lt_iff_lt_mul hm₀).mpr (by simpa only [mul_comm] using hmul)
        have hzero : (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) *
            fourier ((m : ℤ) * (n : ℤ)) (α : Torus)) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn' : n ≤ V := (Finset.mem_Icc.mp hn).2.trans (Nat.le_of_lt_succ hdiv)
          simp [hgs n hn']
        simp only [F, hzero, mul_zero]
  rw [hfull, ← hcut]
  have hmaps (m : ℕ) (hm : m ∈ S) : Nat.log 2 m ∈ D :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ioc.mp hm).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  let C := Real.sqrt (typeIIBlockBound T U V a₀.den B)
  calc
    _ ≤ ∑ _k ∈ D, C := by
      refine Finset.sum_le_sum fun k _ => ?_
      let L := max U (2 ^ k - 1)
      let P := min E (2 ^ (k + 1) - 1)
      have hUL : U ≤ L := le_max_left _ _
      have hL := hU.trans_le hUL
      have hP : P ≤ E := min_le_left _ _
      have hspan : P - L ≤ 2 * L := by
        have hPow : 0 < 2 ^ k := by positivity
        have h₂ : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        have hPl : P ≤ 2 ^ (k + 1) - 1 := min_le_right _ _
        have hLl : 2 ^ k - 1 ≤ L := le_max_right _ _
        omega
      have hblock : S.filter (fun m => Nat.log 2 m = k) = Finset.Ioc L P := by
        ext m
        simp only [S, Finset.mem_filter, Finset.mem_Ioc, L, P, max_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨hmU, hmE⟩, hlog⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have h := (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mp hlog
          have hpow : 0 < 2 ^ k := by positivity
          omega
        · rintro ⟨⟨hmU, hmlo⟩, hmE, hmhi⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have hpow : 0 < 2 ^ (k + 1) := by positivity
          exact ⟨⟨hmU, hmE⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mpr ⟨by omega, by omega⟩⟩
      rw [hblock]
      have heq : (∑ m ∈ Finset.Ioc L P, F m) = ∑ m ∈ Finset.Ioc L P,
          (f m : ℂ) * hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) (α : Torus) m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [F, inner_eq_hyperbola T V L m hL (Finset.mem_Ioc.mp hm).1 g hgs]
      rw [heq]
      refine le_trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm) (Real.sqrt_le_sqrt ?_)
      refine norm_typeII_block_sq_le a₀ happrox T U V L P hU hV hUL hP hspan
        (fun m => (f m : ℂ)) (fun n => (g n : ℂ)) hB ?_ ?_
      · intro m _
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hf m
      · intro n hn
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          hg n ((Finset.mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, D, Finset.card_range, E, C]

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_Icc_one_eq_range {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (i + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn m hm he
    have hl := (Finset.mem_Icc.mp hn).1
    have hl' := (Finset.mem_Icc.mp hm).1
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]

noncomputable def logExpSum (N : ℕ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * fourier (n : ℤ) t

private theorem log_increment_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, (Real.log (((i + 1 + 1 : ℕ) : ℝ)) -
      Real.log (((i + 1 : ℕ) : ℝ)))) = Real.log (((N + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change Real.log (((N + 1 : ℕ) : ℝ)) +
      (Real.log (((N + 1 + 1 : ℕ) : ℝ)) - Real.log (((N + 1 : ℕ) : ℝ))) =
        Real.log (((N + 1 + 1 : ℕ) : ℝ))
    ring

/-- Monotone logarithmic weights cost at most twice the logarithm times the largest prefix. -/
theorem norm_logExpSum_le_of_prefix (N : ℕ) (t : Torus) {W : ℝ}
    (hprefix : ∀ n ≤ N, ‖unweightedSum n t‖ ≤ W) :
    ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * W := by
  by_cases hN : N = 0
  · subst N
    simp [logExpSum]
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  let f (i : ℕ) : ℂ := (Real.log (((i + 1 : ℕ) : ℝ)) : ℂ)
  let g (i : ℕ) : ℂ := fourier ((i + 1 : ℕ) : ℤ) t
  let F (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, g i
  let a (i : ℕ) : ℝ := Real.log (((i + 1 + 1 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))
  have hF (n : ℕ) : F n = unweightedSum n t := by
    rw [unweightedSum_eq_natSum, sum_Icc_one_eq_range]
  have hLast : ‖f (N - 1)‖ = Real.log (N : ℝ) := by
    simp only [f, Nat.sub_add_cancel hpos, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
  have hinc (i : ℕ) : ‖f (i + 1) - f i‖ = a i := by
    dsimp only [f, a]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (i + 1))
  have habel : logExpSum N t = f (N - 1) * F N -
      ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1) := by
    rw [logExpSum, sum_Icc_one_eq_range]
    simpa only [f, g, F, smul_eq_mul] using Finset.sum_range_by_parts f g N
  rw [habel]
  calc
    _ ≤ ‖f (N - 1) * F N‖ +
          ‖∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1)‖ := norm_sub_le _ _
    _ ≤ Real.log (N : ℝ) * W + ∑ i ∈ Finset.range (N - 1), a i * W := by
      apply add_le_add
      · rw [norm_mul, hLast, hF]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (Real.log_nonneg (by exact_mod_cast hpos))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, hF, ← hinc]
        exact mul_le_mul_of_nonneg_left (hprefix _ hi') (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, log_increment_sum, Nat.sub_add_cancel hpos]
      ring

theorem exists_prefix_for_logExpSum (N : ℕ) (t : Torus) :
    ∃ p ≤ N, ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * ‖unweightedSum p t‖ := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc 0 N)
    (fun j => ‖unweightedSum j t‖) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).2, norm_logExpSum_le_of_prefix N t ?_⟩
  exact fun p hp => hmax p (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩)

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIBound (T D q : ℕ) : ℝ :=
  ((Nat.log 2 D + 1 : ℕ) : ℝ) *
    (16 * ((T : ℝ) / (q : ℝ)) +
      (8 * (D : ℝ) + 4 * (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem fourier_mul_frequency (d n : ℕ) (α : ℝ) :
    fourier ((d : ℤ) * (n : ℤ)) (α : Torus) =
      fourier (n : ℤ) (((d : ℝ) * α : ℝ) : Torus) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  push_cast
  apply congrArg Complex.exp
  ring

/-- A Type I estimate when each inner sum is controlled by one unweighted prefix. -/
private theorem norm_sum_le_typeIBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℂ)
    (hS : ∀ d ∈ S, 0 < d ∧ d ≤ D)
    (hF : ∀ d : ℕ, ∃ p ≤ T / d,
      ‖F d‖ ≤ C * ‖unweightedSum p (((d : ℝ) * α : ℝ) : Torus)‖) :
    ‖∑ d ∈ S, F d‖ ≤ C * typeIBound T D a.den := by
  choose P hP hbound using hF
  calc
    _ ≤ ∑ d ∈ S, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S, C * ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      Finset.sum_le_sum fun d _ => hbound d
    _ = C * ∑ d ∈ S, ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_norm_unweightedSum_typeI_le a happrox S T D P hS (fun d _ => hP d)) hC

private theorem sum_Icc_mul_cutoff (T D : ℕ) (f g : ℕ → ℂ)
    (hD : ∀ n, D < n → f n = 0) :
    (∑ d ∈ Finset.Icc 1 (min T D), f d * g d) = ∑ d ∈ Finset.Icc 1 T, f d * g d := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) ?_
  intro d hd hmiss
  simp only [Finset.mem_Icc, le_min_iff, not_and] at hmiss
  obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
  rw [hD d (lt_of_not_ge (hmiss hdlo hdhi)), zero_mul]

/-- The logarithmically weighted Type I term, with arbitrary outer coefficients. -/
theorem norm_arithmeticExpSum_mul_log_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, |f n| ≤ A) (hD : ∀ n, D < n → f n = 0) (hT : 0 < T) :
    ‖arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus)‖ ≤
      (2 * A * Real.log (T : ℝ)) * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let F (d : ℕ) := (f d : ℂ) * logExpSum (T / d) (((d : ℝ) * α : ℝ) : Torus)
  have hfull : arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, F d := by
    rw [arithmeticExpSum_mul]
    simp only [F, logExpSum, ArithmeticFunction.log_apply, fourier_mul_frequency]
  have heq : (∑ d ∈ S, F d) = ∑ d ∈ Finset.Icc 1 T, F d :=
    sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])
  rw [hfull, ← heq]
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  apply norm_sum_le_typeIBound a happrox S T D (by positivity) F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    let t : Torus := (((d : ℝ) * α : ℝ) : Torus)
    obtain ⟨p, hp, hmax⟩ := exists_prefix_for_logExpSum (T / d) t
    refine ⟨p, hp, ?_⟩
    have hlog : Real.log ((T / d : ℕ) : ℝ) ≤ Real.log (T : ℝ) := by
      by_cases hq : T / d = 0
      · simpa [hq] using hlogT
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq)
          (by exact_mod_cast Nat.div_le_self T d)
    change ‖(f d : ℂ) * logExpSum (T / d) t‖ ≤
      2 * A * Real.log (T : ℝ) * ‖unweightedSum p t‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ A * (2 * Real.log ((T / d : ℕ) : ℝ) * ‖unweightedSum p t‖) := by
        gcongr
        exact hf d
      _ ≤ A * (2 * Real.log (T : ℝ) * ‖unweightedSum p t‖) := by gcongr
      _ = _ := by ring

/-- The Type I term with constant inner weights on the positive integers. -/
theorem norm_arithmeticExpSum_mul_zeta_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n ∈ Finset.Icc 1 (min T D), |f n| ≤ A)
    (hD : ∀ n, D < n → f n = 0) :
    ‖arithmeticExpSum T (f * ζ) (α : Torus)‖ ≤ A * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let t (d : ℕ) : Torus := (((d : ℝ) * α : ℝ) : Torus)
  let F (d : ℕ) : ℂ := if d ∈ S then (f d : ℂ) * unweightedSum (T / d) (t d) else 0
  have hfull : arithmeticExpSum T (f * ζ) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) * unweightedSum (T / d) (t d) := by
    rw [arithmeticExpSum_mul]
    refine Finset.sum_congr rfl fun d _ => congrArg ((f d : ℂ) * ·) ?_
    rw [unweightedSum_eq_natSum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn₀]
    simpa only [Nat.cast_one, Complex.ofReal_one, one_mul] using fourier_mul_frequency d n α
  rw [hfull, ← sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])]
  have heq : (∑ d ∈ Finset.Icc 1 (min T D), (f d : ℂ) * unweightedSum (T / d) (t d)) =
      ∑ d ∈ S, F d := Finset.sum_congr rfl fun d hd => (if_pos hd).symm
  rw [heq]
  apply norm_sum_le_typeIBound a happrox S T D hA F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    refine ⟨T / d, le_rfl, ?_⟩
    by_cases hd : d ∈ S
    · dsimp only [F]
      rw [if_pos hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf d hd) (norm_nonneg _)
    · simpa only [F, if_neg hd, norm_zero] using mul_nonneg hA (norm_nonneg (unweightedSum (T / d) (t d)))

end C1.A284049

end

section

namespace C1.A284049

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_mangoldtCutoff_le (T V : ℕ) (hT : 0 < T) (t : Torus) :
    ‖arithmeticExpSum T (vaughanCutoff V Λ) t‖ ≤ (V : ℝ) * Real.log (T : ℝ) := by
  let S := Finset.Icc 1 (min T V)
  let A (n : ℕ) := (vaughanCutoff V Λ n : ℂ) * fourier (n : ℤ) t
  have hs : (∑ n ∈ S, A n) = ∑ n ∈ Finset.Icc 1 T, A n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun n hn hmiss => ?_)
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    have hnV : V < n := by
      by_contra! h
      exact hmiss (Finset.mem_Icc.mpr ⟨hnl, le_min hnu h⟩)
    simp [A, vaughanCutoff_apply, if_neg hnV.not_ge]
  change ‖∑ n ∈ Finset.Icc 1 T, A n‖ ≤ _
  rw [← hs]
  calc
    _ ≤ ∑ n ∈ S, ‖A n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log (T : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
      have hF : ‖fourier (n : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      dsimp only [A]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_vonMangoldt_bounds V n).1]
      exact (cutoff_vonMangoldt_bounds V n).2.trans
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T V))))
    _ = (S.card : ℝ) * Real.log (T : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : S.card ≤ V := by simpa only [S, Nat.card_Icc, Nat.add_sub_cancel] using min_le_right T V
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg (by exact_mod_cast hT))

noncomputable def vaughanMinorArcBound (T U V q : ℕ) : ℝ :=
  (V : ℝ) * Real.log (T : ℝ) +
    (2 * Real.log (T : ℝ)) * typeIBound T U q +
    Real.log (T : ℝ) * typeIBound T (U * V) q +
    ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V q (Real.log (T : ℝ)))

/-- Vaughan's identity and the Type I and II estimates give a finite minor-arc bound. -/
theorem norm_mangoldtSum_le_vaughanMinorArcBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T U V : ℕ) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    ‖mangoldtSum T (α : Torus)‖ ≤ vaughanMinorArcBound T U V a.den := by
  let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
  let v := vaughanCutoff V Λ
  let t : Torus := (α : Torus)
  let L := Real.log (T : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hT)
  let S := arithmeticExpSum T v t
  let I₁ := arithmeticExpSum T (u * ArithmeticFunction.log) t
  let I₂ := arithmeticExpSum T (u * v * ζ) t
  let II := arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t
  have heq : mangoldtSum T t = S + I₁ - I₂ + II := mangoldtSum_vaughan T U V t
  have h₀ : ‖S‖ ≤ (V : ℝ) * L := norm_mangoldtCutoff_le T V hT t
  have h₁ : ‖I₁‖ ≤ (2 * L) * typeIBound T U a.den := by
    simpa only [mul_one] using norm_arithmeticExpSum_mul_log_le a happrox T U u zero_le_one
      (abs_cutoff_moebius_le_one U) (fun n hn => by simp [u, vaughanCutoff_apply, if_neg hn.not_ge]) hT
  have h₂ : ‖I₂‖ ≤ L * typeIBound T (U * V) a.den := by
    refine norm_arithmeticExpSum_mul_zeta_le a happrox T (U * V) (u * v) hL ?_
      (cutoff_moebius_mul_vonMangoldt_support U V)
    intro n hn
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    exact (abs_cutoff_moebius_mul_vonMangoldt_le U V n).trans
      (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T (U * V))))
  have h₃ : ‖II‖ ≤ ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V a.den L) := by
    refine norm_arithmeticExpSum_mul_typeII_le a happrox T U V hU hV (μ - u) ((Λ - v) * ζ) hL
      (abs_sub_cutoff_moebius_le_one U) ?_ ?_ (sub_cutoff_vonMangoldt_mul_zeta_support V)
    · intro n hn
      have h := sub_cutoff_vonMangoldt_mul_zeta_bounds V n
      rw [abs_of_nonneg h.1]
      by_cases hn₀ : n = 0
      · simpa [hn₀] using hL
      · exact h.2.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn₀) (by exact_mod_cast hn))
    · intro n hn
      dsimp only [u]
      rw [sub_vaughanCutoff_apply, if_pos hn]
  calc
    _ = ‖S + I₁ - I₂ + II‖ := congrArg norm heq
    _ ≤ ‖S + I₁ - I₂‖ + ‖II‖ := norm_add_le _ _
    _ ≤ ‖S + I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖S‖ + ‖I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

end C1.A284049

end

section

namespace C1.A284049

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def arcDenominatorCutoff (k : ℕ) : ℕ := (k + 2) ^ 20

private theorem vaughanMinorArcBound_le_of_scales (T Q q : ℕ)
    (X H W : ℝ) (hX : 0 < X) (hH₁ : 1 ≤ H) (hW : 0 < W)
    (hWdef : W = X / H ^ 20) (hTr : (T : ℝ) = 2 * X)
    (hQW : ((Q * Q : ℕ) : ℝ) ≤ W) (hQW₁ : (Q : ℝ) ≤ W) (hqW : (q : ℝ) ≤ W)
    (hdivQ : (T : ℝ) / (Q : ℝ) = 2 * W) (hdivq : (T : ℝ) / (q : ℝ) ≤ 2 * W)
    (hlogq₀ : 0 ≤ Real.log (q : ℝ)) (hlogq : 1 + Real.log (q : ℝ) ≤ 3 * H)
    (hL₀ : 0 ≤ Real.log (T : ℝ)) (hL : Real.log (T : ℝ) ≤ 2 * H)
    (hdyadic : ∀ n : ℕ, n ≤ T → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * H) :
    vaughanMinorArcBound T Q Q q ≤ 900 * X / H ^ 3 := by
  let L := Real.log (T : ℝ)
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hlog₁ : 0 ≤ 1 + Real.log (q : ℝ) := by linarith only [hlogq₀]
  have hWT : W ≤ T := by
    have hW' : W ≤ X := hWdef ▸ div_le_self hX.le (one_le_pow₀ hH₁)
    rw [hTr]
    linarith
  have hI (n : ℕ) (hn : (n : ℝ) ≤ W) : typeIBound T n q ≤ 136 * H ^ 2 * W := by
    have hnT : n ≤ T := Nat.cast_le.mp (hn.trans hWT)
    calc
      _ ≤ (2 * H) * (16 * (2 * W) + (8 * W + 4 * W) * (3 * H)) := by
        dsimp only [typeIBound]
        refine mul_le_mul (hdyadic n hnT) ?_ (by positivity) (by positivity)
        apply add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num))
        refine mul_le_mul ?_ hlogq hlog₁ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hqW (by norm_num))
      _ ≤ _ := by
        have hdiff : 0 ≤ H * W * (H - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hH₁)
        nlinarith only [hdiff]
  have hII : typeIIBlockBound T Q Q q L ≤ 1600 * X * H ^ 3 * W := by
    have hinner : 4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (Q : ℝ) +
        (2 * ((T : ℝ) / (Q : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤ 25 * H * W := by
      rw [hdivQ]
      calc
        _ ≤ 4 * (2 * W) + 2 * W + (2 * (2 * W) + W) * (3 * H) := by
          apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num)) le_rfl)
          exact mul_le_mul (add_le_add le_rfl hqW) hlogq hlog₁ (by positivity)
        _ ≤ _ := by
          have hdiff : 0 ≤ W * (H - 1) := mul_nonneg hW.le (sub_nonneg.mpr hH₁)
          nlinarith only [hdiff]
    calc
      _ ≤ 8 * (2 * X) * (2 * H) ^ 2 * (25 * H * W) := by
        dsimp only [typeIIBlockBound]
        refine mul_le_mul ?_ hinner ?_ ?_
        · rw [hTr]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL 2) (by positivity)
        · positivity
        · positivity
      _ = _ := by ring
  have hdecay (i j : ℕ) (hij : i + j ≤ 20) : H ^ i * W ≤ X / H ^ j := by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      _ = H ^ (i + j) * X / H ^ 20 := by rw [pow_add, hWdef]; ring
      _ ≤ H ^ 20 * X / H ^ 20 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ hij) hX.le) (by positivity)
      _ = _ := by field_simp
  have hroot : Real.sqrt (typeIIBlockBound T Q Q q L) ≤ 40 * X / H ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ 1600 * X * H ^ 3 * W := hII
      _ = 1600 * X * (H ^ 3 * W) := by ring
      _ ≤ 1600 * X * (X / H ^ 8) := mul_le_mul_of_nonneg_left (hdecay 3 8 (by decide)) (by positivity)
      _ = _ := by field_simp; ring
  calc
    _ ≤ W * (2 * H) + (2 * (2 * H)) * (136 * H ^ 2 * W) + (2 * H) * (136 * H ^ 2 * W) +
        (2 * H) * (40 * X / H ^ 4) := by
      dsimp only [vaughanMinorArcBound]
      have hcount := hdyadic (T / (Q + 1)) (Nat.div_le_self _ _)
      have h₁ := hI Q hQW₁
      have h₂ := hI (Q * Q) hQW
      have hInonneg (n : ℕ) : 0 ≤ typeIBound T n q := by
        dsimp only [typeIBound]
        positivity
      apply add_le_add _ (mul_le_mul hcount hroot (Real.sqrt_nonneg _) (by positivity))
      apply add_le_add _ (mul_le_mul hL h₂ (hInonneg _) (by positivity))
      apply add_le_add (mul_le_mul hQW₁ hL hL₀ hW.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) h₁ (hInonneg _) (by positivity)
    _ = 2 * (H ^ 1 * W) + 816 * (H ^ 3 * W) + 80 * (X / H ^ 3) := by field_simp; ring
    _ ≤ _ := by
      have h₁ := hdecay 1 3 (by decide)
      have h₃ := hdecay 3 3 (by decide)
      have hpositive : 0 ≤ X / H ^ 3 := by positivity
      rw [mul_div_assoc (900 : ℝ) X (H ^ 3)]
      calc
        _ ≤ 2 * (X / H ^ 3) + 816 * (X / H ^ 3) + 80 * (X / H ^ 3) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
            (mul_le_mul_of_nonneg_left h₃ (by norm_num))) le_rfl
        _ ≤ _ := by linarith only [hpositive]

theorem minor_arc_bound_at_scale (k : ℕ)
    (hscale : ((k : ℝ) + 2) ^ 60 ≤ (4 : ℝ) ^ (k + 1)) (α : ℝ) (a : ℚ)
    (ha₁ : arcDenominatorCutoff k < a.den)
    (ha₂ : a.den ≤ 4 ^ (k + 1) / arcDenominatorCutoff k)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) :
    ‖mangoldtSum (2 * 4 ^ (k + 1)) (α : Torus)‖ ≤
      900 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 3 := by
  let Xn : ℕ := 4 ^ (k + 1)
  let X := (Xn : ℝ)
  let T := 2 * Xn
  let Q := arcDenominatorCutoff k
  let q := a.den
  let H := (k : ℝ) + 2
  let W := X / H ^ 20
  let L := Real.log (T : ℝ)
  have hX : 0 < X := by dsimp [X, Xn]; positivity
  have hH₁ : 1 ≤ H := by dsimp [H]; linarith [show (0 : ℝ) ≤ k by positivity]
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hW : 0 < W := by dsimp [W]; positivity
  have hQ : 0 < Q := by dsimp [Q, arcDenominatorCutoff]; positivity
  have hQr : (Q : ℝ) = H ^ 20 := by
    simp only [Q, arcDenominatorCutoff, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, H]
  have hTr : (T : ℝ) = 2 * X := by simp only [T, Nat.cast_mul, Nat.cast_ofNat, X]
  have hT : 0 < T := by dsimp [T, Xn]; positivity
  have hscale' : H ^ 60 ≤ X := by simpa only [H, X, Xn, Nat.cast_pow, Nat.cast_ofNat] using hscale
  have hQW : ((Q * Q : ℕ) : ℝ) ≤ W := by
    rw [Nat.cast_mul, hQr]
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      H ^ 20 * H ^ 20 * H ^ 20 = H ^ 60 := by ring
      _ ≤ _ := hscale'
  have hQW₁ : (Q : ℝ) ≤ W := (show (Q : ℝ) ≤ ((Q * Q : ℕ) : ℝ) by
    exact_mod_cast Nat.le_mul_of_pos_right Q hQ).trans hQW
  have hqW : (q : ℝ) ≤ W := by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    rw [← hQr]
    have hm : q * Q ≤ Xn := (Nat.le_div_iff_mul_le hQ).mp ha₂
    have hr : ((q * Q : ℕ) : ℝ) ≤ (Xn : ℝ) := Nat.cast_le.mpr hm
    simpa only [Nat.cast_mul, X] using hr
  have hqT : q ≤ T := ha₂.trans ((Nat.div_le_self _ _).trans (by dsimp [T]; omega))
  have hdivQ : (T : ℝ) / (Q : ℝ) = 2 * W := by rw [hTr, hQr]; dsimp [W]; ring
  have hdivq : (T : ℝ) / (q : ℝ) ≤ 2 * W := by
    rw [← hdivQ]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hQ) (by exact_mod_cast ha₁.le)
  have hTp : T = 2 ^ (2 * (k + 1) + 1) := by
    dsimp [T, Xn]
    rw [pow_add (2 : ℕ) (2 * (k + 1)) 1, pow_mul (2 : ℕ) 2 (k + 1)]
    exact Nat.mul_comm _ _
  have hdyadic (n : ℕ) (hn : n ≤ T) : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * H := by
    have hn' := Nat.log_mono_right (b := 2) hn
    rw [hTp, Nat.log_pow (by decide : 1 < 2)] at hn'
    have hn'' : Nat.log 2 n + 1 ≤ 2 * (k + 2) := by omega
    have hr : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((2 * (k + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hn''
    simpa only [H, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hr
  have hL₀ : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hT)
  have hL : L ≤ 2 * H := by
    have hlog₂ : Real.log 2 ≤ 1 := by
      have he : (2 : ℝ) - 1 = 1 := by norm_num
      rw [← he]
      exact Real.log_le_sub_one_of_pos (by norm_num)
    have hi : 2 * (k + 1) + 1 ≤ 2 * (k + 2) := by omega
    have hir : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤ ((2 * (k + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hi
    have hiH : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤ 2 * H := by
      simpa only [H, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hir
    dsimp only [L]
    rw [hTp, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc
      _ ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using hiH
  have hlogq : 1 + Real.log (q : ℝ) ≤ 3 * H := by
    have hlog := Real.log_le_log (by exact_mod_cast a.den_pos) (by exact_mod_cast hqT : (q : ℝ) ≤ T)
    change Real.log (q : ℝ) ≤ L at hlog
    linarith
  have hlogq₀ : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast a.den_pos)
  have hXr : X = (4 : ℝ) ^ (k + 1) := by simp only [X, Xn, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hXr]
  exact (norm_mangoldtSum_le_vaughanMinorArcBound a happrox T Q Q hT hQ hQ).trans
    (vaughanMinorArcBound_le_of_scales T Q q X H W hX hH₁ hW rfl hTr hQW hQW₁ hqW
      hdivQ hdivq hlogq₀ hlogq hL₀ hL hdyadic)

end C1.A284049

end

section

namespace C1.A284049

open Filter Topology

/-- Exponential growth eventually dominates any fixed power of the shifted index. -/
theorem eventually_indexPow_le_exp (d : ℕ) (C : ℝ) (hC : 0 ≤ C) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) + 2) ^ d ≤ r ^ (k + 1) := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (C * (3 : ℝ) ^ d)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (eventually_lt_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)] with k hk h₁
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast h₁
  have hbase : (k : ℝ) + 2 ≤ 3 * (k : ℝ) := by linarith
  have hpow : ((k : ℝ) + 2) ^ d ≤ (3 * (k : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
  have hr₀ : 0 < r := zero_lt_one.trans hr
  change (C * (3 : ℝ) ^ d) * ((k : ℝ) ^ d / r ^ k) < 1 at hk
  calc
    _ ≤ C * (3 * (k : ℝ)) ^ d := mul_le_mul_of_nonneg_left hpow hC
    _ = (C * (3 : ℝ) ^ d) * (k : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ r ^ k := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hk
      exact hk.le
    _ ≤ _ := pow_le_pow_right₀ hr.le (Nat.le_succ k)

theorem eventually_indexPow_le_scale (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) + 2) ^ d ≤ (4 : ℝ) ^ (k + 1) :=
  eventually_indexPow_le_exp d C hC (by norm_num)

end C1.A284049

end

section

namespace C1.A284049

open AddCircle Filter

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def RationalPrefixEstimates : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ i ∈ primeArcIndices (arcDenominatorCutoff k),
    ∀ n ≤ 2 * 4 ^ (k + 1),
      ‖mangoldtSum n (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (n : ℂ)‖ ≤
        (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 180

set_option maxHeartbeats 600000 in
theorem scaleArcEstimates_of_prefix (k : ℕ) (hscale : ((k : ℝ) + 2) ^ 110 ≤ (4 : ℝ) ^ (k + 1))
    (hprefix : ∀ i ∈ primeArcIndices (arcDenominatorCutoff k), ∀ n ≤ 2 * 4 ^ (k + 1),
      ‖mangoldtSum n (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (n : ℂ)‖ ≤
        (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 180) : Nonempty (ScaleArcEstimates k 900) := by
  let H := (k : ℝ) + 2
  let Xn : ℕ := 4 ^ (k + 1)
  let X : ℝ := 4 ^ (k + 1)
  let Q := arcDenominatorCutoff k
  let N := Xn / Q
  let δ := H ^ 60 / X
  let W := X / H ^ 180
  have hH : 2 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hH₀ : 0 < H := by linarith only [hH]
  have hH₁ : 1 ≤ H := by linarith only [hH]
  have hX : 0 < X := by dsimp [X]; positivity
  have hscale' : H ^ 110 ≤ X := hscale
  have hmono (n m : ℕ) (hnm : n ≤ m) : H ^ n ≤ H ^ m := pow_le_pow_right₀ hH₁ hnm
  have hXcast : (Xn : ℝ) = X := by simp only [Xn, X, Nat.cast_pow, Nat.cast_ofNat]
  have hQcast : (Q : ℝ) = H ^ 20 := by
    simp only [Q, arcDenominatorCutoff, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, H]
  have hQpos : 0 < Q := by dsimp [Q, arcDenominatorCutoff]; positivity
  have hQ₂ : 2 ≤ Q := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat, hQcast]
    exact (show (2 : ℝ) ≤ 2 ^ 20 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hH _)
  have hQXr : (Q : ℝ) ≤ (Xn : ℝ) := by
    rw [hQcast, hXcast]
    exact (hmono 20 110 (by decide)).trans hscale'
  have hQX : Q ≤ Xn := Nat.cast_le.mp hQXr
  have hδ : 0 < δ := div_pos (pow_pos hH₀ 60) hX
  have hsmall₆₀ : H ^ 60 ≤ X := (hmono 60 110 (by decide)).trans hscale'
  refine ⟨{
    cutoff := Q
    dirichletLimit := N
    radius := δ
    prefixError := W
    cutoff_ge_two := hQ₂
    cutoff_large := ?_
    limit_pos := Nat.div_pos hQX hQpos
    radius_pos := hδ
    prefixError_nonneg := div_nonneg hX.le (pow_nonneg hH₀.le 180)
    radius_le := ?_
    radius_ge := ?_
    prefix_bound := hprefix
    major_error := ?_
    minor_bound := fun α a hq hN ha => minor_arc_bound_at_scale k hsmall₆₀ α a hq hN ha
  }⟩
  · change H ^ 2 ≤ Real.sqrt (Q : ℝ)
    rw [hQcast, Real.le_sqrt (pow_nonneg hH₀.le 2) (pow_nonneg hH₀.le 20), ← pow_mul]
    exact hmono 4 20 (by decide)
  · have heq : 2 * δ * (Q : ℝ) ^ 2 = 2 * H ^ 100 / X := by
      rw [hQcast]
      dsimp [δ]
      ring
    have hlarge : (2 : ℝ) < H ^ 10 :=
      (show (2 : ℝ) < 2 ^ 10 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hH 10)
    rw [heq, div_lt_iff₀ hX, one_mul]
    calc
      _ < H ^ 10 * H ^ 100 := mul_lt_mul_of_pos_right hlarge (pow_pos hH₀ 100)
      _ = H ^ 110 := by ring
      _ ≤ _ := hscale'
  · have hN : Xn < (N + 1) * Q :=
      (Nat.div_lt_iff_lt_mul hQpos).mp (Nat.lt_succ_self N)
    have hNX : X < ((N : ℝ) + 1) * (Q : ℝ) := by
      have hc : (Xn : ℝ) < (((N + 1) * Q : ℕ) : ℝ) := Nat.cast_lt.mpr hN
      simpa only [hXcast, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc
    have hNp : 0 < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
    calc
      _ ≤ (Q : ℝ) / X := (div_le_div_iff₀ hNp hX).2 (by
        rw [one_mul, mul_comm (Q : ℝ)]
        exact hNX.le)
      _ ≤ _ := by
        dsimp only [δ]
        rw [hQcast]
        exact div_le_div_of_nonneg_right (hmono 20 60 (by decide)) hX.le
  · have hsmall : (4 : ℝ) ^ k = X / 4 := by dsimp [X]; rw [pow_succ]; ring
    change let ε := W * (1 + 2 * Real.pi * δ * (2 * X))
      (Q : ℝ) ^ 2 * (ε * (2 * X + (4 : ℝ) ^ k + ε) * (2 * δ)) +
        (Q : ℝ) * (1 / (2 * δ)) ≤ (4 : ℝ) ^ k / 4
    rw [hsmall, hQcast, show X / 4 / 4 = X / 16 by ring]
    exact major_model_budget hH hX

theorem solution_of_rationalPrefixEstimates (h : RationalPrefixEstimates) :
    type_of% @OMA.S_oeis_a284049.main := by
  have hlarge := eventually_indexPow_le_scale 110 1 zero_le_one
  have hscale : ∀ᶠ k : ℕ in atTop, Nonempty (ScaleArcEstimates k 900) := by
    filter_upwards [h, hlarge] with k hk hb
    rw [one_mul] at hb
    exact scaleArcEstimates_of_prefix k hb hk
  obtain ⟨K, hK⟩ := eventually_atTop.mp hscale
  exact solution_of_scaleArcEstimates (by norm_num) K hK

end C1.A284049

end

section

namespace C1.A284049

open AddCircle Filter

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem log_and_count_at_scale (k N : ℕ) (hN : N ≤ 2 * 4 ^ (k + 1)) :
    (Nat.log 2 N : ℝ) + 1 ≤ 2 * ((k : ℝ) + 2) ∧
      Real.log (N : ℝ) ≤ 2 * ((k : ℝ) + 2) := by
  have he : (2 : ℕ) * 4 ^ (k + 1) = 2 ^ (2 * (k + 1) + 1) := by
    rw [pow_add (2 : ℕ) (2 * (k + 1)) 1, pow_mul (2 : ℕ) 2 (k + 1)]
    exact Nat.mul_comm _ _
  have hcnt := Nat.log_mono_right (b := 2) hN
  rw [he, Nat.log_pow (by decide : 1 < 2)] at hcnt
  have hn : Nat.log 2 N + 1 ≤ 2 * (k + 2) := by omega
  have hnr : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ ((2 * (k + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hn
  have hcount : (Nat.log 2 N : ℝ) + 1 ≤ 2 * ((k : ℝ) + 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnr
  refine ⟨hcount, ?_⟩
  by_cases hN₀ : N = 0
  · simp only [hN₀, Nat.cast_zero, Real.log_zero]
    positivity
  have hlog₂ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hpr : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    have hh : (N : ℝ) ≤ ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hp.le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  calc
    _ ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₀)) hpr
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [mul_one, Nat.cast_add, Nat.cast_one] using hcount

private theorem log_at_least_quarter_index {k N : ℕ} (hN : 2 ^ (k + 1) ≤ N) :
    ((k : ℝ) + 2) / 4 ≤ Real.log (N : ℝ) := by
  have hlog₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rwa [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] at h
  have hcast : (2 : ℝ) ^ (k + 1) ≤ (N : ℝ) := by
    have h : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / 2) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg _)
    _ = Real.log ((2 : ℝ) ^ (k + 1)) := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (by positivity) hcast

private theorem primeArcIndex_bounds {Q q a : ℕ} (hi : (⟨q, a⟩ : Σ _ : ℕ, ℕ) ∈ primeArcIndices Q) :
    0 < q ∧ q ≤ Q ∧ a.Coprime q := by
  obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hpos, htop⟩ := Finset.mem_Icc.mp hq
  exact ⟨hpos, htop, (Finset.mem_filter.mp ha).2⟩

private theorem rationalPrefixEstimate_at_scale (k N₀ Q : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hH : 16 ≤ (k : ℝ) + 2)
    (hcoef : 4 * C * (4 : ℝ) ^ 240 ≤ (k : ℝ) + 2)
    (hlarge : 16 * ((k : ℝ) + 2) ^ 222 ≤ (4 : ℝ) ^ (k + 1))
    (hsub : 3 * ((k : ℝ) + 2) ^ 181 ≤ (2 : ℝ) ^ (k + 1))
    (hthreshold : (N₀ : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    (hQreal : (Q : ℝ) ≤ ((k : ℝ) + 2) ^ 20)
    (hprim : ∀ N ≥ N₀, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ Real.log (N : ℝ) ^ 40 →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖twistedMangoldtError N χ‖ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 240) :
    ∀ i ∈ primeArcIndices Q, ∀ N ≤ 2 * 4 ^ (k + 1),
      ‖mangoldtSum N (primeArcCenter i) - (primeArcWeight i.1 : ℂ) * (N : ℂ)‖ ≤
        (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 2) ^ 180 := by
  rintro ⟨q, a⟩ hi N hN
  obtain ⟨hq₀, hqQ, haC⟩ := primeArcIndex_bounds (Q := Q) (q := q) (a := a) hi
  let H := (k : ℝ) + 2
  let Z := (2 : ℝ) ^ (k + 1)
  let X := (4 : ℝ) ^ (k + 1)
  obtain ⟨hcount, hlogN⟩ := log_and_count_at_scale k N hN
  have hZsq : Z ^ 2 = X := by
    dsimp [Z, X]
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
    norm_num
  have hqH : (q : ℝ) ≤ H ^ 20 := (Nat.cast_le.mpr hqQ).trans hQreal
  by_cases hsubN : N ≤ 2 ^ (k + 1)
  · have hNZ : (N : ℝ) ≤ Z := by
      have hc : (N : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hsubN
      simpa only [Z, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hH₁ : 1 ≤ H := (show (1 : ℝ) ≤ 16 by norm_num).trans hH
    have hZn : 0 ≤ Z := pow_nonneg (by norm_num) _
    have hs := rational_prefix_small_at_scale (N := N) (q := q) (a := a) (H := H) (Z := Z)
      hH₁ hZn hq₀ hNZ hlogN hsub
    rw [hZsq] at hs
    exact hs
  · have hZN : (2 : ℕ) ^ (k + 1) ≤ N := (lt_of_not_ge hsubN).le
    have hNpos : 0 < N := (pow_pos (by decide : 0 < (2 : ℕ)) (k + 1)).trans_le hZN
    have hN₀N : N₀ ≤ N := by
      have hZn : ((2 ^ (k + 1) : ℕ) : ℝ) = Z := by simp only [Z, Nat.cast_pow, Nat.cast_ofNat]
      have hc : (N₀ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by rw [hZn]; exact hthreshold
      exact (Nat.cast_le.mp hc).trans hZN
    have hNX : (N : ℝ) ≤ 2 * X := by
      have hc : (N : ℝ) ≤ ((2 * 4 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hN
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hXp : 0 < X := pow_pos (by norm_num) _
    exact rational_prefix_large_of_primitive (N₀ := N₀) (N := N) (q := q) (a := a) (H := H) (X := X)
      hH hXp hC hcoef hlarge hNpos hN₀N
      hNX hq₀ haC hqH (log_at_least_quarter_index hZN) hlogN hcount hprim

theorem rationalPrefixEstimates_of_primitiveMangoldtEstimate (h : PrimitiveMangoldtEstimate) :
    RationalPrefixEstimates := by
  obtain ⟨C, hC, N₀, hprim⟩ := h
  let C₀ := max (16 : ℝ) (4 * C * (4 : ℝ) ^ 240)
  let K := ⌈C₀⌉₊
  have hpoly := eventually_indexPow_le_scale 222 16 (by norm_num)
  have hsmall := eventually_indexPow_le_exp 181 3 (by norm_num) (by norm_num : (1 : ℝ) < 2)
  have hN₀ := eventually_indexPow_le_exp 0 (N₀ : ℝ) (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) < 2)
  unfold RationalPrefixEstimates
  filter_upwards [eventually_ge_atTop K, hpoly, hsmall, hN₀] with k hk hlarge hsub hthreshold
  have hkR : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hHC : C₀ ≤ (k : ℝ) + 2 := (Nat.le_ceil C₀).trans
    (hkR.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))
  have hH : 16 ≤ (k : ℝ) + 2 := (le_max_left _ _).trans hHC
  have hcoef : 4 * C * (4 : ℝ) ^ 240 ≤ (k : ℝ) + 2 := (le_max_right _ _).trans hHC
  have hth : (N₀ : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by simpa only [pow_zero, mul_one] using hthreshold
  have hQreal : (arcDenominatorCutoff k : ℝ) ≤ ((k : ℝ) + 2) ^ 20 := by
    simp only [arcDenominatorCutoff, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, le_refl]
  exact rationalPrefixEstimate_at_scale k N₀ (arcDenominatorCutoff k) C hC hH hcoef hlarge hsub hth hQreal hprim

theorem solution_of_primitiveMangoldtEstimate (h : PrimitiveMangoldtEstimate) :
    type_of% @OMA.S_oeis_a284049.main :=
  solution_of_rationalPrefixEstimates (rationalPrefixEstimates_of_primitiveMangoldtEstimate h)

end C1.A284049

end

section

namespace C1.A284049

open scoped Classical

/-- The real-argument version of the character estimate at the two required exponents. -/
def RealPrimitiveMangoldtEstimate : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x ≥ x₀, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (Real.log x) ^ (40 : ℝ) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖twistedMangoldtPrefix ⌊x⌋₊ χ - (if χ = 1 then (x : ℂ) else 0)‖ ≤
          M * x * (Real.log x) ^ (-240 : ℝ)

theorem primitiveMangoldtEstimate_of_real (h : RealPrimitiveMangoldtEstimate) :
    PrimitiveMangoldtEstimate := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := h
  refine ⟨M, hM.le, ⌈x₀⌉₊, ?_⟩
  intro N hN d hd hdlog χ hχ
  have hx : x₀ ≤ (N : ℝ) := (Nat.le_ceil x₀).trans (Nat.cast_le.mpr hN)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (hx₀.le.trans hx)
  have hdlog' : (d : ℝ) ≤ (Real.log (N : ℝ)) ^ (40 : ℝ) := by
    simpa only [← Nat.cast_ofNat (R := ℝ) (n := 40), Real.rpow_natCast] using hdlog
  have hb := hSW (N : ℝ) hx d hd hdlog' χ hχ
  rw [Nat.floor_natCast, Complex.ofReal_natCast,
    Real.rpow_neg hlog, ← Nat.cast_ofNat (R := ℝ) (n := 240), Real.rpow_natCast,
    ← div_eq_mul_inv] at hb
  exact hb

end C1.A284049

end

/-
The general-purpose primitive-character form of Siegel–Walfisz and the retained
dependencies come from OpenAI's math repository under Apache-2.0.
Upstream commit 3344da59991ed94f9ba711217b29c1d760badfa6.
Upstream theorem OAI.LargePrimeGaps.siegelWalfisz in lean/OAI/NumberTheory/PrimeGaps/Main.lean.

The c1 adaptation merges the retained declarations into this Lean file, removes their
upstream imports, and makes the following six compatibility edits for the venue toolchain.

lean/OAI/NumberTheory/PrimeGaps/ZeroFreeBounds.lean, line 391
  OAI.LargePrimeGaps.character_interior_lower. Try reflexivity before the original ring tactic.
lean/OAI/NumberTheory/PrimeGaps/PrincipalGrowth.lean, line 87
  OAI.LargePrimeGaps.zeta_high_line_bounds. Identify Real.instLE with Real.instPreorder.toLE by reflexivity.
lean/OAI/NumberTheory/PrimeGaps/PrincipalGrowth.lean, line 172
  OAI.LargePrimeGaps.zeta_high_line_lower_aux. Identify the same two order instances by reflexivity.
lean/OAI/NumberTheory/PrimeGaps/MellinSmoothing.lean, line 281
  OAI.LargePrimeGaps.mellinInv_term_riesz. Rewrite with if_neg using the original nonzero hypothesis.
lean/OAI/NumberTheory/PrimeGaps/MellinSmoothing.lean, lines 360 and 371
  OAI.LargePrimeGaps.rieszKernel_tsum_eq. Rewrite with if_neg using the original nonzero hypotheses.

Retained upstream declarations, grouped by repository path.

lean/OAI/NumberTheory/PrimeGaps/CharacterErrors.lean
  OAI.LargePrimeGaps.primeCharacterPrefix
  OAI.LargePrimeGaps.primeCharacterError

lean/OAI/NumberTheory/PrimeGaps/ConductorBounds.lean
  OAI.LargePrimeGaps.SiegelWalfisz
  OAI.LargePrimeGaps.eventually_log_rpow_le_rpow

lean/OAI/NumberTheory/PrimeGaps/DirichletGrowth.lean
  OAI.LargePrimeGaps.discrepancyTail
  OAI.LargePrimeGaps.discrepancyTail_integrable
  OAI.LargePrimeGaps.discrepancyTail_norm_le
  OAI.LargePrimeGaps.discrepancyTail_eq_mellin
  OAI.LargePrimeGaps.discrepancyTail_differentiableAt
  OAI.LargePrimeGaps.periodic_sum_norm_le
  OAI.LargePrimeGaps.char_sum_range_zero
  OAI.LargePrimeGaps.char_sum_Icc_norm_le
  OAI.LargePrimeGaps.seriesDiscrepancy
  OAI.LargePrimeGaps.measurable_seriesDiscrepancy
  OAI.LargePrimeGaps.regularSeries
  OAI.LargePrimeGaps.regularSeries_differentiableAt
  OAI.LargePrimeGaps.regularSeries_eq_LSeries_sub
  OAI.LargePrimeGaps.sum_Icc_zero_eq
  OAI.LargePrimeGaps.weighted_sum_abel
  OAI.LargePrimeGaps.cpow_sub_eq_mul_intervalIntegral
  OAI.LargePrimeGaps.regularSeries_cutoff
  OAI.LargePrimeGaps.sum_cpow_norm_le
  OAI.LargePrimeGaps.norm_intervalIntegral_cpow_le
  OAI.LargePrimeGaps.regularSeries_norm_cutoff
  OAI.LargePrimeGaps.regularSeries_norm_small_power
  OAI.LargePrimeGaps.positiveCoefficients
  OAI.LargePrimeGaps.positiveCoefficients_zero
  OAI.LargePrimeGaps.positiveCoefficients_norm_le
  OAI.LargePrimeGaps.sum_positiveCoefficients
  OAI.LargePrimeGaps.LSeries_positiveCoefficients
  OAI.LargePrimeGaps.discrepancy_character_bound
  OAI.LargePrimeGaps.discrepancy_constant_bound
  OAI.LargePrimeGaps.regularSeries_character_eq
  OAI.LargePrimeGaps.LFunction_norm_small_power
  OAI.LargePrimeGaps.regularSeries_deriv_norm_small_power

lean/OAI/NumberTheory/PrimeGaps/LogParameters.lean
  OAI.LargePrimeGaps.poleRemovedL
  OAI.LargePrimeGaps.primeLogDerivativeRegular
  OAI.LargePrimeGaps.poleRemovedL_differentiable
  OAI.LargePrimeGaps.poleRemovedL_ne_zero
  OAI.LargePrimeGaps.primeLogDerivativeRegular_analyticAt
  OAI.LargePrimeGaps.primeLogDerivativeRegular_eq

lean/OAI/NumberTheory/PrimeGaps/Main.lean
  OAI.LargePrimeGaps.primeCharacterError_log_bound
  OAI.LargePrimeGaps.siegelWalfisz

lean/OAI/NumberTheory/PrimeGaps/MellinSmoothing.lean
  OAI.LargePrimeGaps.rieszKernel
  OAI.LargePrimeGaps.hasMellin_rieszKernel
  OAI.LargePrimeGaps.rieszKernel_eq_max
  OAI.LargePrimeGaps.rieszKernel_continuousAt
  OAI.LargePrimeGaps.rieszDenominator_bound
  OAI.LargePrimeGaps.rieszDenominator_verticalIntegrable
  OAI.LargePrimeGaps.rieszKernel_mellinInv
  OAI.LargePrimeGaps.principal_logRiesz_bound
  OAI.LargePrimeGaps.primitive_logRiesz_bound
  OAI.LargePrimeGaps.logRiesz_poleRemoved_analyticAt
  OAI.LargePrimeGaps.analyticAt_iteratedDeriv_local
  OAI.LargePrimeGaps.vertical_contDiff
  OAI.LargePrimeGaps.vertical_iteratedDeriv
  OAI.LargePrimeGaps.decayMajorant
  OAI.LargePrimeGaps.decayMajorant_integrable
  OAI.LargePrimeGaps.integrable_of_decay_bound
  OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
  OAI.LargePrimeGaps.fourierInv_decay
  OAI.LargePrimeGaps.mellinInv_const_mul
  OAI.LargePrimeGaps.mellinInv_term_riesz
  OAI.LargePrimeGaps.riesz_inverse_integrand_norm
  OAI.LargePrimeGaps.riesz_inverse_integrand_summable
  OAI.LargePrimeGaps.mellinInv_LSeries_riesz
  OAI.LargePrimeGaps.rieszSum
  OAI.LargePrimeGaps.rieszKernel_tsum_eq
  OAI.LargePrimeGaps.rieszSum_mellinInv
  OAI.LargePrimeGaps.poleRieszKernel
  OAI.LargePrimeGaps.hasMellin_poleRieszKernel
  OAI.LargePrimeGaps.poleRieszKernel_continuousAt
  OAI.LargePrimeGaps.poleRiesz_verticalIntegrable
  OAI.LargePrimeGaps.poleRiesz_mellinInv
  OAI.LargePrimeGaps.poleRieszKernel_inv
  OAI.LargePrimeGaps.mellinInv_integrable
  OAI.LargePrimeGaps.mellinInv_add_of_verticalIntegrable

lean/OAI/NumberTheory/PrimeGaps/PrincipalGrowth.lean
  OAI.LargePrimeGaps.zetaRegular_bounds
  OAI.LargePrimeGaps.zeta_deriv_eq_regular
  OAI.LargePrimeGaps.horizontal_growth_lipschitz
  OAI.LargePrimeGaps.zeta_high_line_bounds
  OAI.LargePrimeGaps.zeta_high_line_lower_aux
  OAI.LargePrimeGaps.zeta_high_line_lower
  OAI.LargePrimeGaps.zeta_high_strip_lower_aux
  OAI.LargePrimeGaps.zeta_high_strip_lower
  OAI.LargePrimeGaps.principal_deriv_eq_regular
  OAI.LargePrimeGaps.principal_deriv_growth
  OAI.LargePrimeGaps.principal_strip_lower

lean/OAI/NumberTheory/PrimeGaps/RieszBounds.lean
  OAI.LargePrimeGaps.logRiesz
  OAI.LargePrimeGaps.near_line_denominator
  OAI.LargePrimeGaps.logRiesz_local
  OAI.LargePrimeGaps.logRiesz_iteratedDeriv_bound
  OAI.LargePrimeGaps.logRiesz_power_bound
  OAI.LargePrimeGaps.near_strip_geometry
  OAI.LargePrimeGaps.nonprincipal_logRiesz_bound

lean/OAI/NumberTheory/PrimeGaps/RieszDecay.lean
  OAI.LargePrimeGaps.logRieszVertical
  OAI.LargePrimeGaps.logRieszVertical_contDiff
  OAI.LargePrimeGaps.logRieszVertical_iteratedDeriv
  OAI.LargePrimeGaps.logRieszVertical_bound
  OAI.LargePrimeGaps.logRieszVertical_integrable
  OAI.LargePrimeGaps.logRiesz_mellinInv_bound
  OAI.LargePrimeGaps.primeCoefficients
  OAI.LargePrimeGaps.characterMain
  OAI.LargePrimeGaps.characterMain_norm_le
  OAI.LargePrimeGaps.primeCoefficients_summable
  OAI.LargePrimeGaps.primeCoefficients_norm_le
  OAI.LargePrimeGaps.primeRiesz_identity
  OAI.LargePrimeGaps.logRiesz_verticalIntegrable
  OAI.LargePrimeGaps.primeRiesz_mellinInv
  OAI.LargePrimeGaps.primeRiesz_error_bound
  OAI.LargePrimeGaps.weightedPrefix
  OAI.LargePrimeGaps.weightedPrefix_difference
  OAI.LargePrimeGaps.weightedPrefix_tail_bound
  OAI.LargePrimeGaps.prefix_unsmoothing
  OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum
  OAI.LargePrimeGaps.rpow_one_add_inv_log
  OAI.LargePrimeGaps.primeWeighted_error_bound

lean/OAI/NumberTheory/PrimeGaps/SiegelBounds.lean
  OAI.LargePrimeGaps.quadratic_character_im
  OAI.LargePrimeGaps.regularSeries_im_zero
  OAI.LargePrimeGaps.quadratic_LFunction_im
  OAI.LargePrimeGaps.LSeries_character_summable
  OAI.LargePrimeGaps.LSeries_character_eq
  OAI.LargePrimeGaps.LSeries_zeta_complex_eq
  OAI.LargePrimeGaps.LSeries_zetaMul_eq
  OAI.LargePrimeGaps.quadratic_LFunction_re_pos_of_one_lt
  OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one
  OAI.LargePrimeGaps.quadratic_LFunction_re_pos_of_no_root
  OAI.LargePrimeGaps.productCharacter
  OAI.LargePrimeGaps.changeLevel_natCast
  OAI.LargePrimeGaps.productCharacter_apply
  OAI.LargePrimeGaps.productCharacter_quadratic
  OAI.LargePrimeGaps.productCharacter_ne_one_of_levels_ne
  OAI.LargePrimeGaps.productCharacter_toArithmeticFunction
  OAI.LargePrimeGaps.zeta_product_residue_lower
  OAI.LargePrimeGaps.zeta_re_neg_near_one
  OAI.LargePrimeGaps.LSeries_zeta_complex_summable
  OAI.LargePrimeGaps.biquadraticCoefficients_summable
  OAI.LargePrimeGaps.LSeries_biquadratic_eq
  OAI.LargePrimeGaps.quadratic_residue_lower_of_no_root
  OAI.LargePrimeGaps.biquadratic_norm_bound
  OAI.LargePrimeGaps.biquadratic_residue_lower_of_root
  OAI.LargePrimeGaps.quadratic_siegel_eventual
  OAI.LargePrimeGaps.finite_positive_lower
  OAI.LargePrimeGaps.LFunction_one_finite_lower
  OAI.LargePrimeGaps.quadratic_siegel

lean/OAI/NumberTheory/PrimeGaps/TaylorBounds.lean
  OAI.LargePrimeGaps.power_series_tail_bound
  OAI.LargePrimeGaps.residue_lower_bound_of_taylor
  OAI.LargePrimeGaps.signedTaylorCoeff
  OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
  OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
  OAI.LargePrimeGaps.signedTaylorCoeff_pole
  OAI.LargePrimeGaps.signedTaylorCoeff_sub
  OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg
  OAI.LargePrimeGaps.LSeries_two_re_ge_one
  OAI.LargePrimeGaps.signedTaylorCoeff_regular_nonneg
  OAI.LargePrimeGaps.residue_polynomial_lower
  OAI.LargePrimeGaps.zetaRegular
  OAI.LargePrimeGaps.zetaRegular_differentiableAt
  OAI.LargePrimeGaps.zetaRegular_eq_of_one_lt_re
  OAI.LargePrimeGaps.poleRemovedZeta_eq
  OAI.LargePrimeGaps.zetaRegular_eq
  OAI.LargePrimeGaps.regularSeries_norm_simple
  OAI.LargePrimeGaps.closedBall_two_re_norm
  OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen
  OAI.LargePrimeGaps.LFunction_norm_polynomial
  OAI.LargePrimeGaps.regularizedZetaProduct
  OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn
  OAI.LargePrimeGaps.regularizedZetaProduct_eq
  OAI.LargePrimeGaps.regularizedZetaProduct_bound
  OAI.LargePrimeGaps.PrimePowerEq
  OAI.LargePrimeGaps.PrimePowerEq.refl
  OAI.LargePrimeGaps.PrimePowerEq.mul
  OAI.LargePrimeGaps.primePower_zeta
  OAI.LargePrimeGaps.primePower_one
  OAI.LargePrimeGaps.primePower_character
  OAI.LargePrimeGaps.arithmetic_convolution_nonneg
  OAI.LargePrimeGaps.biquadraticCoefficients
  OAI.LargePrimeGaps.biquadraticCoefficients_multiplicative
  OAI.LargePrimeGaps.biquadraticCoefficients_comm
  OAI.LargePrimeGaps.biquadratic_prime_zero
  OAI.LargePrimeGaps.biquadratic_prime_one
  OAI.LargePrimeGaps.biquadratic_prime_neg_one
  OAI.LargePrimeGaps.biquadraticCoefficients_nonneg

lean/OAI/NumberTheory/PrimeGaps/ZeroFreeBounds.lean
  OAI.LargePrimeGaps.periodic_sum_norm_le_mul
  OAI.LargePrimeGaps.characterMean
  OAI.LargePrimeGaps.characterMean_norm_le
  OAI.LargePrimeGaps.characterMean_eq_zero
  OAI.LargePrimeGaps.discrepancy_characterMean_bound
  OAI.LargePrimeGaps.LFunction_regularSeries_characterMean
  OAI.LargePrimeGaps.LFunction_deriv_norm_small_power
  OAI.LargePrimeGaps.characterRegular
  OAI.LargePrimeGaps.character_line_bounds
  OAI.LargePrimeGaps.line_growth_lipschitz
  OAI.LargePrimeGaps.three_four_one_lower
  OAI.LargePrimeGaps.line_sample_norm
  OAI.LargePrimeGaps.LFunction_norm_le_regular_add_pole
  OAI.LargePrimeGaps.characterRegular_eq_nonprincipal
  OAI.LargePrimeGaps.nonprincipal_line_lower_aux
  OAI.LargePrimeGaps.nonprincipal_line_lower
  OAI.LargePrimeGaps.character_interior_lower
  OAI.LargePrimeGaps.nonprincipal_strip_lower_aux
  OAI.LargePrimeGaps.nonprincipal_strip_lower
-/

section

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs

theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open Finset

lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]

lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring

lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp

lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring

lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)

lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊

lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring

lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

open Finset

open Complex Filter Topology Finset

lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith

open Complex Filter Topology Finset Set MeasureTheory

noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs

lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h

lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s

lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd

lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring

open Complex Finset ArithmeticFunction

open scoped ComplexOrder

def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)

lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl

lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h

lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]

lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]

lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]

open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one

lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)

end

section

open Complex Finset ArithmeticFunction

noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h

lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]

lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc

lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

end

section

open Complex Filter Topology Set MeasureTheory Finset

open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring

lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith

end

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)

lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring

lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)

lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]

lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)

lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)

theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset

lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)

lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp

lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]

lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring

lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]

lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring

noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)

lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith

lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

end

lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith

open Complex Filter Topology Finset

lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]

lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)

lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]

lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo

lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> first | rfl | ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv

lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1 <;> try exact (rfl : Real.instLE = Real.instPreorder.toLE)
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1 <;> try exact (rfl : Real.instLE = Real.instPreorder.toLE)
  field_simp
  ring

lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh

lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring

lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))

lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith

lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]

open Complex Filter Topology

lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))

lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

open Complex Real Set MeasureTheory Filter Topology

lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))

lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]

open Complex Real Set MeasureTheory Filter Topology

noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf

lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')

lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]

lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t

lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

open Complex Real Set MeasureTheory Filter Topology

noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring

lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he

lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

open Complex Real Set MeasureTheory Filter Topology

noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n

lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring

lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn

open Complex Real Set MeasureTheory Filter Topology

lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr

end LargePrimeGaps

end OAI

end

section

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps

end OAI

end

namespace C1.A284049

open scoped Classical

theorem real_character_input : RealPrimitiveMangoldtEstimate := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ :=
    OAI.LargePrimeGaps.siegelWalfisz 240 40 (by norm_num) (by norm_num)
  refine ⟨M, hM, x₀, hx₀, ?_⟩
  intro x hx d hd hdlog χ hχ
  have hinterval : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [OAI.LargePrimeGaps.primeCharacterError, OAI.LargePrimeGaps.primeCharacterPrefix,
    hinterval, twistedMangoldtPrefix] using hSW x hx d hd hdlog χ hχ

end C1.A284049

theorem OMA.solution : type_of% @OMA.S_oeis_a284049.main := by
  exact C1.A284049.solution_of_primitiveMangoldtEstimate
    (C1.A284049.primitiveMangoldtEstimate_of_real C1.A284049.real_character_input)
