import OMAStatements.S_oeis_a257862

-- Reduction oeis-a257862.R1 of the prime-support variant of the Yellowstone sequence.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a257862_R1

open OMA.S_oeis_a257862

/-- Every pair of distinct primes occurs together in the support of a term. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∃ n : ℕ, p ∈ (a n).primeFactors ∧ q ∈ (a n).primeFactors

/-- A set of at least two primes seen together can be extended by one more prime. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (p : ℕ), 2 ≤ s.card → p.Prime → p ∉ s →
    (∃ n : ℕ, s ⊆ (a n).primeFactors) →
      ∃ n : ℕ, insert p s ⊆ (a n).primeFactors

section

private lemma pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private lemma pre_last (n : ℕ) : (pre (n + 1)).getLastD 0 = a n := by
  rw [pre, List.getLastD_concat]
  rfl

private lemma pre_drop_last (n : ℕ) : (pre (n + 1)).dropLast = pre n := by
  simp [pre]

private lemma greedy_formula (n : ℕ) (hn : 1 ≤ n) :
    a (n + 2) =
      sInf {m | 0 < m ∧ m ∉ pre (n + 2) ∧ m.Coprime (a (n + 1)) ∧
        (m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)} := by
  have hlen : ¬ (pre (n + 2)).length < 3 := by rw [pre_length]; omega
  change next (pre (n + 2)) = _
  simp only [next, if_neg hlen, pre_last, pre_drop_last]

private lemma mem_pre_of_lt {i n : ℕ} (hi : i < n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pre, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (by simp [a])

private lemma choose_candidate (n : ℕ) (hn : 1 ≤ n)
    (hx : 0 < a n) (hy : 0 < a (n + 1)) (hc : (a n).Coprime (a (n + 1))) :
    0 < a (n + 2) ∧ a (n + 2) ∉ pre (n + 2) ∧
      (a (n + 2)).Coprime (a (n + 1)) := by
  let s := (pre (n + 2)).toFinset
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (s.sup id + 1)
  have hlarge {k : ℕ} (hk : k ∈ pre (n + 2)) : k < p := by
    have hle : k ≤ s.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hk)
    omega
  have hp_large : a (n + 1) < p := hlarge (mem_pre_of_lt (by omega))
  have hpos : 0 < a n * p := Nat.mul_pos hx hprime.pos
  have hnew : a n * p ∉ pre (n + 2) := by
    intro hm
    exact (not_lt_of_ge (Nat.le_of_dvd hpos (dvd_mul_left p (a n)))) (hlarge hm)
  have hcop : (a n * p).Coprime (a (n + 1)) :=
    hc.mul_left (Nat.coprime_of_lt_prime hy.ne' hp_large hprime)
  have hadm : {m : ℕ | 0 < m ∧ m ∉ pre (n + 2) ∧ m.Coprime (a (n + 1)) ∧
      (m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)}.Nonempty :=
    ⟨a n * p, hpos, hnew, hcop,
      Or.inr (Nat.primeFactors_mono (dvd_mul_right (a n) p) hpos.ne')⟩
  have hchoice := Nat.sInf_mem hadm
  rw [← greedy_formula n hn] at hchoice
  exact ⟨hchoice.1, hchoice.2.1, hchoice.2.2.1⟩

private lemma local_invariants (n : ℕ) :
    0 < a n ∧ 0 < a (n + 1) ∧ (a n).Coprime (a (n + 1)) := by
  induction n with
  | zero => norm_num [a, pre, next, Nat.Coprime]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [a, pre, next, Nat.Coprime]
    · obtain ⟨hpos, _, hcop⟩ := choose_candidate n (by omega) ih.1 ih.2.1 ih.2.2
      exact ⟨ih.2.1, hpos, hcop.symm⟩

private lemma sequence_injective : Function.Injective a := by
  have hfresh (n : ℕ) : a n ∉ pre n := by
    by_cases h : 3 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨hpos, hpos', hcop⟩ := local_invariants k
      exact (choose_candidate k (by omega) hpos hpos' hcop).2.1
    · interval_cases n <;> norm_num [a, pre, next]
  intro i j hij
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hfresh j (hij ▸ mem_pre_of_lt hlt)
  · exact hfresh i (hij.symm ▸ mem_pre_of_lt hgt)

private lemma covers_finite_support (hpairs : H1) (hextend : H2) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) : ∃ n : ℕ, s ⊆ (a n).primeFactors := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hsp (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
    by_cases hcard : 2 ≤ s.card
    · exact hextend s p hcard hp hps (ih hsp)
    · have hsmall : s.card ≤ 1 := by omega
      rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
        obtain ⟨n, hnp, _⟩ := hpairs p q hp hprime (by omega)
        exact ⟨n, by simpa using hnp⟩
      · obtain ⟨n, hnp, hnq⟩ := hpairs p q hp (hsp q hq)
          (fun h => hps (h ▸ hq))
        refine ⟨n, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hnp
        · rwa [Finset.card_le_one.mp hsmall r hr q hq]

private lemma covers_finite_support_late (hpairs : H1) (hextend : H2) (m N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ m.primeFactors ⊆ (a n).primeFactors := by
  let s := (pre N).toFinset
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (s.sup id + 1)
  obtain ⟨n, hn⟩ := covers_finite_support hpairs hextend (insert p m.primeFactors) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hprime
    · exact (Nat.mem_primeFactors.mp hq).1)
  refine ⟨n, ?_, fun q hq => hn (Finset.mem_insert_of_mem hq)⟩
  by_contra h
  have hmem : a n ∈ s := List.mem_toFinset.mpr (mem_pre_of_lt (by omega))
  have hle : a n ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hpa := Nat.le_of_mem_primeFactors (hn (Finset.mem_insert_self p m.primeFactors))
  omega

private lemma appears_of_late_support (hpairs : H1) (hextend : H2)
    {m : ℕ} (hm : 0 < m) : ∃ n : ℕ, a n = m := by
  by_contra hmissing
  obtain ⟨B, hB⟩ := (Set.finite_Iic m |>.preimage sequence_injective.injOn).bddAbove
  obtain ⟨n, hlate, hsub⟩ := covers_finite_support_late hpairs hextend m (B + 1)
  have hc : m.Coprime (a (n + 1)) := by
    refine Nat.coprime_of_dvd fun p hprime hpm hpnext => ?_
    have hpn := Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hprime, hpm, hm.ne'⟩))
    have hg := Nat.dvd_gcd hpn hpnext
    rw [(local_invariants n).2.2.gcd_eq_one] at hg
    exact hprime.not_dvd_one hg
  have hnew : m ∉ pre (n + 2) := by
    have hpre : ∀ k : ℕ, m ∈ pre k → ∃ i, a i = m := by
      intro k
      induction k with
      | zero => simp [pre]
      | succ k ih =>
        rw [pre, List.mem_append]
        rintro (h | h)
        · exact ih h
        · exact ⟨k, by simpa [a, eq_comm] using h⟩
    exact fun h => hmissing (hpre _ h)
  have hmin : a (n + 2) ≤ m := by
    rw [greedy_formula n (by omega)]
    exact Nat.sInf_le ⟨hm, hnew, hc, Or.inl hsub⟩
  have hbound : n + 2 ≤ B := hB hmin
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257862.main := by
  intro hpairs hextend
  exact ⟨fun n => (local_invariants n).1, sequence_injective,
    fun _ hm => appears_of_late_support hpairs hextend hm⟩

end

end OMA.R_oeis_a257862_R1
