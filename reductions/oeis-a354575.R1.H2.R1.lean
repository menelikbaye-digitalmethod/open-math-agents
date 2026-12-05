import OMAReductions.R_oeis_a354575_R1

-- Credit: @csjune
namespace OMA.R_oeis_a354575_R1_H2_R1

open OMA.S_oeis_a354575

theorem term_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

theorem term_next (k : ℕ) : a (k + 2) = OMA.S_oeis_a354575.next (terms k) := by
  rw [term_head (k + 1)]
  rfl

private theorem next_spec (L : List ℕ) (hh : 0 < L.headD 0) :
    let x := OMA.S_oeis_a354575.next L
    0 < x ∧ x ∉ L ∧ x.Coprime (L.headD 0) ∧ (x : ℤ) - L.headD 0 ∉ diffs L := by
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ m.Coprime (L.headD 0) ∧
    (m : ℤ) - L.headD 0 ∉ diffs L}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  obtain ⟨A, hA⟩ := L.toFinset.finite_toSet.bddAbove
  obtain ⟨D, hD⟩ := (diffs L).toFinset.finite_toSet.bddAbove
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (A + L.headD 0 + D.toNat + 1)
  refine ⟨p, hp.pos, ?_, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh (by omega)), ?_⟩
  · intro h
    have := hA (List.mem_toFinset.mpr h)
    omega
  · intro h
    have := hD (List.mem_toFinset.mpr h)
    omega

theorem term_pos (i : ℕ) : 0 < a (i + 1) := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [term_next]
    exact (next_spec _ (term_head i ▸ ih)).1

private theorem mem_history (x k : ℕ) : x ∈ terms k ↔ ∃ i ≤ k, a (i + 1) = x := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← term_next]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem distinct_of_lt {i j : ℕ} (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  have hmem := (mem_history (a (k + 2)) k).mpr ⟨i, by omega, he⟩
  rw [term_next] at hmem
  exact (next_spec _ (term_head k ▸ term_pos k)).2.1 hmem

theorem terms_injective : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct_of_lt h he).elim
  · exact h
  · exact (distinct_of_lt h he.symm).elim

/-- Every bounded set of possible terms is eventually left behind. -/
theorem eventually_exceeds (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < a (i + 1) :=
  Filter.eventually_atTop.mp (terms_injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B))

/-- At late positions lying within a fixed distance of the running maximum,
the difference to a fixed target has not occurred before. -/
def H1 : Prop :=
  ∀ m K : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    (∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K) → (m : ℤ) - a (n + 1) ∉ diffs (terms n)

/-- For each positive target there are arbitrarily late coprime terms within
a fixed distance (depending on the target) of the running maximum. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    m.Coprime (a (n + 1)) ∧ ∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K

/-- An omitted target eventually shares a factor with every term in each
fixed-width band below the running maximum, provided the differences are fresh. -/
theorem coprime_obstruction (fresh : H1) (m K : ℕ) (hm : 0 < m)
    (missing : ∀ i : ℕ, a (i + 1) ≠ m) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K) →
      ¬m.Coprime (a (n + 1)) := by
  obtain ⟨N, hN⟩ := fresh m K
  obtain ⟨T, hT⟩ := eventually_exceeds m
  refine ⟨max N T, ?_⟩
  intro n hn hband hc
  have unused : m ∉ terms n := by
    intro h
    obtain ⟨i, _, hi⟩ := (mem_history m n).mp h
    exact missing i hi
  have hd := hN n (le_trans (le_max_left _ _) hn) hband
  rw [term_head n] at hc hd
  have small : a (n + 2) ≤ m := by
    rw [term_next]
    unfold OMA.S_oeis_a354575.next
    exact Nat.sInf_le ⟨hm, unused, hc, hd⟩
  exact (Nat.not_lt_of_ge small) (hT (n + 1) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a354575_R1.H2 := by
  intro fresh recurrent
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    exact term_pos j
  · intro x hx y hy he
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    exact congrArg Nat.succ (terms_injective he)
  · intro m hm
    by_contra missing
    obtain ⟨K, hK⟩ := recurrent m hm
    have nohit (i : ℕ) : a (i + 1) ≠ m := fun hi =>
      missing ⟨i + 1, Nat.succ_pos i, hi⟩
    obtain ⟨N, hN⟩ := coprime_obstruction fresh m K hm nohit
    obtain ⟨n, hn, hc, hband⟩ := hK N
    exact hN n hn hband hc

end OMA.R_oeis_a354575_R1_H2_R1
