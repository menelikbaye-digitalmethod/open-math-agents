import OMAStatements.S_oeis_a360549

-- Reduction oeis-a360549.R1 of A360549: a(n) is the least prime p not already in the sequence such that a(n-1) + p is a triprime; a(1) = 2.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a360549_R1

open OMA.S_oeis_a360549

/-- No stall (pure number theory): for every prime `q` and every finite set `s` there is a prime
`p ∉ s` such that `q + p` is a triprime. This makes every step of A360549 well defined. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → ∀ s : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ s ∧
  (Nat.primeFactorsList (q + p)).length = 3

/-- Hitting (weak form): for every odd prime `p`, infinitely often either `a n + p` is a triprime
(so `p` is an admissible successor of `a n`) or the next term is at most `p`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
  ((Nat.primeFactorsList (a n + p)).length = 3 ∨ a (n + 1) ≤ p)

lemma head_succ (k : ℕ) : (terms (k + 1)).headD 0 = next (terms k) := rfl

lemma head_prime (h1 : H1) : ∀ k, ((terms k).headD 0).Prime
  | 0 => by simp [terms, Nat.prime_two]
  | k + 1 => by
    rw [head_succ]
    obtain ⟨p, hp, hps, h3⟩ := h1 _ (head_prime h1 k) (terms k).toFinset
    have hne : {p : ℕ | p.Prime ∧ p ∉ terms k ∧
        (Nat.primeFactorsList ((terms k).headD 0 + p)).length = 3}.Nonempty :=
      ⟨p, hp, by simpa using hps, h3⟩
    exact (Nat.sInf_mem hne).1

lemma next_not_mem (h1 : H1) (k : ℕ) : next (terms k) ∉ terms k := by
  obtain ⟨p, hp, hps, h3⟩ := h1 _ (head_prime h1 k) (terms k).toFinset
  have hne : {p : ℕ | p.Prime ∧ p ∉ terms k ∧
      (Nat.primeFactorsList ((terms k).headD 0 + p)).length = 3}.Nonempty :=
    ⟨p, hp, by simpa using hps, h3⟩
  exact (Nat.sInf_mem hne).2.1

lemma head_mem (j : ℕ) : (terms j).headD 0 ∈ terms j := by
  cases j with
  | zero => simp [terms]
  | succ j => simp [terms]

lemma terms_mono {j k : ℕ} (hjk : j ≤ k) {x : ℕ} (hx : x ∈ terms j) : x ∈ terms k := by
  induction k, hjk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => simp [terms, ih]

lemma mem_terms {k x : ℕ} (hx : x ∈ terms k) : ∃ j ≤ k, (terms j).headD 0 = x := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton] at hx
    exact ⟨0, le_rfl, by simp [terms, hx]⟩
  | succ k ih =>
    simp only [terms, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact ⟨k + 1, le_rfl, by rw [head_succ, hx]⟩
    · obtain ⟨j, hj, hjx⟩ := ih hx
      exact ⟨j, by omega, hjx⟩

lemma head_inj (h1 : H1) {i j : ℕ} (hij : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [head_succ]
  intro h
  exact next_not_mem h1 j (h ▸ terms_mono (by omega) (head_mem i))

lemma a_succ (n : ℕ) : a (n + 1) = (terms n).headD 0 := by simp [a]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360549.main := by
  intro h1 h2 p hp
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hh : ∀ j, (terms j).headD 0 ≠ p := fun j hj => hne (j + 1) (by omega) (by rw [a_succ, hj])
  have hp2 : p ≠ 2 := fun h => hh 0 (by simp [terms, h])
  have hnot : ∀ k, p ∉ terms k := fun k hk => by
    obtain ⟨j, -, hj⟩ := mem_terms hk
    exact hh j hj
  have hS : ∀ N, ∃ j, N < j ∧ (terms j).headD 0 ≤ p := by
    intro N
    obtain ⟨n, hn, hcase⟩ := h2 p hp hp2 (N + 2)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m + 1, by omega, ?_⟩
    rcases hcase with h3 | hle
    · rw [head_succ]
      apply Nat.sInf_le
      refine ⟨hp, hnot m, ?_⟩
      rwa [a_succ] at h3
    · rwa [a_succ] at hle
  have hinf : {j | (terms j).headD 0 ≤ p}.Infinite :=
    Set.infinite_of_forall_exists_gt (fun N => by
      obtain ⟨j, hj, hjp⟩ := hS N
      exact ⟨j, hjp, hj⟩)
  have hinj : Set.InjOn (fun j => (terms j).headD 0) {j | (terms j).headD 0 ≤ p} := by
    intro i _ j _ hij
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact head_inj h1 h hij
    · exact head_inj h1 h hij.symm
  have himg := hinf.image hinj
  apply himg
  apply (Set.finite_Iic p).subset
  rintro _ ⟨j, hj, rfl⟩
  exact hj

end OMA.R_oeis_a360549_R1
