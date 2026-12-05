import OMAStatements.S_oeis_a268495

open OMA.S_oeis_a268495

private theorem exists_above_finset (s : Finset ℕ) : ∃ b : ℕ, ∀ m ∈ s, m < b := by
  refine ⟨s.sup id + 1, fun m hm => Nat.lt_succ_of_le ?_⟩
  exact Finset.le_sup (f := id) hm

private theorem next_isLeast (n : ℕ) :
    IsLeast {m : ℕ | m ∉ insert (a268630 n) (earlier n) ∧
      (a268630 n ^ 2 + m).Prime} (a268630 (n + 1)) := by
  let candidates : Set ℕ := {m | m ∉ insert (a268630 n) (earlier n) ∧
    (a268630 n ^ 2 + m).Prime}
  change IsLeast candidates (sInf candidates)
  obtain ⟨b, hb⟩ := exists_above_finset (insert (a268630 n) (earlier n))
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (a268630 n ^ 2 + b)
  have hnonempty : candidates.Nonempty := by
    refine ⟨p - a268630 n ^ 2, ?_, ?_⟩
    · intro hm
      have hlt := hb _ hm
      omega
    · have heq : a268630 n ^ 2 + (p - a268630 n ^ 2) = p := by omega
      rwa [heq]
  exact ⟨Nat.sInf_mem hnonempty, fun _ hm => Nat.sInf_le hm⟩

private theorem mem_earlier {m n : ℕ} :
    m ∈ earlier n ↔ ∃ k < n, a268630 k = m := by
  induction n with
  | zero => simp [earlier, greedyState]
  | succ n ih =>
    change m ∈ insert (a268630 n) (earlier n) ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨k, hk, heq⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, heq⟩
    · rintro ⟨k, hk, heq⟩
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | hlt
      · exact Or.inl heq.symm
      · exact Or.inr ⟨k, hlt, heq⟩

private theorem current_fresh (n : ℕ) : a268630 n ∉ earlier n := by
  cases n with
  | zero => simp [earlier, greedyState]
  | succ n => exact (next_isLeast n).1.1

private theorem source_injective : Function.Injective a268630 := by
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (current_fresh j (mem_earlier.mpr ⟨i, hij, heq⟩))
  · exact hij
  · exact False.elim (current_fresh i (mem_earlier.mpr ⟨j, hji, heq.symm⟩))

private theorem later_fresh {n k : ℕ} (hnk : n ≤ k) : a268630 k ∉ earlier n := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := mem_earlier.mp hmem
  exact current_fresh k (mem_earlier.mpr ⟨j, hj.trans_le hnk, heq⟩)

private theorem mex_isLeast (n : ℕ) : IsLeast {m : ℕ | m ∉ earlier n} (mex n) := by
  obtain ⟨b, hb⟩ := exists_above_finset (earlier n)
  exact ⟨Nat.sInf_mem ⟨b, fun hm => (Nat.lt_irrefl b) (hb b hm)⟩,
    fun _ hm => Nat.sInf_le hm⟩

private theorem mex_location {n k : ℕ} (hk : a268630 k = mex n) : n ≤ k := by
  apply Nat.le_of_not_gt
  intro hkn
  exact (mex_isLeast n).1 (mem_earlier.mpr ⟨k, hkn, hk⟩)

private theorem exists_later_hit (hsurj : Function.Surjective a268630) (n : ℕ) :
    ∃ k, n ≤ k ∧ a268630 k = mex k := by
  obtain ⟨k, hk⟩ := hsurj (mex n)
  have hnk := mex_location hk
  refine ⟨k, hnk, le_antisymm ?_ ?_⟩
  · rw [hk]
    apply (mex_isLeast n).2
    intro hmem
    obtain ⟨j, hj, heq⟩ := mem_earlier.mp hmem
    exact (mex_isLeast k).1 (mem_earlier.mpr ⟨j, hj.trans_le hnk, heq⟩)
  · exact (mex_isLeast k).2 (current_fresh k)

theorem OMA.solution : type_of% @OMA.S_oeis_a268495.main := by
  classical
  constructor
  · intro hperm n
    constructor
    · intro hlate
      obtain ⟨k, hk⟩ := hperm.2 (mex n)
      have hnk := mex_location hk
      rcases hnk.eq_or_lt with rfl | hlt
      · exact hk
      · have hle := (mex_isLeast n).2 (current_fresh n)
        have hlt' := hlate k hlt
        omega
    · intro hhit k hnk
      have hle := (mex_isLeast n).2 (later_fresh hnk.le)
      rw [← hhit] at hle
      exact lt_of_le_of_ne hle (fun heq => (Nat.ne_of_lt hnk) (hperm.1 heq))
  · constructor
    · intro hfinite hperm
      have hindices : {n : ℕ | a268630 n = mex n}.Finite :=
        (Set.finite_image_iff source_injective.injOn).1 hfinite
      obtain ⟨N, hN⟩ := hindices.bddAbove
      obtain ⟨k, hk, hhit⟩ := exists_later_hit hperm.2 (N + 1)
      have hbound : k ≤ N := hN hhit
      omega
    · intro hnotperm
      have hnotsurj : ¬ Function.Surjective a268630 :=
        fun hsurj => hnotperm ⟨source_injective, hsurj⟩
      obtain ⟨b, hb⟩ : ∃ b, ∀ k, a268630 k ≠ b := by
        simpa only [Function.Surjective, not_forall, not_exists] using hnotsurj
      refine (Set.finite_le_nat b).subset ?_
      rintro m ⟨k, hhit, rfl⟩
      change a268630 k = mex k at hhit
      rw [hhit]
      apply (mex_isLeast k).2
      intro hmem
      obtain ⟨j, _, hj⟩ := mem_earlier.mp hmem
      exact hb j hj
