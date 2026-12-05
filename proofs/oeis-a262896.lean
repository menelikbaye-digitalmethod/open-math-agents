import OMAStatements.S_oeis_a262896

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_oeis_a262896 in
lemma OMA.bound (k : ℕ) : k ≤ 2 * f k + 2 := by
  have h : k.divisors ⊆ insert k (Finset.Icc 1 (k/2)) := by
    intro d hd
    have hd' := Nat.mem_divisors.1 hd
    rw [Finset.mem_insert, Finset.mem_Icc]
    by_cases hdk : d = k
    · exact Or.inl hdk
    · right
      have h1 : 0 < d := Nat.pos_of_mem_divisors hd
      have h2 : d < k := lt_of_le_of_ne (Nat.divisor_le hd) hdk
      obtain ⟨c, hc⟩ := hd'.1
      have hc2 : 2 ≤ c := by
        by_contra hcon
        have h5 : c ≤ 1 := by omega
        have h8 := Nat.mul_le_mul_left d h5
        omega
      have h6 : d * 2 ≤ k := le_trans (Nat.mul_le_mul_left d hc2) (le_of_eq hc.symm)
      omega
  have h2 := le_trans (Finset.card_le_card h) (Finset.card_insert_le _ _)
  rw [Nat.card_Icc] at h2
  show k ≤ 2 * (k - k.divisors.card) + 2
  omega

open OMA.S_oeis_a262896 in
lemma OMA.step (A : ℕ → Prop) (x : ℕ)
    (h : {k : ℕ | ∃ j, f^[j] k = x ∧ ∀ i < j, A (f^[i] k)}.Infinite) :
    ∃ y, (x < y ∧ f y = x ∧ A y) ∧ {k : ℕ | ∃ j, f^[j] k = y ∧ ∀ i < j, A (f^[i] k)}.Infinite := by
  classical
  by_contra hcon
  apply h
  have hY : {y | x < y ∧ f y = x ∧ A y}.Finite := by
    apply (Set.finite_Iic (2 * x + 2)).subset
    intro y hy
    have h3 := OMA.bound y
    rw [hy.2.1] at h3
    exact h3
  have hU : (⋃ y ∈ {y | x < y ∧ f y = x ∧ A y},
      {k : ℕ | ∃ j, f^[j] k = y ∧ ∀ i < j, A (f^[i] k)}).Finite := by
    apply hY.biUnion
    intro y hy
    by_contra hinf
    exact hcon ⟨y, hy, hinf⟩
  apply (hU.insert x).subset
  rintro k ⟨j, hj, hA⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hk : k = x
    · exact Set.mem_insert_iff.2 (Or.inl hk)
    cases j with
    | zero => exact absurd hj hk
    | succ p =>
      by_cases hp : f^[p] k = x
      · exact ih p (Nat.lt_succ_self p) hp (fun i hi => hA i (by omega))
      apply Set.mem_insert_of_mem
      have hfy : f (f^[p] k) = x := by
        rw [Function.iterate_succ_apply'] at hj
        exact hj
      have hlt : x < f^[p] k := by
        have h4 : f (f^[p] k) ≤ f^[p] k := Nat.sub_le _ _
        omega
      simp only [Set.mem_iUnion]
      exact ⟨f^[p] k, ⟨hlt, hfy, hA p (by omega)⟩, p, rfl, fun i hi => hA i (by omega)⟩

open OMA.S_oeis_a262896 in
lemma OMA.reach (k : ℕ) : ∃ j, f^[j] k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · exact ⟨0, hk⟩
    have h1 : 0 < k.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hk⟩
    have h2 : f k < k := by
      show k - k.divisors.card < k
      omega
    obtain ⟨j, hj⟩ := ih (f k) h2
    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

open OMA.S_oeis_a262896 in
lemma OMA.grow (x : ℕ) (h : Inf' x) : ∃ y, x < y ∧ f y = x ∧ Inf' y := by
  have h' : {k : ℕ | ∃ j, f^[j] k = x ∧ ∀ i < j, (fun _ => True) (f^[i] k)}.Infinite := by
    refine Set.Infinite.mono ?_ h
    rintro k ⟨j, hj⟩
    exact ⟨j, hj, fun _ _ => trivial⟩
  obtain ⟨y, hy, hi⟩ := OMA.step (fun _ => True) x h'
  refine ⟨y, hy.1, hy.2.1, Set.Infinite.mono ?_ hi⟩
  rintro k ⟨j, hj, _⟩
  exact ⟨j, hj⟩

open OMA.S_oeis_a262896 in
lemma OMA.t0 : t 0 = 0 := by
  simp [OMA.S_oeis_a262896.t]

open OMA.S_oeis_a262896 in
lemma OMA.tsucc (n : ℕ) : t (n + 1) = sInf {y : ℕ | t n < y ∧ f y = t n ∧ Inf' y} := by
  simp [OMA.S_oeis_a262896.t]

open OMA.S_oeis_a262896 in
lemma OMA.tinf (n : ℕ) : Inf' (t n) := by
  induction n with
  | zero =>
    rw [OMA.t0]
    refine Set.Infinite.mono ?_ (Set.infinite_univ (α := ℕ))
    intro k _
    exact OMA.reach k
  | succ n ih =>
    rw [OMA.tsucc]
    exact (Nat.sInf_mem (s := {y : ℕ | t n < y ∧ f y = t n ∧ Inf' y}) (OMA.grow _ ih)).2.2

open OMA.S_oeis_a262896 in
lemma OMA.tstep (n : ℕ) : t n < t (n + 1) ∧ f (t (n + 1)) = t n := by
  have h := Nat.sInf_mem (s := {y : ℕ | t n < y ∧ f y = t n ∧ Inf' y}) (OMA.grow _ (OMA.tinf n))
  rw [OMA.tsucc]
  exact ⟨h.1, h.2.1⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a262896.main := by
  intro huniq n
  by_contra hinf
  let A : ℕ → Prop := fun y => ∀ m, n < m → y ≠ OMA.S_oeis_a262896.t m
  let P : ℕ → Prop := fun x => {k : ℕ | ∃ j, OMA.S_oeis_a262896.f^[j] k = x ∧
    ∀ i < j, A (OMA.S_oeis_a262896.f^[i] k)}.Infinite
  have h0 : P (OMA.S_oeis_a262896.t n) := by
    refine Set.Infinite.mono ?_ hinf
    rintro k ⟨_, j, hj, h⟩
    exact ⟨j, hj, fun i hi => h i (le_of_lt hi)⟩
  have hnext : ∀ p : {y // P y}, ∃ q : {y // P y},
      p.1 < q.1 ∧ OMA.S_oeis_a262896.f q.1 = p.1 ∧ A q.1 := by
    intro p
    obtain ⟨y, hy, hi⟩ := OMA.step A p.1 p.2
    exact ⟨⟨y, hi⟩, hy⟩
  choose g hg using hnext
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → ℕ, s 0 = OMA.S_oeis_a262896.t n ∧
      ∀ m, s m < s (m + 1) ∧ OMA.S_oeis_a262896.f (s (m + 1)) = s m ∧ A (s (m + 1)) := by
    refine ⟨fun m => (g^[m] ⟨_, h0⟩).1, rfl, fun m => ?_⟩
    simp only [Function.iterate_succ_apply']
    exact hg _
  obtain ⟨u, hlow, hhigh⟩ : ∃ u : ℕ → ℕ, (∀ m ≤ n, u m = OMA.S_oeis_a262896.t m) ∧
      (∀ d, u (n + d) = s d) := by
    refine ⟨fun m => if m ≤ n then OMA.S_oeis_a262896.t m else s (m - n),
      fun m hm => if_pos hm, fun d => ?_⟩
    by_cases hd : d = 0
    · subst hd
      simp [hs0]
    · have h7 : ¬ n + d ≤ n := by omega
      simp only [if_neg h7, Nat.add_sub_cancel_left]
  have hu : u = OMA.S_oeis_a262896.t := by
    apply huniq
    · rw [hlow 0 (Nat.zero_le n), OMA.t0]
    · intro m
      by_cases h : m < n
      · rw [hlow m (by omega), hlow (m + 1) (by omega)]
        exact OMA.tstep m
      · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
        rw [Nat.add_assoc, hhigh, hhigh]
        exact ⟨(hs d).1, (hs d).2.1⟩
  have h1 := hhigh 1
  rw [hu] at h1
  exact (hs 0).2.2 (n + 1) (Nat.lt_succ_self n) h1.symm
