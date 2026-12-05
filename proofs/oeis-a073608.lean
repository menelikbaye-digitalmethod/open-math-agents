import OMAStatements.S_oeis_a073608

/-!
Proof for OEIS A073608: the greedy sequence has the six terms 1, 3, 5, 8, 10, 12 and then stops.
A single step lemma turns the known terms into the next one. The finitely many facts about numbers
below 12 are left to `decide`, through the table `pp` of the prime powers below 12.
-/

namespace BC4A

open OMA.S_oeis_a073608

/-- The terms of the sequence. -/
abbrev vals : ℕ → ℕ := fun k => ([1, 3, 5, 8, 10, 12] : List ℕ).getD k 0

/-- The prime powers below 12, as a decidable table. -/
abbrev pp (n : ℕ) : Prop := n ∈ ({2, 3, 4, 5, 7, 8, 9, 11} : Finset ℕ)

/-- The admissibility condition, with the known terms in place of `seq`. -/
abbrev P (m x : ℕ) : Prop := ∀ k, k < m + 1 → vals k < x ∧ pp (x - vals k)

noncomputable def T (m : ℕ) : Set ℕ :=
  {x : ℕ | ∀ k (_hk : k < m + 1), ∀ v : ℕ, seq k = some v → v < x ∧ IsPrimePow (x - v)}

theorem mem_T {m x : ℕ} :
    x ∈ T m ↔ ∀ k, k < m + 1 → ∀ v : ℕ, seq k = some v → v < x ∧ IsPrimePow (x - v) :=
  Iff.rfl

theorem seq_zero : seq 0 = some 1 := by
  rw [seq, Nat.strongRecOn, WellFounded.fix_eq]

theorem seq_succ_pos (m : ℕ) (h : (∀ k, k < m + 1 → (seq k).isSome) ∧ (T m).Nonempty) :
    seq (m + 1) = some (sInf (T m)) := by
  rw [seq, Nat.strongRecOn, WellFounded.fix_eq]
  exact if_pos h

theorem seq_succ_neg (m : ℕ) (h : ¬ ((∀ k, k < m + 1 → (seq k).isSome) ∧ (T m).Nonempty)) :
    seq (m + 1) = none := by
  rw [seq, Nat.strongRecOn, WellFounded.fix_eq]
  exact if_neg h

theorem get_val {k v c : ℕ} (hc : seq k = some c) (hv : seq k = some v) : v = c := by
  rw [hc] at hv
  exact (Option.some.inj hv).symm

theorem some_of_eq {k c : ℕ} (hc : seq k = some c) : (seq k).isSome := by
  simp [hc]

theorem not_pp_mod4 (n : ℕ) (h4 : n % 4 = 2) (h2 : 2 < n) : ¬ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, k, hp, hk, rfl⟩
  have h2p : 2 ∣ p ^ k := by omega
  have hp2 : p = 2 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2p)).symm
  subst hp2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases j with _ | j
  · norm_num at h2
  · have h4d : 4 ∣ 2 ^ (j + 1 + 1) := ⟨2 ^ j, by ring⟩
    omega

theorem pp_iff {n : ℕ} (hn : n ≤ 11) : pp n ↔ IsPrimePow n := by
  interval_cases n
  · exact ⟨fun h => absurd h (by decide), fun h => by have := h.two_le; omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by have := h.two_le; omega⟩
  · exact ⟨fun _ => Nat.prime_two.isPrimePow, fun _ => by decide⟩
  · exact ⟨fun _ => Nat.prime_three.isPrimePow, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩, fun _ => by decide⟩
  · exact ⟨fun _ => Nat.Prime.isPrimePow (by norm_num), fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_pp_mod4 6 (by norm_num) (by norm_num))⟩
  · exact ⟨fun _ => Nat.Prime.isPrimePow (by norm_num), fun _ => by decide⟩
  · exact ⟨fun _ => ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_pp_mod4 10 (by norm_num) (by norm_num))⟩
  · exact ⟨fun _ => Nat.Prime.isPrimePow (by norm_num), fun _ => by decide⟩

theorem pp_le {n : ℕ} (h : pp n) : n ≤ 11 := by
  unfold pp at h
  simp at h
  omega

/-- One step: with the terms up to `m` known, the next term is `vals (m + 1)`. -/
theorem step (m : ℕ) (h : ∀ k, k < m + 1 → seq k = some (vals k)) (hle : vals (m + 1) ≤ 12)
    (hmem : P m (vals (m + 1))) (hlow : ∀ y, y < vals (m + 1) → ¬ P m y) :
    ∀ k, k < m + 2 → seq k = some (vals k) := by
  have toT : ∀ x, P m x → x ∈ T m := by
    intro x hx
    rw [mem_T]
    intro k hk v hv
    have hv' := get_val (h k hk) hv
    subst hv'
    exact ⟨(hx k hk).1, (pp_iff (pp_le (hx k hk).2)).mp (hx k hk).2⟩
  have ofT : ∀ y, y ∈ T m → y < vals (m + 1) → P m y := by
    intro y hy hyx k hk
    have hyk := hy k hk _ (h k hk)
    exact ⟨hyk.1, (pp_iff (by omega)).mpr hyk.2⟩
  have hx : vals (m + 1) ∈ T m := toT _ hmem
  have hmin : sInf (T m) = vals (m + 1) :=
    le_antisymm (Nat.sInf_le hx)
      (Nat.sInf_mem ⟨_, hx⟩ |> fun hy => by
        by_contra hgt
        exact hlow _ (by omega) (ofT _ hy (by omega)))
  have hnext := seq_succ_pos m ⟨fun k hk => some_of_eq (h k hk), _, hx⟩
  rw [hmin] at hnext
  intro k hk
  rcases Nat.lt_or_ge k (m + 1) with hlt | hge
  · exact h k hlt
  · have : k = m + 1 := le_antisymm (Nat.le_of_lt_succ hk) hge
    subst this
    exact hnext

theorem terms : ∀ k, k < 6 → seq k = some (vals k) :=
  step 4
    (step 3
      (step 2
        (step 1
          (step 0 (fun k hk => by
            have : k = 0 := by omega
            subst this
            exact seq_zero) (by decide) (by decide) (by decide))
          (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

/-- There is no seventh term: for `x > 12`, one of `x - 3`, `x - 5`, `x - 8`, `x - 10` is 2 mod 4. -/
theorem T5_empty : ¬ (T 5).Nonempty := by
  rintro ⟨x, hx⟩
  rw [mem_T] at hx
  have t : ∀ k v, k < 6 → vals k = v → seq k = some v := fun k v hk hv => hv ▸ terms k hk
  have h1 := hx 1 (by decide) 3 (t 1 3 (by decide) (by decide))
  have h2 := hx 2 (by decide) 5 (t 2 5 (by decide) (by decide))
  have h3 := hx 3 (by decide) 8 (t 3 8 (by decide) (by decide))
  have h4 := hx 4 (by decide) 10 (t 4 10 (by decide) (by decide))
  have hx12 : 12 < x := (hx 5 (by decide) 12 (t 5 12 (by decide) (by decide))).1
  rcases (show (x - 3) % 4 = 2 ∨ (x - 5) % 4 = 2 ∨ (x - 8) % 4 = 2 ∨ (x - 10) % 4 = 2 by omega)
    with h | h | h | h
  · exact not_pp_mod4 _ h (by omega) h1.2
  · exact not_pp_mod4 _ h (by omega) h2.2
  · exact not_pp_mod4 _ h (by omega) h3.2
  · exact not_pp_mod4 _ h (by omega) h4.2

theorem seq_ge_six (n : ℕ) (hn : 6 ≤ n) : seq n = none := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + m := ⟨n - 6, by omega⟩
  clear hn
  induction m with
  | zero => exact seq_succ_neg 5 fun hc => T5_empty hc.2
  | succ m ih =>
    rw [← Nat.add_assoc]
    apply seq_succ_neg _
    intro hc
    have h6 := hc.1 (6 + m) (by omega)
    rw [ih] at h6
    simp at h6

theorem bound : ∀ n v : ℕ, seq n = some v → v ≤ 12 := by
  intro n v hv
  rcases Nat.lt_or_ge n 6 with hn | hn
  · have h := get_val (terms n hn) hv
    have hle : vals n ≤ 12 := by interval_cases n <;> decide
    omega
  · rw [seq_ge_six n hn] at hv
    simp at hv

end BC4A

theorem OMA.solution : type_of% @OMA.S_oeis_a073608.main := ⟨12, BC4A.bound⟩
