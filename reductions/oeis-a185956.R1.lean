import OMAStatements.S_oeis_a185956

-- Reduction oeis-a185956.R1 of A185956: Fajtlowicz q-primes.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a185956_R1

open OMA.S_oeis_a185956

-- There are arbitrarily large primes with composite shift avoiding a finite list.
def H1 : Prop :=
  ∀ (B : ℕ) (Q : List ℕ), 2 ∈ Q → (∀ s ∈ Q, Nat.Prime s) →
    ∃ x : ℕ, B < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧ ∀ s ∈ Q, ¬ s ∣ x + 2

-- A prime r has a witness whose shift is not blocked by any different
-- least prime divisor of a composite shift of an earlier prime.
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 3 < r →
    ∃ x : ℕ, 7 < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧ (x + 2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y + 2).Prime →
        (y + 2).minFac ∣ x + 2 → (y + 2).minFac = r

lemma two_mem (k : ℕ) : 2 ∈ (st k).2 := by
  induction k with
  | zero => simp [st]
  | succ k ih =>
    change 2 ∈ (st k).2 ++ [((st k).1 + 2).minFac]
    exact List.mem_append_left _ ih

lemma next_spec (growth : H1) (k : ℕ) (hbound : 7 ≤ (st k).1)
    (hprimes : ∀ s ∈ (st k).2, s.Prime) :
    (st k).1 < (st (k + 1)).1 ∧ ((st (k + 1)).1).Prime ∧
      ¬ ((st (k + 1)).1 + 2).Prime ∧ ∀ s ∈ (st (k + 1)).2, ¬ s ∣ (st (k + 1)).1 + 2 := by
  let Q := (st k).2 ++ [((st k).1 + 2).minFac]
  have hQ : ∀ s ∈ Q, s.Prime := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hprimes s hs
    · rcases List.mem_singleton.mp hs with rfl
      exact Nat.minFac_prime (by omega)
  let A : Set ℕ := {x : ℕ | (st k).1 < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧
    ∀ s ∈ Q, ¬ s ∣ x + 2}
  change sInf A ∈ A
  exact Nat.sInf_mem (growth (st k).1 Q (List.mem_append_left _ (two_mem k)) hQ)

lemma state_invariant (growth : H1) (k : ℕ) :
    7 ≤ (st k).1 ∧ ((st k).1).Prime ∧ ¬ ((st k).1 + 2).Prime ∧
      ∀ s ∈ (st k).2, s.Prime := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro s hs
    have h : s = 2 := List.mem_singleton.mp hs
    subst s
    decide
  | succ k ih =>
    obtain ⟨hbound, _, _, hprimes⟩ := ih
    obtain ⟨hlt, hp, hc, _⟩ := next_spec growth k hbound hprimes
    refine ⟨hbound.trans hlt.le, hp, hc, ?_⟩
    intro s hs
    change s ∈ (st k).2 ++ [((st k).1 + 2).minFac] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hprimes s hs
    · rcases List.mem_singleton.mp hs with rfl
      exact Nat.minFac_prime (by omega)

lemma p_strictMono (growth : H1) : StrictMono (fun k : ℕ => (st k).1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨hb, _, _, hq⟩ := state_invariant growth k
  exact (next_spec growth k hb hq).1

lemma st_length (k : ℕ) : (st k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((st k).2 ++ [((st k).1 + 2).minFac]).length = k + 1 + 1
    simp [ih]

lemma q_next (k : ℕ) : q (k + 2) = ((st k).1 + 2).minFac := by
  unfold q
  rw [show k + 2 - 1 = k + 1 by omega]
  change ((st k).2 ++ [((st k).1 + 2).minFac]).getD (k + 1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [st_length]), st_length, Nat.sub_self]
  rfl

lemma mem_state {k s : ℕ} (hs : s ∈ (st k).2) :
    s = 2 ∨ ∃ j < k, s = ((st j).1 + 2).minFac := by
  induction k with
  | zero => exact Or.inl (List.mem_singleton.mp hs)
  | succ k ih =>
    change s ∈ (st k).2 ++ [((st k).1 + 2).minFac] at hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases ih hs with h | ⟨j, hj, hj'⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self k), hj'⟩
    · exact Or.inr ⟨k, Nat.lt_succ_self k, List.mem_singleton.mp hs⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185956.main := by
  intro growth witnesses r hr
  by_cases h2 : r = 2
  · subst r
    exact ⟨1, le_rfl, rfl⟩
  by_cases h3 : r = 3
  · subst r
    exact ⟨2, by decide, (q_next 0).trans (by decide +kernel)⟩
  have hr3 : 3 < r := by have := hr.two_le; omega
  obtain ⟨x, hx7, hxp, hxc, hxr, hw⟩ := witnesses r hr hr3
  by_contra! hmissing
  have hmiss (k : ℕ) : ((st k).1 + 2).minFac ≠ r := by
    intro hk
    exact hmissing (k + 2) (by omega) ((q_next k).trans hk)
  have hmono := p_strictMono growth
  have hbelow (k : ℕ) : (st k).1 < x := by
    induction k with
    | zero => exact hx7
    | succ k ih =>
      have havoid : ∀ s ∈ (st (k + 1)).2, ¬ s ∣ x + 2 := by
        intro s hs hd
        rcases mem_state hs with rfl | ⟨j, hj, rfl⟩
        · have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd
          omega
        · obtain ⟨hb, hp, hc, _⟩ := state_invariant growth j
          have hlt := (hmono.monotone (Nat.le_of_lt_succ hj)).trans_lt ih
          exact hmiss j (hw (st j).1 hb hlt hp hc hd)
      have hle : (st (k + 1)).1 ≤ x := by
        apply Nat.sInf_le
        exact ⟨ih, hxp, hxc, havoid⟩
      apply lt_of_le_of_ne hle
      intro heq
      exact hmiss (k + 1) (heq ▸ hxr)
  have hge (k : ℕ) : k ≤ (st k).1 := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (hmono (Nat.lt_succ_self k)))
  exact (not_lt_of_ge (hge x)) (hbelow x)

end OMA.R_oeis_a185956_R1
