import OMAStatements.S_oeis_a290642

namespace OMA.R_oeis_a290642_R1

open OMA.S_oeis_a290642

private def localCount {n : ℕ} (s : State n) : ℕ :=
  ∑ i : Fin n, (s.2 i).toNat

private theorem monotone_step {n : ℕ} {P : Program n}
    (hP : ∀ i a b, P i a b → a.2.toNat ≤ b.2.toNat)
    {s t : State n} (hstep : Step P s t) :
    s.2 = t.2 ∨ localCount s < localCount t := by
  obtain ⟨i, hi, hrest⟩ := hstep
  have hle (j : Fin n) : (s.2 j).toNat ≤ (t.2 j).toNat := by
    by_cases hj : j = i
    · subst j
      exact hP i _ _ hi
    · rw [hrest j hj]
  by_cases hne : s.2 i = t.2 i
  · left
    funext j
    by_cases hj : j = i
    · simpa [hj] using hne
    · exact hrest j hj
  · right
    apply Finset.sum_lt_sum (fun j _ => hle j)
    refine ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) ?_⟩
    intro h
    apply hne
    cases hs : s.2 i <;> cases ht : t.2 i <;> simp_all

/-- If local bits can only change from zero to one, every shortest path
uses at most twice the number of changed local bits, plus one step. -/
private theorem monotone_shortest_length {n : ℕ} {P : Program n}
    (hP : ∀ i a b, P i a b → a.2.toNat ≤ b.2.toNat)
    {k : ℕ} {s t : State n} (hmin : IsLeast {j | PathLength P j s t} k) :
    k + 2 * localCount s ≤ 2 * localCount t + 1 := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    cases k with
    | zero =>
      have h : s = t := hmin.1
      simp [h]
    | succ k =>
      obtain ⟨u, hu, hut⟩ := hmin.1
      have huMin : IsLeast {j | PathLength P j u t} k := by
        refine ⟨hut, fun j hj => ?_⟩
        have h := hmin.2 (show j + 1 ∈ {l | PathLength P l s t} from ⟨u, hu, hj⟩)
        omega
      rcases monotone_step hP hu with hloc | hcount
      · have he : localCount s = localCount u := by simp [localCount, hloc]
        have hflip : s.1 ≠ u.1 := by
          intro hg
          have hsu : s = u := Prod.ext hg hloc
          have h := hmin.2 (show PathLength P k s t from hsu ▸ hut)
          omega
        cases k with
        | zero =>
          have h : u = t := hut
          rw [h] at he
          omega
        | succ k =>
          obtain ⟨v, hv, hvt⟩ := hut
          have hvMin : IsLeast {j | PathLength P j v t} k := by
            refine ⟨hvt, fun j hj => ?_⟩
            have h := huMin.2 (show j + 1 ∈ {l | PathLength P l u t} from ⟨v, hv, hj⟩)
            omega
          rcases monotone_step hP hv with hloc' | hcount'
          · have hflip' : u.1 ≠ v.1 := by
              intro hg
              have huv : u = v := Prod.ext hg hloc'
              have h := huMin.2 (show PathLength P k u t from huv ▸ hvt)
              omega
            have cancel : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
            have hg := cancel s.1 u.1 v.1 hflip hflip'
            have hsv : s = v := Prod.ext hg (hloc.trans hloc')
            have h := hmin.2 (show PathLength P k s t from hsv ▸ hvt)
            omega
          · have h := ih k (by omega) hvMin
            omega
      · have h := ih k (by omega) huMin
        omega

private theorem monotone_diameter_bound {n : ℕ} {P : Program n}
    (hP : ∀ i a b, P i a b → a.2.toNat ≤ b.2.toNat)
    {k : ℕ} {s t : State n} (hmin : IsLeast {j | PathLength P j s t} k) :
    k ≤ 2 * n + 1 := by
  have h := monotone_shortest_length hP hmin
  have hcap : localCount t ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases t.2 i <;> decide
      _ = n := by simp
  omega

private def canRaise {n : ℕ} (P : Program n) (i : Fin n) : Prop :=
  ∃ g h : Bool, P i (g, false) (h, true)

private def canLower {n : ℕ} (P : Program n) (i : Fin n) : Prop :=
  ∃ g h : Bool, P i (g, true) (h, false)

private def invert (flag bit : Bool) : Bool :=
  if flag then !bit else bit

private theorem invert_twice (flag bit : Bool) : invert flag (invert flag bit) = bit := by
  cases flag <;> cases bit <;> rfl

private def flipInput (flag : Bool) (pair : Bool × Bool) : Bool × Bool :=
  (pair.1, invert flag pair.2)

private def flipState {n : ℕ} (f : Fin n → Bool) (s : State n) : State n :=
  (s.1, fun j => invert (f j) (s.2 j))

private def flipProgram {n : ℕ} (f : Fin n → Bool) (P : Program n) : Program n :=
  fun i a b => P i (flipInput (f i) a) (flipInput (f i) b)

private theorem flipProgram_twice {n : ℕ} (f : Fin n → Bool) (P : Program n) :
    flipProgram f (flipProgram f P) = P := by
  funext i a b
  cases a
  cases b
  simp [flipProgram, flipInput, invert_twice]

private theorem flipState_twice {n : ℕ} (f : Fin n → Bool) (s : State n) :
    flipState f (flipState f s) = s := by
  cases s
  simp [flipState, invert_twice]

private theorem flip_step {n : ℕ} (f : Fin n → Bool) {P : Program n} {s t : State n}
    (h : Step P s t) : Step (flipProgram f P) (flipState f s) (flipState f t) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simpa [flipProgram, flipState, flipInput, invert_twice] using hi
  · exact congrArg (invert (f j)) (hrest j hj)

private theorem flip_path {n k : ℕ} (f : Fin n → Bool) {P : Program n} {s t : State n}
    (h : PathLength P k s t) :
    PathLength (flipProgram f P) k (flipState f s) (flipState f t) := by
  induction k generalizing s with
  | zero =>
    have hs : s = t := h
    exact congrArg (flipState f) hs
  | succ k ih =>
    obtain ⟨u, hu, hrest⟩ := h
    exact ⟨flipState f u, flip_step f hu, ih hrest⟩

private noncomputable def pickFlip {n : ℕ} (P : Program n) (i : Fin n) : Bool := by
  classical
  exact decide (canLower P i)

private theorem flipProgram_mono {n : ℕ} {P : Program n}
    (hNoCycle : ∀ i, ¬ (canRaise P i ∧ canLower P i)) :
    ∀ i a b, flipProgram (pickFlip P) P i a b → a.2.toNat ≤ b.2.toNat := by
  intro i a b h
  obtain ⟨g, u⟩ := a
  obtain ⟨h', v⟩ := b
  cases u <;> cases v <;> simp
  by_cases hDown : canLower P i
  · have hflip : pickFlip P i = true := by simp [pickFlip, hDown]
    have hUp : canRaise P i := ⟨g, h', by simpa [flipProgram, flipInput, hflip, invert] using h⟩
    exact (hNoCycle i ⟨hUp, hDown⟩).elim
  · have hflip : pickFlip P i = false := by simp [pickFlip, hDown]
    exact (hDown ⟨g, h', by simpa [flipProgram, flipInput, hflip, invert] using h⟩).elim

private theorem directional_diameter_bound {n k : ℕ} {P : Program n} {s t : State n}
    (hNoCycle : ∀ i, ¬ (canRaise P i ∧ canLower P i))
    (hmin : IsLeast {j | PathLength P j s t} k) : k ≤ 2 * n + 1 := by
  let f := pickFlip P
  have hmin' : IsLeast
      {j | PathLength (flipProgram f P) j (flipState f s) (flipState f t)} k := by
    refine ⟨flip_path f hmin.1, fun j hj => hmin.2 ?_⟩
    have hj' := flip_path f (show PathLength (flipProgram f P) j
      (flipState f s) (flipState f t) from hj)
    change PathLength P j s t
    simpa only [flipProgram_twice, flipState_twice] using hj'
  exact monotone_diameter_bound (flipProgram_mono hNoCycle) hmin'

/-- A controller and one-way workers attain the proposed lower bound. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 3 * n ∈ AttainableLengths n

/-- It suffices to bound programs having a thread with both local directions available. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ P : Program n,
    (∃ i, canRaise P i ∧ canLower P i) →
      ∀ k : ℕ, ∀ s t : State n, IsLeast {j | PathLength P j s t} k → k ≤ 3 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290642.main := by
  intro h₁ h₂ n hn
  refine ⟨h₁ n (by omega), ?_⟩
  intro k hk
  obtain ⟨P, s, t, hm⟩ := hk
  by_cases hCycle : ∃ i, canRaise P i ∧ canLower P i
  · exact h₂ n hn P hCycle k s t hm
  · have hp := directional_diameter_bound (not_exists.mp hCycle) hm
    omega

end OMA.R_oeis_a290642_R1
