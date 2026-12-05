import OMAStatements.S_oeis_a328987
import Mathlib

/-!
# A328987: Barker's conjectured recurrence (and generating function) is false

The entry lists a(0), ..., a(54), and the conjectured recurrence
a(n) = a(n-1) + a(n-12) - a(n-13) agrees with all of them. It first fails at n = 61:
a(61) = 358, while a(60) + a(49) - a(48) = 353 + 290 - 283 = 360.

The statement defines "smallest missing number" as an infimum, which does not compute. Here a
small machine computes the same lists: it carries the list of terms and a pointer `k` such that
every positive integer below `k` is in the list (`Covered`), moves the pointer up to the first
number that is not in the list, and gives no answer (`none`) if the pointer did not get there.
`run_spec` proves that whenever the machine answers, its list is `terms n` of the statement.
The values are then kernel computations. Controls: the 55 listed terms (`a_listed`).
-/

namespace OMA.S_oeis_a328987

/-- Every positive integer below `k` occurs in `l`. -/
def Covered (l : List ℕ) (k : ℕ) : Prop := ∀ m, 0 < m → m < k → m ∈ l

lemma smallestMissing_eq {l : List ℕ} {k : ℕ} (hc : Covered l k) (hk : 0 < k) (hn : k ∉ l) :
    smallestMissing l = k := by
  unfold smallestMissing
  have hmem : k ∈ {m : ℕ | 0 < m ∧ m ∉ l} := ⟨hk, hn⟩
  have hle : sInf {m : ℕ | 0 < m ∧ m ∉ l} ≤ k := Nat.sInf_le hmem
  have hin : sInf {m : ℕ | 0 < m ∧ m ∉ l} ∈ {m : ℕ | 0 < m ∧ m ∉ l} := Nat.sInf_mem ⟨k, hmem⟩
  rcases Nat.lt_or_ge (sInf {m : ℕ | 0 < m ∧ m ∉ l}) k with h | h
  · exact absurd (hc _ hin.1 h) hin.2
  · exact le_antisymm hle h

/-- Move the pointer `k` up, at most `f` times, while it points at a member of `l`. -/
def adv (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if k ∈ l then adv l f (k + 1) else k

lemma adv_covered (l : List ℕ) : ∀ (f k : ℕ), Covered l k → Covered l (adv l f k)
  | 0, k, h => h
  | f + 1, k, h => by
    rw [adv]
    split_ifs with hk
    · apply adv_covered l f (k + 1)
      intro m hm hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
      · exact h m hm h1
      · exact h1 ▸ hk
    · exact h

lemma adv_ge (l : List ℕ) : ∀ (f k : ℕ), k ≤ adv l f k
  | 0, k => le_refl k
  | f + 1, k => by
    rw [adv]
    split_ifs with hk
    · exact le_trans (Nat.le_succ k) (adv_ge l f (k + 1))
    · exact le_refl k

/-- One step of the machine: from the terms up to index `n` and a pointer, the terms up to index
`n + 1` and the new pointer; `none` if a pointer did not reach a missing number. -/
def fstep (n : ℕ) (s : List ℕ × ℕ) : Option (List ℕ × ℕ) :=
  if adv s.1 8 s.2 ∈ s.1 then none
  else if adv (adv s.1 8 s.2 :: s.1) 8 (adv s.1 8 s.2) ∈ adv s.1 8 s.2 :: s.1 then none
  else some ((n + 1 + adv s.1 8 s.2 + adv (adv s.1 8 s.2 :: s.1) 8 (adv s.1 8 s.2)) ::
    adv (adv s.1 8 s.2 :: s.1) 8 (adv s.1 8 s.2) :: adv s.1 8 s.2 :: s.1,
    adv (adv s.1 8 s.2 :: s.1) 8 (adv s.1 8 s.2))

/-- The machine after `n` steps. -/
def run : ℕ → Option (List ℕ × ℕ)
  | 0 => some ([3, 2, 1], 1)
  | n + 1 => (run n).bind (fstep n)

lemma terms_succ (n : ℕ) : terms (n + 1) =
    (n + 1 + smallestMissing (terms n) + smallestMissing (smallestMissing (terms n) :: terms n)) ::
      smallestMissing (smallestMissing (terms n) :: terms n) ::
      smallestMissing (terms n) :: terms n := rfl

lemma fstep_spec (n : ℕ) (t s : List ℕ × ℕ) (hT : terms n = t.1) (hC : Covered t.1 t.2)
    (hP : 0 < t.2) (hs : fstep n t = some s) :
    terms (n + 1) = s.1 ∧ Covered s.1 s.2 ∧ 0 < s.2 := by
  unfold fstep at hs
  split_ifs at hs with h1 h2
  have hApos : 0 < adv t.1 8 t.2 := lt_of_lt_of_le hP (adv_ge _ _ _)
  have hA : smallestMissing t.1 = adv t.1 8 t.2 :=
    smallestMissing_eq (adv_covered _ _ _ hC) hApos h1
  have hcA : Covered (adv t.1 8 t.2 :: t.1) (adv t.1 8 t.2) := fun m hm hlt =>
    List.mem_cons_of_mem _ (adv_covered _ _ _ hC m hm hlt)
  have hcB := adv_covered (adv t.1 8 t.2 :: t.1) 8 (adv t.1 8 t.2) hcA
  have hBpos : 0 < adv (adv t.1 8 t.2 :: t.1) 8 (adv t.1 8 t.2) :=
    lt_of_lt_of_le hApos (adv_ge _ _ _)
  have hB : smallestMissing (adv t.1 8 t.2 :: t.1) = adv (adv t.1 8 t.2 :: t.1) 8 (adv t.1 8 t.2) :=
    smallestMissing_eq hcB hBpos h2
  have hs' := Option.some.inj hs
  subst hs'
  refine ⟨?_, ?_, hBpos⟩
  · rw [terms_succ, hT, hA, hB]
  · intro m hm hlt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcB m hm hlt))

lemma run_spec : ∀ (n : ℕ) (s : List ℕ × ℕ), run n = some s →
    terms n = s.1 ∧ Covered s.1 s.2 ∧ 0 < s.2
  | 0, s, h => by
    have h' : ([3, 2, 1], 1) = s := Option.some.inj h
    subst h'
    refine ⟨rfl, ?_, Nat.one_pos⟩
    intro m hm hlt
    exact absurd hlt (by omega)
  | n + 1, s, h => by
    rw [run] at h
    cases hr : run n with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some t =>
      rw [hr] at h
      obtain ⟨hT, hC, hP⟩ := run_spec n t hr
      exact fstep_spec n t s hT hC hP h

/-- The value C[n] the machine finds, if it answers. -/
def cval (n : ℕ) : Option ℕ := (run n).map (fun s => s.1.headD 0)

lemma a_of_cval {n v : ℕ} (h : cval n = some v) : a n = v := by
  unfold cval at h
  cases hr : run n with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some s =>
    rw [hr] at h
    have hv : s.1.headD 0 = v := Option.some.inj h
    rw [a, (run_spec n s hr).1, hv]

lemma a_48 : a 48 = 283 := a_of_cval (by decide +kernel)
lemma a_49 : a 49 = 290 := a_of_cval (by decide +kernel)
lemma a_60 : a 60 = 353 := a_of_cval (by decide +kernel)
lemma a_61 : a 61 = 358 := a_of_cval (by decide +kernel)

end OMA.S_oeis_a328987

open OMA.S_oeis_a328987 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328987.main) := by
  rintro ⟨-, h⟩
  have h61 : (a 61 : ℤ) = a 60 + a 49 - a 48 := h 61 (by norm_num)
  rw [a_61, a_60, a_49, a_48] at h61
  norm_num at h61
