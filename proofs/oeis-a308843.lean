import OMAStatements.S_oeis_a308843

namespace OMA.A308843Calc

open Finset OMA.S_oeis_a308843

-- Bit x records whether x is squarefree, for x from 0 through 196.
def bits : ℕ := 92953363227062223790123893721574530581408595627104434580718

def marked (x : ℕ) : Bool :=
  if x ≤ 196 then bits.testBit x else decide (Squarefree x)

set_option maxRecDepth 4096 in
lemma marked_spec (x : ℕ) : marked x = true ↔ Squarefree x := by
  have ht : ∀ z : Fin 197, bits.testBit z.val = decide (Squarefree z.val) := by
    decide +kernel
  by_cases h : x ≤ 196
  · simp [marked, h, ht ⟨x, by omega⟩]
  · simp [marked, h]

def walk (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | hi + 1 => if lo ≤ hi then walk f lo hi + f hi else 0

lemma walk_spec (f : ℕ → ℕ) (lo hi : ℕ) :
    walk f lo hi = ∑ x ∈ Ico lo hi, f x := by
  induction hi with
  | zero => simp [walk]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · simp [walk, h, ih, sum_Ico_succ_top h]
    · simp [walk, h, Ico_eq_empty_of_le (show hi + 1 ≤ lo by omega)]

def kept (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  walk (fun x => if marked x then f x else 0) lo (hi + 1)

lemma kept_spec (lo hi : ℕ) (f : ℕ → ℕ) :
    kept lo hi f = ∑ x ∈ Icc lo hi, if Squarefree x then f x else 0 := by
  simp only [kept, walk_spec, marked_spec]
  rw [show Ico lo (hi + 1) = Icc lo hi by ext x; simp]

-- At each level s is the sum remaining after the smaller parts have been chosen.
def pairSum (s j : ℕ) : ℕ :=
  kept j (s / 2) fun i => if marked (s - i) then j else 0

def tripleSum (s k : ℕ) : ℕ :=
  kept k (s / 3) fun j => pairSum (s - j) j

def fourSum (s l : ℕ) : ℕ :=
  kept l (s / 4) fun k => tripleSum (s - k) k

def total (n : ℕ) : ℕ :=
  kept 1 (n / 5) fun l => fourSum (n - l) l

lemma total_spec (n : ℕ) : total n = a n := by
  unfold total fourSum tripleSum pairSum a
  simp only [kept_spec, marked_spec]
  apply sum_congr rfl
  intro l _
  by_cases hl : Squarefree l
  · simp only [hl, true_and, if_true]
    apply sum_congr rfl
    intro k _
    by_cases hk : Squarefree k
    · simp only [hk, true_and, if_true]
      apply sum_congr (by congr 1; omega)
      intro j _
      by_cases hj : Squarefree j
      · simp only [hj, true_and, if_true]
        apply sum_congr (by congr 1; omega)
        intro i _
        rw [show n - l - k - j - i = n - i - j - k - l by omega]
        by_cases hi : Squarefree i <;> simp [hi]
      · simp [hj]
    · simp [hk]
  · simp [hl]

set_option maxHeartbeats 0 in
lemma first_value : total 195 = 1703121 := by decide +kernel

set_option maxHeartbeats 0 in
lemma second_value : total 196 = 1701579 := by decide +kernel

end OMA.A308843Calc

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308843.main) := by
  intro h
  have bad := h 48 (by decide)
  change OMA.S_oeis_a308843.a 195 < OMA.S_oeis_a308843.a 196 at bad
  rw [← OMA.A308843Calc.total_spec, ← OMA.A308843Calc.total_spec,
    OMA.A308843Calc.first_value, OMA.A308843Calc.second_value] at bad
  omega
