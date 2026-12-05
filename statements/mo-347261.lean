import Mathlib

/-!
# Greene–Kleitman chains in dominance order

Source: https://mathoverflow.net/questions/347261
Credit: @romechenko

Rows are padded with zeros. An H-step moves a box down one row, and a
V-step moves a box left one column. A cover may admit both descriptions.
The three-cover example records why testing adjacent pairs alone does
not establish the existence of a single H-then-V split.
-/

namespace OMA.S_mo_347261

abbrev Partition (n : ℕ) :=
  {r : Fin n → ℕ // Antitone r ∧ (∑ i : Fin n, r i) = n}

def rowPrefix {n : ℕ} (P : Partition n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), P.val i

def StrictlyDominates {n : ℕ} (P Q : Partition n) : Prop :=
  P ≠ Q ∧ ∀ k ≤ n, rowPrefix Q k ≤ rowPrefix P k

def Covers {n : ℕ} (P Q : Partition n) : Prop :=
  StrictlyDominates P Q ∧ ¬ ∃ R : Partition n, StrictlyDominates P R ∧ StrictlyDominates R Q

def columnLength {n : ℕ} (P : Partition n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => j.val < P.val i).card

def IsHStep {n : ℕ} (P Q : Partition n) : Prop :=
  Covers P Q ∧
  ∃ i j : Fin n, j.val = i.val + 1 ∧
    ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = i then 1 else 0) + (if a = j then 1 else 0)

def IsVStep {n : ℕ} (P Q : Partition n) : Prop :=
  Covers P Q ∧
  ∃ i j : Fin n, j.val = i.val + 1 ∧
    ∀ a : Fin n, (columnLength Q a : ℤ) =
      (columnLength P a : ℤ) + (if a = i then 1 else 0) - (if a = j then 1 else 0)

def IsHVChain {n L : ℕ} (c : Fin (L + 1) → Partition n) : Prop :=
  ∃ k : ℕ, k ≤ L ∧ ∀ i : Fin L,
    if i.val < k then IsHStep (c i.castSucc) (c i.succ)
    else IsVStep (c i.castSucc) (c i.succ)

def HasRows {n : ℕ} (P : Partition n) (xs : List ℕ) : Prop :=
  ∀ i : Fin n, P.val i = (xs[i.val]?).getD 0

/-- The chain comparison is the assertion of Lemma 3. The second conjunct
specifies the example of a V-only, doubly labeled, H-only chain. -/
theorem main :
    (∀ (n L : ℕ) (c : Fin (L + 1) → Partition n),
      (∀ i : Fin L, StrictlyDominates (c i.castSucc) (c i.succ)) →
      ∃ (K : ℕ) (d : Fin (K + 1) → Partition n),
        L ≤ K ∧ d 0 = c 0 ∧ d (Fin.last K) = c (Fin.last L) ∧ IsHVChain d) ∧
    (∃ a b c d : Partition 14,
      HasRows a [5, 4, 3, 2] ∧ HasRows b [4, 4, 4, 2] ∧
      HasRows c [4, 4, 3, 3] ∧ HasRows d [4, 4, 3, 2, 1] ∧
      IsVStep a b ∧ ¬ IsHStep a b ∧ IsHStep b c ∧ IsVStep b c ∧
      IsHStep c d ∧ ¬ IsVStep c d) := by
  sorry

end OMA.S_mo_347261
