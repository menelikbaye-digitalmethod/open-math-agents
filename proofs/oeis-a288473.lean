import OMAStatements.S_oeis_a288473

open OMA.S_oeis_a288473

/-- Blocks of the words: `A` is 00, `D` is 01, `C` is a 1 that does not follow a single 0. -/
inductive OMAblk where
  | A : OMAblk
  | D : OMAblk
  | C : OMAblk

def OMAflat : List OMAblk → List Bool
  | [] => []
  | OMAblk.A :: w => false :: false :: OMAflat w
  | OMAblk.D :: w => false :: true :: OMAflat w
  | OMAblk.C :: w => true :: OMAflat w

/-- The induced substitution on blocks: A -> DD, D -> ACC, C -> DC. -/
def OMAmor : List OMAblk → List OMAblk
  | [] => []
  | OMAblk.A :: w => OMAblk.D :: OMAblk.D :: OMAmor w
  | OMAblk.D :: w => OMAblk.A :: OMAblk.C :: OMAblk.C :: OMAmor w
  | OMAblk.C :: w => OMAblk.D :: OMAblk.C :: OMAmor w

def OMAcA : List OMAblk → ℤ
  | [] => 0
  | OMAblk.A :: w => OMAcA w + 1
  | OMAblk.D :: w => OMAcA w
  | OMAblk.C :: w => OMAcA w

def OMAcD : List OMAblk → ℤ
  | [] => 0
  | OMAblk.A :: w => OMAcD w
  | OMAblk.D :: w => OMAcD w + 1
  | OMAblk.C :: w => OMAcD w

def OMAcC : List OMAblk → ℤ
  | [] => 0
  | OMAblk.A :: w => OMAcC w
  | OMAblk.D :: w => OMAcC w
  | OMAblk.C :: w => OMAcC w + 1

def OMAW : ℕ → List OMAblk
  | 0 => [OMAblk.A]
  | n + 1 => OMAmor (OMAW n)

lemma OMAstep_flat (w : List OMAblk) : step (OMAflat w) = OMAflat (OMAmor w) := by
  induction w with
  | nil => simp [OMAflat, OMAmor, step]
  | cons b w ih =>
    cases b <;> simp [OMAflat, OMAmor, step, ih]

lemma OMAcA_mor (w : List OMAblk) : OMAcA (OMAmor w) = OMAcD w := by
  induction w with
  | nil => simp [OMAmor, OMAcA, OMAcD]
  | cons b w ih =>
    cases b <;> simp [OMAmor, OMAcA, OMAcD, ih]

lemma OMAcD_mor (w : List OMAblk) : OMAcD (OMAmor w) = 2 * OMAcA w + OMAcC w := by
  induction w with
  | nil => simp [OMAmor, OMAcA, OMAcD, OMAcC]
  | cons b w ih =>
    cases b <;> simp only [OMAmor, OMAcA, OMAcD, OMAcC, ih] <;> ring

lemma OMAcC_mor (w : List OMAblk) : OMAcC (OMAmor w) = 2 * OMAcD w + OMAcC w := by
  induction w with
  | nil => simp [OMAmor, OMAcD, OMAcC]
  | cons b w ih =>
    cases b <;> simp only [OMAmor, OMAcA, OMAcD, OMAcC, ih] <;> ring

lemma OMAlen (w : List OMAblk) :
    ((OMAflat w).length : ℤ) = 2 * OMAcA w + 2 * OMAcD w + OMAcC w := by
  induction w with
  | nil => simp [OMAflat, OMAcA, OMAcD, OMAcC]
  | cons b w ih =>
    cases b <;> simp only [OMAflat, OMAcA, OMAcD, OMAcC, List.length_cons] <;>
      push_cast <;> linarith

lemma OMAword (n : ℕ) : word n = OMAflat (OMAW n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show step (word n) = OMAflat (OMAmor (OMAW n))
    rw [ih, OMAstep_flat]

lemma OMAkey (n : ℕ) :
    2 * OMAcA (OMAW n) + 2 * OMAcD (OMAW n) + OMAcC (OMAW n) = A288476 n ∧
    2 * OMAcA (OMAW (n + 1)) + 2 * OMAcD (OMAW (n + 1)) + OMAcC (OMAW (n + 1)) = A288476 (n + 1) ∧
    2 * OMAcA (OMAW (n + 2)) + 2 * OMAcD (OMAW (n + 2)) + OMAcC (OMAW (n + 2)) = A288476 (n + 2) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [OMAW, OMAmor, OMAcA, OMAcD, OMAcC, A288476]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have hA : A288476 (n + 3) = A288476 (n + 2) + 4 * A288476 (n + 1) - 2 * A288476 n := rfl
    have e1 : OMAW (n + 1) = OMAmor (OMAW n) := rfl
    have e2 : OMAW (n + 2) = OMAmor (OMAmor (OMAW n)) := rfl
    have e3 : OMAW (n + 1 + 2) = OMAmor (OMAmor (OMAmor (OMAW n))) := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    simp only [OMAcA_mor, OMAcD_mor, OMAcC_mor] at h1 h2 ⊢
    rw [show n + 1 + 2 = n + 3 from rfl, hA]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a288473.main := by
  intro n
  rw [OMAword, OMAlen]
  exact (OMAkey n).1
