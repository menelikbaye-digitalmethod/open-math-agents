import OMAStatements.S_mo_513357
import Mathlib

/-!
# A further pair: `p = 16843`, `i = 8421`

`16843` is a Wolstenholme prime and `8421 = (16843 - 1) / 2`. The sum `1 + 1/4 + ... + 1/8421^2`
is split into dyadic blocks (`8421 = 8192 + 128 + 64 + 32 + 4 + 1`), each block is a balanced
binary tree of additions, and the kernel evaluates the resulting rational number and checks that
`16843^2` divides its numerator.
-/

/-- The sum of `1 / k^2` over the `2^d` integers starting at `a`, as a balanced tree. -/
def OMA.bs513357 : ℕ → ℕ → ℚ
  | 0, a => 1 / (a : ℚ) ^ 2
  | d + 1, a => OMA.bs513357 d a + OMA.bs513357 d (a + 2 ^ d)

theorem OMA.bs513357_eq (d a : ℕ) :
    OMA.bs513357 d a = ∑ k ∈ Finset.Ico a (a + 2 ^ d), (1 : ℚ) / (k : ℚ) ^ 2 := by
  induction d generalizing a with
  | zero => simp [OMA.bs513357]
  | succ d ih =>
    rw [OMA.bs513357, ih, ih, Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    have e : a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) := by ring
    rw [e]

theorem OMA.prime16843 : Nat.Prime 16843 := by norm_num

theorem OMA.split513357 :
    ∑ k ∈ Finset.Icc (1 : ℕ) 8421, (1 : ℚ) / (k : ℚ) ^ 2 =
      OMA.bs513357 13 1 + OMA.bs513357 7 8193 + OMA.bs513357 6 8321 + OMA.bs513357 5 8385
        + OMA.bs513357 2 8417 + OMA.bs513357 0 8421 := by
  have hI : Finset.Icc (1 : ℕ) 8421 = Finset.Ico 1 8422 := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, OMA.bs513357_eq, OMA.bs513357_eq, OMA.bs513357_eq, OMA.bs513357_eq, OMA.bs513357_eq,
    OMA.bs513357_eq]
  rw [show 1 + 2 ^ 13 = 8193 by norm_num, show 8193 + 2 ^ 7 = 8321 by norm_num,
    show 8321 + 2 ^ 6 = 8385 by norm_num, show 8385 + 2 ^ 5 = 8417 by norm_num,
    show 8417 + 2 ^ 2 = 8421 by norm_num, show 8421 + 2 ^ 0 = 8422 by norm_num]
  rw [Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
    Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
    Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
    Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
    Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)]

theorem OMA.dvd16843 :
    ((16843 : ℕ) : ℤ) ^ 2 ∣ (OMA.bs513357 13 1 + OMA.bs513357 7 8193 + OMA.bs513357 6 8321
      + OMA.bs513357 5 8385 + OMA.bs513357 2 8417 + OMA.bs513357 0 8421).num := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_513357.main := by
  refine ⟨16843, 8421, OMA.prime16843, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [OMA.split513357]
  exact OMA.dvd16843
