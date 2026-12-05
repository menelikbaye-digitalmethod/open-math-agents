import OMAStatements.S_mo_356098

/-!
Disproof of `OMA.S_mo_356098.main`.

We construct the explicit recursive finite field tower `F m` of size `2 ^ (2 ^ m)` and
characteristic 2, prove that `toNat : F m → ℕ` identifies `(F m, +, *)` with bitwise XOR and
Conway's `nimMul` on `{0, ..., 2^(2^m) - 1}`, and refute `main` at `k = 13, x = 255`:
using the relative norm tower from `F 13` down to `F 3`, `g₁₃ ^ (15 * Q) = 1` where
`Q = ∏_{j=3}^{12} (2^(2^j) + 1)`, while `255 ^ (15 * Q) = 255 ^ 60 = 130 ≠ 1` in `F 3 ⊆ F 13`.
-/

namespace OMA.Mo356098Disproof

open OMA.S_mo_356098

/-! ### Part 1: Minimal excludant and fuel-invariant `nimMul` -/

private theorem mex_eq_iff (S : Finset ℕ) (v : ℕ) :
    mex S = v ↔ v ∉ S ∧ ∀ z < v, z ∈ S := by
  have hne : {m : ℕ | m ∉ S}.Nonempty := by
    refine ⟨S.sup id + 1, fun h => ?_⟩
    have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  constructor
  · rintro rfl
    refine ⟨Nat.sInf_mem hne, fun z hz => ?_⟩
    by_contra hzn
    have hle : mex S ≤ z := Nat.sInf_le hzn
    omega
  · rintro ⟨hv, hlt⟩
    have hle1 : mex S ≤ v := Nat.sInf_le hv
    have hmem : mex S ∉ S := Nat.sInf_mem hne
    have hle2 : v ≤ mex S := by
      by_contra hlt'
      exact hmem (hlt (mex S) (by omega))
    omega

private theorem nimMulAux_zero_left : ∀ f b, nimMulAux f 0 b = 0
  | 0, _ => rfl
  | f + 1, b => by
    unfold nimMulAux
    rw [mex_eq_iff]
    simp

private theorem nimMulAux_zero_right : ∀ f a, nimMulAux f a 0 = 0
  | 0, _ => rfl
  | f + 1, a => by
    unfold nimMulAux
    rw [mex_eq_iff]
    simp

private theorem nimMulAux_eq_of_le :
    ∀ s f₁ f₂ a b, a + b = s → s ≤ f₁ → s ≤ f₂ → nimMulAux f₁ a b = nimMulAux f₂ a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro f₁ f₂ a b hab hf₁ hf₂
    by_cases ha : a = 0
    · subst ha; rw [nimMulAux_zero_left, nimMulAux_zero_left]
    by_cases hb : b = 0
    · subst hb; rw [nimMulAux_zero_right, nimMulAux_zero_right]
    obtain ⟨f₁', rfl⟩ : ∃ f₁', f₁ = f₁' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    unfold nimMulAux
    congr 1
    refine Finset.image_congr fun p hp => ?_
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 := ih (p.1 + b) (by omega) f₁' f₂' p.1 b rfl (by omega) (by omega)
    have h2 := ih (a + p.2) (by omega) f₁' f₂' a p.2 rfl (by omega) (by omega)
    have h3 := ih (p.1 + p.2) (by omega) f₁' f₂' p.1 p.2 rfl (by omega) (by omega)
    rw [h1, h2, h3]

private theorem nimMul_eq_mex (a b : ℕ) :
    nimMul a b = mex ((Finset.range a ×ˢ Finset.range b).image fun p =>
      nimMul p.1 b ^^^ nimMul a p.2 ^^^ nimMul p.1 p.2) := by
  by_cases ha : a = 0
  · subst ha
    conv_lhs => unfold nimMul
    rw [nimMulAux_zero_left]
    symm
    rw [mex_eq_iff]
    simp
  by_cases hb : b = 0
  · subst hb
    conv_lhs => unfold nimMul
    rw [nimMulAux_zero_right]
    symm
    rw [mex_eq_iff]
    simp
  conv_lhs => unfold nimMul
  have hpos : a + b = (a + b - 1) + 1 := by omega
  conv_lhs => rw [hpos]
  unfold nimMulAux
  congr 1
  refine Finset.image_congr fun p hp => ?_
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have h1 := nimMulAux_eq_of_le (p.1 + b) (a + b - 1) (p.1 + b) p.1 b rfl (by omega) (le_refl _)
  have h2 := nimMulAux_eq_of_le (a + p.2) (a + b - 1) (a + p.2) a p.2 rfl (by omega) (le_refl _)
  have h3 := nimMulAux_eq_of_le (p.1 + p.2) (a + b - 1) (p.1 + p.2) p.1 p.2 rfl (by omega) (le_refl _)
  rw [h1, h2, h3]
  rfl

/-! ### Part 2: Bitwise XOR helpers -/

private theorem testBit_add_two_pow_mul (k x₀ x₁ i : ℕ) (hx₀ : x₀ < 2 ^ k) :
    (x₀ + 2 ^ k * x₁).testBit i = if i < k then x₀.testBit i else x₁.testBit (i - k) := by
  split_ifs with hik
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hik)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    obtain ⟨t, ht⟩ := heven
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hle : k ≤ i := Nat.le_of_not_lt hik
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt hx₀, zero_add]

private theorem xor_add_two_pow_mul (k x₀ x₁ y₀ y₁ : ℕ) (hx₀ : x₀ < 2 ^ k) (hy₀ : y₀ < 2 ^ k) :
    (x₀ + 2 ^ k * x₁) ^^^ (y₀ + 2 ^ k * y₁) = (x₀ ^^^ y₀) + 2 ^ k * (x₁ ^^^ y₁) := by
  have hxy₀ : x₀ ^^^ y₀ < 2 ^ k := Nat.xor_lt_two_pow hx₀ hy₀
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_add_two_pow_mul k x₀ x₁ i hx₀,
    testBit_add_two_pow_mul k y₀ y₁ i hy₀, testBit_add_two_pow_mul k (x₀ ^^^ y₀) (x₁ ^^^ y₁) i hxy₀]
  split_ifs <;> simp [Nat.testBit_xor]

private theorem xor_lt_iff_testBit_log (n d : ℕ) (hd : d ≠ 0) :
    n ^^^ d < n ↔ n.testBit (Nat.log 2 d) = true := by
  set i := Nat.log 2 d
  have hdi_le : 2 ^ i ≤ d := Nat.pow_log_le_self 2 hd
  have hdi_lt : d < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hd_eq : d = d % 2 ^ i + 2 ^ i * 1 := by
    have hq : d / 2 ^ i = 1 := by
      have h1 : 1 ≤ d / 2 ^ i := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr (by simpa using hdi_le)
      have h2 : d / 2 ^ i < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by
        simpa [Nat.pow_succ, mul_comm] using hdi_lt)
      omega
    have hmd : 2 ^ i * (d / 2 ^ i) + d % 2 ^ i = d := Nat.div_add_mod d (2 ^ i)
    rw [hq] at hmd
    omega
  set r := n % 2 ^ (i + 1)
  have hn_split : n = r + 2 ^ (i + 1) * (n / 2 ^ (i + 1)) := by
    have hmd : 2 ^ (i + 1) * (n / 2 ^ (i + 1)) + r = n := Nat.div_add_mod n (2 ^ (i + 1))
    omega
  have hd_split : d = d + 2 ^ (i + 1) * 0 := by simp
  have hmod_lt : r < 2 ^ (i + 1) := Nat.mod_lt n (Nat.two_pow_pos _)
  have hxor_hi : n ^^^ d = (r ^^^ d) + 2 ^ (i + 1) * (n / 2 ^ (i + 1)) := by
    conv_lhs => rw [hn_split, hd_split]
    rw [xor_add_two_pow_mul (i + 1) _ _ _ _ hmod_lt hdi_lt]
    simp
  have hbit : n.testBit i = decide (r / 2 ^ i = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : r / 2 ^ i = (n / 2 ^ i) % 2 := by
      simp only [r]
      rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
    rw [this]
  have hr_split : r = r % 2 ^ i + 2 ^ i * (r / 2 ^ i) := by
    have hmd : 2 ^ i * (r / 2 ^ i) + r % 2 ^ i = r := Nat.div_add_mod r (2 ^ i)
    omega
  have hr_div_lt : r / 2 ^ i < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by simpa [Nat.pow_succ, mul_comm] using hmod_lt)
  have hxor_r : r ^^^ d = (r % 2 ^ i ^^^ d % 2 ^ i) + 2 ^ i * ((r / 2 ^ i) ^^^ 1) := by
    conv_lhs => rw [hr_split, hd_eq]
    exact xor_add_two_pow_mul i _ _ _ _ (Nat.mod_lt r (Nat.two_pow_pos i))
      (Nat.mod_lt d (Nat.two_pow_pos i))
  have hlow_lt : r % 2 ^ i ^^^ d % 2 ^ i < 2 ^ i :=
    Nat.xor_lt_two_pow (Nat.mod_lt r (Nat.two_pow_pos i)) (Nat.mod_lt d (Nat.two_pow_pos i))
  have hrmod_lt : r % 2 ^ i < 2 ^ i := Nat.mod_lt r (Nat.two_pow_pos i)
  rw [hbit, decide_eq_true_eq]
  have hiff : n ^^^ d < n ↔ r ^^^ d < r := by
    rw [hxor_hi]
    conv_lhs => rhs; rw [hn_split]
    omega
  rw [hiff, hxor_r]
  rcases Nat.eq_zero_or_pos (r / 2 ^ i) with h0 | hpos
  · rw [h0] at hr_split ⊢
    simp only [mul_zero, add_zero] at hr_split
    have hx01 : (0 : ℕ) ^^^ 1 = 1 := rfl
    rw [hx01, mul_one]
    constructor <;> intro h <;> omega
  · have h1 : r / 2 ^ i = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hr_div_lt) hpos
    rw [h1] at hr_split ⊢
    simp only [mul_one] at hr_split
    have hx11 : (1 : ℕ) ^^^ 1 = 0 := rfl
    rw [hx11, mul_zero, add_zero]
    constructor <;> intro h <;> omega

private theorem xor_lt_two (A B c : ℕ) (h : c < A ^^^ B) :
    let d := A ^^^ B ^^^ c
    A ^^^ d < A ∨ B ^^^ d < B := by
  intro d
  have hd : d ≠ 0 := by
    intro h0
    have hEq : A ^^^ B = c := by
      have := congrArg (· ^^^ c) h0
      simp only [d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
      exact this
    omega
  have hAB : (A ^^^ B) ^^^ d < A ^^^ B := by
    have : (A ^^^ B) ^^^ d = c := by
      simp only [d, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this]; exact h
  have hbit := (xor_lt_iff_testBit_log (A ^^^ B) d hd).mp hAB
  rw [Nat.testBit_xor] at hbit
  cases hA : A.testBit (Nat.log 2 d)
  · right
    rw [xor_lt_iff_testBit_log B d hd]
    rw [hA, Bool.false_xor] at hbit
    exact hbit
  · left
    exact (xor_lt_iff_testBit_log A d hd).mpr hA

private theorem xor_lt_three (A B C c : ℕ) (h : c < A ^^^ B ^^^ C) :
    let d := A ^^^ B ^^^ C ^^^ c
    A ^^^ d < A ∨ B ^^^ d < B ∨ C ^^^ d < C := by
  intro d
  have hd : d ≠ 0 := by
    intro h0
    have hEq : A ^^^ B ^^^ C = c := by
      have := congrArg (· ^^^ c) h0
      simp only [d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
      simpa [Nat.xor_assoc] using this
    omega
  have hABC : (A ^^^ B ^^^ C) ^^^ d < A ^^^ B ^^^ C := by
    have : (A ^^^ B ^^^ C) ^^^ d = c := by
      simp only [d, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this]; exact h
  have hbit := (xor_lt_iff_testBit_log (A ^^^ B ^^^ C) d hd).mp hABC
  rw [Nat.testBit_xor, Nat.testBit_xor] at hbit
  cases hA : A.testBit (Nat.log 2 d)
  · cases hB : B.testBit (Nat.log 2 d)
    · right; right
      rw [xor_lt_iff_testBit_log C d hd]
      rw [hA, hB, Bool.false_xor, Bool.false_xor] at hbit
      exact hbit
    · right; left
      exact (xor_lt_iff_testBit_log B d hd).mpr hB
  · left
    exact (xor_lt_iff_testBit_log A d hd).mpr hA

/-! ### Part 3: Recursive finite field tower `F m` of size `2 ^ (2 ^ m)` -/

inductive F0 : Type
  | zero : F0
  | one : F0
  deriving DecidableEq

structure Ext (α : Type) : Type where
  lo : α
  hi : α
  deriving DecidableEq

def F : ℕ → Type
  | 0 => F0
  | m + 1 => Ext (F m)

def F.mk {m : ℕ} (a₀ a₁ : F m) : F (m + 1) := ⟨a₀, a₁⟩
def F.lo {m : ℕ} (x : F (m + 1)) : F m := Ext.lo x
def F.hi {m : ℕ} (x : F (m + 1)) : F m := Ext.hi x

private theorem F.mk_inj {m : ℕ} {a₀ a₁ b₀ b₁ : F m} :
    F.mk a₀ a₁ = F.mk b₀ b₁ ↔ a₀ = b₀ ∧ a₁ = b₁ :=
  iff_of_eq (Ext.mk.injEq a₀ a₁ b₀ b₁)

private theorem F.eq_mk {m : ℕ} (x : F (m + 1)) : x = F.mk x.lo x.hi := rfl

private theorem F.forall_succ {m : ℕ} {P : F (m + 1) → Prop}
    (h : ∀ a₀ a₁ : F m, P (F.mk a₀ a₁)) : ∀ x : F (m + 1), P x :=
  fun ⟨a₀, a₁⟩ => h a₀ a₁

instance instDecidableEqF : (m : ℕ) → DecidableEq (F m)
  | 0 => inferInstanceAs (DecidableEq F0)
  | m + 1 =>
    letI := instDecidableEqF m
    inferInstanceAs (DecidableEq (Ext (F m)))

def F.zero : (m : ℕ) → F m
  | 0 => F0.zero
  | m + 1 => F.mk (F.zero m) (F.zero m)

def F.one : (m : ℕ) → F m
  | 0 => F0.one
  | m + 1 => F.mk (F.one m) (F.zero m)

def F.H : (m : ℕ) → F m
  | 0 => F0.one
  | m + 1 => F.mk (F.zero m) (F.H m)

def F.add : {m : ℕ} → F m → F m → F m
  | 0, F0.zero, y => y
  | 0, F0.one, F0.zero => F0.one
  | 0, F0.one, F0.one => F0.zero
  | _ + 1, ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ => F.mk (F.add a₀ b₀) (F.add a₁ b₁)

def F.mul : {m : ℕ} → F m → F m → F m
  | 0, F0.one, F0.one => F0.one
  | 0, _, _ => F0.zero
  | m + 1, ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ =>
    F.mk (F.add (F.mul a₀ b₀) (F.mul (F.mul a₁ b₁) (F.H m)))
      (F.add (F.add (F.mul a₀ b₁) (F.mul a₁ b₀)) (F.mul a₁ b₁))

def F.nsmul {m : ℕ} : ℕ → F m → F m
  | 0, _ => F.zero m
  | n + 1, x => F.add (F.nsmul n x) x

def F.zsmul {m : ℕ} : ℤ → F m → F m
  | Int.ofNat n, x => F.nsmul n x
  | Int.negSucc n, x => F.nsmul (n + 1) x

def F.npow {m : ℕ} : ℕ → F m → F m
  | 0, _ => F.one m
  | n + 1, x => F.mul (F.npow n x) x

private theorem F.add_self_raw : ∀ {m : ℕ} (x : F m), F.add x x = F.zero m
  | 0, F0.zero => rfl
  | 0, F0.one => rfl
  | m + 1, x => by
    change F.mk (F.add x.lo x.lo) (F.add x.hi x.hi) = F.mk (F.zero m) (F.zero m)
    rw [F.mk_inj]
    exact ⟨F.add_self_raw x.lo, F.add_self_raw x.hi⟩

private structure F.RingLaws (m : ℕ) : Prop where
  add_assoc : ∀ a b c : F m, F.add (F.add a b) c = F.add a (F.add b c)
  zero_add : ∀ a : F m, F.add (F.zero m) a = a
  add_zero : ∀ a : F m, F.add a (F.zero m) = a
  add_comm : ∀ a b : F m, F.add a b = F.add b a
  left_distrib : ∀ a b c : F m, F.mul a (F.add b c) = F.add (F.mul a b) (F.mul a c)
  right_distrib : ∀ a b c : F m, F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
  zero_mul : ∀ a : F m, F.mul (F.zero m) a = F.zero m
  mul_zero : ∀ a : F m, F.mul a (F.zero m) = F.zero m
  mul_assoc : ∀ a b c : F m, F.mul (F.mul a b) c = F.mul a (F.mul b c)
  one_mul : ∀ a : F m, F.mul (F.one m) a = a
  mul_one : ∀ a : F m, F.mul a (F.one m) = a
  mul_comm : ∀ a b : F m, F.mul a b = F.mul b a

private def F.mkCommRing (m : ℕ) (h : F.RingLaws m) : CommRing (F m) where
  zero := F.zero m
  one := F.one m
  add := F.add
  mul := F.mul
  neg := id
  sub := F.add
  add_assoc := h.add_assoc
  zero_add := h.zero_add
  add_zero := h.add_zero
  nsmul := F.nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := F.zsmul
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := F.add_self_raw
  add_comm := h.add_comm
  left_distrib := h.left_distrib
  right_distrib := h.right_distrib
  zero_mul := h.zero_mul
  mul_zero := h.mul_zero
  mul_assoc := h.mul_assoc
  one_mul := h.one_mul
  mul_one := h.mul_one
  npow := F.npow
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  mul_comm := h.mul_comm
  sub_eq_add_neg := fun _ _ => rfl

private theorem F.ringLaws : ∀ m : ℕ, F.RingLaws m
  | 0 =>
    { add_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
      zero_add := by rintro ⟨⟩ <;> rfl
      add_zero := by rintro ⟨⟩ <;> rfl
      add_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl
      left_distrib := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
      right_distrib := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
      zero_mul := by rintro ⟨⟩ <;> rfl
      mul_zero := by rintro ⟨⟩ <;> rfl
      mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
      one_mul := by rintro ⟨⟩ <;> rfl
      mul_one := by rintro ⟨⟩ <;> rfl
      mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
  | m + 1 =>
    letI : CommRing (F m) := F.mkCommRing m (F.ringLaws m)
    { add_assoc := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => F.forall_succ fun c₀ c₁ => by
        show F.mk (a₀ + b₀ + c₀) (a₁ + b₁ + c₁) = F.mk (a₀ + (b₀ + c₀)) (a₁ + (b₁ + c₁))
        rw [F.mk_inj]; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
      zero_add := F.forall_succ fun a₀ a₁ => by
        show F.mk (0 + a₀) (0 + a₁) = F.mk a₀ a₁
        rw [F.mk_inj]; exact ⟨zero_add _, zero_add _⟩
      add_zero := F.forall_succ fun a₀ a₁ => by
        show F.mk (a₀ + 0) (a₁ + 0) = F.mk a₀ a₁
        rw [F.mk_inj]; exact ⟨add_zero _, add_zero _⟩
      add_comm := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => by
        show F.mk (a₀ + b₀) (a₁ + b₁) = F.mk (b₀ + a₀) (b₁ + a₁)
        rw [F.mk_inj]; exact ⟨add_comm _ _, add_comm _ _⟩
      left_distrib := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => F.forall_succ fun c₀ c₁ => by
        show F.mk (a₀ * (b₀ + c₀) + a₁ * (b₁ + c₁) * F.H m) (a₀ * (b₁ + c₁) + a₁ * (b₀ + c₀) + a₁ * (b₁ + c₁)) =
          F.mk ((a₀ * b₀ + a₁ * b₁ * F.H m) + (a₀ * c₀ + a₁ * c₁ * F.H m))
            ((a₀ * b₁ + a₁ * b₀ + a₁ * b₁) + (a₀ * c₁ + a₁ * c₀ + a₁ * c₁))
        rw [F.mk_inj]; constructor <;> ring
      right_distrib := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => F.forall_succ fun c₀ c₁ => by
        show F.mk ((a₀ + b₀) * c₀ + (a₁ + b₁) * c₁ * F.H m) ((a₀ + b₀) * c₁ + (a₁ + b₁) * c₀ + (a₁ + b₁) * c₁) =
          F.mk ((a₀ * c₀ + a₁ * c₁ * F.H m) + (b₀ * c₀ + b₁ * c₁ * F.H m))
            ((a₀ * c₁ + a₁ * c₀ + a₁ * c₁) + (b₀ * c₁ + b₁ * c₀ + b₁ * c₁))
        rw [F.mk_inj]; constructor <;> ring
      zero_mul := F.forall_succ fun a₀ a₁ => by
        show F.mk (0 * a₀ + 0 * a₁ * F.H m) (0 * a₁ + 0 * a₀ + 0 * a₁) = F.mk 0 0
        rw [F.mk_inj]; constructor <;> ring
      mul_zero := F.forall_succ fun a₀ a₁ => by
        show F.mk (a₀ * 0 + a₁ * 0 * F.H m) (a₀ * 0 + a₁ * 0 + a₁ * 0) = F.mk 0 0
        rw [F.mk_inj]; constructor <;> ring
      mul_assoc := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => F.forall_succ fun c₀ c₁ => by
        show F.mk ((a₀ * b₀ + a₁ * b₁ * F.H m) * c₀ + (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) * c₁ * F.H m)
            ((a₀ * b₀ + a₁ * b₁ * F.H m) * c₁ + (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) * c₀ + (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) * c₁) =
          F.mk (a₀ * (b₀ * c₀ + b₁ * c₁ * F.H m) + a₁ * (b₀ * c₁ + b₁ * c₀ + b₁ * c₁) * F.H m)
            (a₀ * (b₀ * c₁ + b₁ * c₀ + b₁ * c₁) + a₁ * (b₀ * c₀ + b₁ * c₁ * F.H m) + a₁ * (b₀ * c₁ + b₁ * c₀ + b₁ * c₁))
        rw [F.mk_inj]; constructor <;> ring
      one_mul := F.forall_succ fun a₀ a₁ => by
        show F.mk (1 * a₀ + 0 * a₁ * F.H m) (1 * a₁ + 0 * a₀ + 0 * a₁) = F.mk a₀ a₁
        rw [F.mk_inj]; constructor <;> ring
      mul_one := F.forall_succ fun a₀ a₁ => by
        show F.mk (a₀ * 1 + a₁ * 0 * F.H m) (a₀ * 0 + a₁ * 1 + a₁ * 0) = F.mk a₀ a₁
        rw [F.mk_inj]; constructor <;> ring
      mul_comm := F.forall_succ fun a₀ a₁ => F.forall_succ fun b₀ b₁ => by
        show F.mk (a₀ * b₀ + a₁ * b₁ * F.H m) (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) =
          F.mk (b₀ * a₀ + b₁ * a₁ * F.H m) (b₀ * a₁ + b₁ * a₀ + b₁ * a₁)
        rw [F.mk_inj]; constructor <;> ring }

instance instCommRingF (m : ℕ) : CommRing (F m) := F.mkCommRing m (F.ringLaws m)

@[simp] private theorem F.zero_succ (m : ℕ) : (0 : F (m + 1)) = F.mk 0 0 := rfl
@[simp] private theorem F.one_succ (m : ℕ) : (1 : F (m + 1)) = F.mk 1 0 := rfl
@[simp] private theorem F.H_succ (m : ℕ) : F.H (m + 1) = F.mk 0 (F.H m) := rfl
@[simp] private theorem F.add_mk {m : ℕ} (a₀ a₁ b₀ b₁ : F m) :
    F.mk a₀ a₁ + F.mk b₀ b₁ = F.mk (a₀ + b₀) (a₁ + b₁) := rfl
@[simp] private theorem F.mul_mk {m : ℕ} (a₀ a₁ b₀ b₁ : F m) :
    F.mk a₀ a₁ * F.mk b₀ b₁ = F.mk (a₀ * b₀ + a₁ * b₁ * F.H m) (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) := rfl
@[simp] private theorem F.neg_eq {m : ℕ} (x : F m) : -x = x := rfl
@[simp] private theorem F.sub_eq {m : ℕ} (x y : F m) : x - y = x + y := rfl

private theorem F.add_self {m : ℕ} (x : F m) : x + x = 0 := F.add_self_raw x

private theorem F.zero_ne_one : ∀ {m : ℕ}, (0 : F m) ≠ 1
  | 0 => by decide
  | m + 1 => fun h => F.zero_ne_one (congrArg F.lo h)

private theorem F.add_cancel_right {m : ℕ} (x y : F m) : x + y + y = x := by
  rw [add_assoc, F.add_self, add_zero]

private theorem F.add_eq_zero_iff {m : ℕ} (x y : F m) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [F.add_cancel_right] using this
  · rintro rfl
    exact F.add_self x

private theorem F.add_sq {m : ℕ} (x y : F m) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h1 : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h1, F.add_self, add_zero]

private theorem F.add_pow_two_pow {m : ℕ} (x y : F m) :
    ∀ n : ℕ, (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, pow_mul, pow_mul, pow_mul, F.add_pow_two_pow x y n, F.add_sq]

def F.Tr : {m : ℕ} → F m → F0
  | 0, x => x
  | _ + 1, x => F.Tr x.hi

@[simp] private theorem F.Tr_mk {m : ℕ} (a₀ a₁ : F m) : F.Tr (F.mk a₀ a₁) = F.Tr a₁ := rfl

private theorem F.Tr_H : ∀ (m : ℕ), F.Tr (F.H m) = F0.one
  | 0 => rfl
  | m + 1 => F.Tr_H m

private theorem F.Tr_sq_add : ∀ {m : ℕ} (x : F m), F.Tr (x ^ 2 + x) = F0.zero
  | 0, F0.zero => rfl
  | 0, F0.one => rfl
  | m + 1, x => by
    rw [F.eq_mk x]
    set a₀ := x.lo
    set a₁ := x.hi
    have hsq : F.mk a₀ a₁ ^ 2 = F.mk (a₀ ^ 2 + a₁ ^ 2 * F.H m) (a₁ ^ 2) := by
      rw [sq, F.mul_mk, F.mk_inj]
      refine ⟨by ring, ?_⟩
      have hcomm : a₀ * a₁ + a₁ * a₀ = 0 := by rw [mul_comm a₁ a₀, F.add_self]
      rw [hcomm, zero_add, sq]
    rw [hsq, F.add_mk, F.Tr_mk]
    exact F.Tr_sq_add a₁

def F.inv : {m : ℕ} → F m → F m
  | 0, x => x
  | m + 1, x =>
    let a₀ := x.lo
    let a₁ := x.hi
    let d := a₀ * a₀ + a₀ * a₁ + a₁ * a₁ * F.H m
    F.mk ((a₀ + a₁) * F.inv d) (a₁ * F.inv d)

private theorem F.mul_inv_cancel : ∀ {m : ℕ} (x : F m), x ≠ 0 → x * F.inv x = 1
  | 0, F0.zero, h => absurd rfl h
  | 0, F0.one, _ => rfl
  | m + 1, x, hx => by
    rw [F.eq_mk x] at hx ⊢
    set a₀ := x.lo
    set a₁ := x.hi
    set d : F m := a₀ * a₀ + a₀ * a₁ + a₁ * a₁ * F.H m
    have hd : d ≠ 0 := by
      intro hd0
      by_cases ha₁ : a₁ = 0
      · have ha₀ : a₀ ≠ 0 := fun h0 => hx (by rw [h0, ha₁]; rfl)
        have hsq0 : a₀ * a₀ = 0 := by simpa [d, ha₁] using hd0
        have h1 : a₀ * (a₀ * F.inv a₀) = 0 := by rw [← mul_assoc, hsq0, zero_mul]
        rw [F.mul_inv_cancel a₀ ha₀, mul_one] at h1
        exact ha₀ h1
      · set u : F m := a₀ * F.inv a₁
        have hinv := F.mul_inv_cancel a₁ ha₁
        have hu : u ^ 2 + u = F.H m := by
          have hmul : d * (F.inv a₁ * F.inv a₁) = 0 := by rw [hd0, zero_mul]
          have hcalc : d * (F.inv a₁ * F.inv a₁) = u ^ 2 + u + F.H m := by
            have h1 : a₁ * a₁ * (F.inv a₁ * F.inv a₁) = 1 := by
              calc a₁ * a₁ * (F.inv a₁ * F.inv a₁)
                  = (a₁ * F.inv a₁) * (a₁ * F.inv a₁) := by ring
                _ = 1 * 1 := by rw [hinv]
                _ = 1 := mul_one 1
            calc d * (F.inv a₁ * F.inv a₁)
                = (a₀ * F.inv a₁) ^ 2 + (a₀ * F.inv a₁) * (a₁ * F.inv a₁) +
                    (a₁ * a₁ * (F.inv a₁ * F.inv a₁)) * F.H m := by simp only [d]; ring
              _ = u ^ 2 + u * 1 + 1 * F.H m := by rw [hinv, h1]
              _ = u ^ 2 + u + F.H m := by ring
          rw [hcalc] at hmul
          exact (F.add_eq_zero_iff (u ^ 2 + u) (F.H m)).mp hmul
        have htr := congrArg F.Tr hu
        rw [F.Tr_sq_add, F.Tr_H] at htr
        exact F0.noConfusion htr
    have hdinv : d * F.inv d = 1 := F.mul_inv_cancel d hd
    change F.mk a₀ a₁ * F.mk ((a₀ + a₁) * F.inv d) (a₁ * F.inv d) = F.mk 1 0
    rw [F.mul_mk, F.mk_inj]
    constructor
    · calc a₀ * ((a₀ + a₁) * F.inv d) + a₁ * (a₁ * F.inv d) * F.H m
          = d * F.inv d := by simp only [d]; ring
        _ = 1 := hdinv
    · have h0 : a₀ * a₁ + a₁ * a₀ = 0 := by rw [mul_comm a₁ a₀, F.add_self]
      have h1 : a₁ * a₁ + a₁ * a₁ = 0 := F.add_self _
      calc a₀ * (a₁ * F.inv d) + a₁ * ((a₀ + a₁) * F.inv d) + a₁ * (a₁ * F.inv d)
          = ((a₀ * a₁ + a₁ * a₀) + (a₁ * a₁ + a₁ * a₁)) * F.inv d := by ring
        _ = (0 + 0) * F.inv d := by rw [h0, h1]
        _ = 0 := by simp

private theorem F.mul_eq_zero {m : ℕ} {x y : F m} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have := congrArg (F.inv x * ·) h
    rw [mul_zero, ← mul_assoc, mul_comm (F.inv x) x, F.mul_inv_cancel x hx, one_mul] at this
    exact this

/-! ### Part 4: Bijection `toNat : F m ≃ Fin (2 ^ (2 ^ m))` and trace/Artin-Schreier image -/

def F.toNat : {m : ℕ} → F m → ℕ
  | 0, F0.zero => 0
  | 0, F0.one => 1
  | m + 1, x => F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi

@[simp] private theorem F.toNat_mk {m : ℕ} (a₀ a₁ : F m) :
    F.toNat (F.mk a₀ a₁) = F.toNat a₀ + 2 ^ (2 ^ m) * F.toNat a₁ := rfl

def F.ofNat : (m : ℕ) → ℕ → F m
  | 0, n => if n % 2 = 0 then F0.zero else F0.one
  | m + 1, n => F.mk (F.ofNat m (n % 2 ^ (2 ^ m))) (F.ofNat m (n / 2 ^ (2 ^ m)))

private theorem F.toNat_lt : ∀ {m : ℕ} (x : F m), F.toNat x < 2 ^ (2 ^ m)
  | 0, F0.zero => by decide
  | 0, F0.one => by decide
  | m + 1, x => by
    rw [F.eq_mk x, F.toNat_mk]
    have h0 := F.toNat_lt x.lo
    have h1 := F.toNat_lt x.hi
    have hpow : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [Nat.pow_succ, mul_two, Nat.pow_add]
    rw [hpow]
    have h1' : F.toNat x.hi + 1 ≤ 2 ^ (2 ^ m) := h1
    calc F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi
        < 2 ^ (2 ^ m) + 2 ^ (2 ^ m) * F.toNat x.hi := Nat.add_lt_add_right h0 _
      _ = 2 ^ (2 ^ m) * (F.toNat x.hi + 1) := by ring
      _ ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := Nat.mul_le_mul_left _ h1'

private theorem F.ofNat_toNat : ∀ {m : ℕ} (x : F m), F.ofNat m (F.toNat x) = x
  | 0, F0.zero => rfl
  | 0, F0.one => rfl
  | m + 1, x => by
    rw [F.eq_mk x]
    have h0 := F.toNat_lt x.lo
    have hmod : (F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi) % 2 ^ (2 ^ m) = F.toNat x.lo := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi) / 2 ^ (2 ^ m) = F.toNat x.hi := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, zero_add]
    simp only [F.toNat_mk, F.ofNat, hmod, hdiv, F.ofNat_toNat]

private theorem F.toNat_ofNat : ∀ (m n : ℕ), n < 2 ^ (2 ^ m) → F.toNat (F.ofNat m n) = n
  | 0, n, hn => by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | m + 1, n, hn => by
    have hpow : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [Nat.pow_succ, mul_two, Nat.pow_add]
    have hmod : n % 2 ^ (2 ^ m) < 2 ^ (2 ^ m) := Nat.mod_lt n (Nat.two_pow_pos _)
    have hdiv : n / 2 ^ (2 ^ m) < 2 ^ (2 ^ m) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hpow]; exact hn)
    simp only [F.ofNat, F.toNat_mk, F.toNat_ofNat m _ hmod, F.toNat_ofNat m _ hdiv]
    exact Nat.mod_add_div n (2 ^ (2 ^ m))

private theorem F.toNat_injective {m : ℕ} : Function.Injective (F.toNat (m := m)) := by
  intro x y h
  have := congrArg (F.ofNat m) h
  simpa [F.ofNat_toNat] using this

private def F.equivFin (m : ℕ) : F m ≃ Fin (2 ^ (2 ^ m)) where
  toFun x := ⟨F.toNat x, F.toNat_lt x⟩
  invFun i := F.ofNat m i.val
  left_inv x := F.ofNat_toNat x
  right_inv i := Fin.ext (F.toNat_ofNat m i.val i.isLt)

instance instFintypeF (m : ℕ) : Fintype (F m) :=
  Fintype.ofEquiv (Fin (2 ^ (2 ^ m))) (F.equivFin m).symm

private theorem F.card_eq (m : ℕ) : Fintype.card (F m) = 2 ^ (2 ^ m) := by
  rw [Fintype.card_congr (F.equivFin m), Fintype.card_fin]

private theorem F.toNat_zero : ∀ {m : ℕ}, F.toNat (0 : F m) = 0
  | 0 => rfl
  | m + 1 => by simp [F.zero_succ, F.toNat_mk, F.toNat_zero]

private theorem F.toNat_one : ∀ {m : ℕ}, F.toNat (1 : F m) = 1
  | 0 => rfl
  | m + 1 => by simp [F.one_succ, F.toNat_mk, F.toNat_one, F.toNat_zero]

private theorem F.toNat_add : ∀ {m : ℕ} (x y : F m), F.toNat (x + y) = F.toNat x ^^^ F.toNat y
  | 0, F0.zero, F0.zero => rfl
  | 0, F0.zero, F0.one => rfl
  | 0, F0.one, F0.zero => rfl
  | 0, F0.one, F0.one => rfl
  | m + 1, x, y => by
    rw [F.eq_mk x, F.eq_mk y, F.add_mk, F.toNat_mk, F.toNat_mk, F.toNat_mk, F.toNat_add, F.toNat_add]
    exact (xor_add_two_pow_mul (2 ^ m) _ _ _ _ (F.toNat_lt x.lo) (F.toNat_lt y.lo)).symm

private theorem F.toNat_H : ∀ (m : ℕ), F.toNat (F.H m) = 2 ^ (2 ^ m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [F.H_succ, F.toNat_mk, F.toNat_zero, zero_add, F.toNat_H m, ← Nat.pow_add]
    congr 1
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private theorem F.Tr_eq_zero_iff : ∀ {m : ℕ} (x : F m), F.Tr x = F0.zero ↔ F.toNat x < 2 ^ (2 ^ m - 1)
  | 0, F0.zero => by decide
  | 0, F0.one => by decide
  | m + 1, x => by
    rw [F.eq_mk x, F.Tr_mk, F.toNat_mk, F.Tr_eq_zero_iff x.hi]
    have hpow : 2 ^ (2 ^ (m + 1) - 1) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m - 1) := by
      rw [← Nat.pow_add]
      congr 1
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    have ha₀ := F.toNat_lt x.lo
    constructor
    · intro h1
      calc F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi
          < 2 ^ (2 ^ m) + 2 ^ (2 ^ m) * F.toNat x.hi := Nat.add_lt_add_right ha₀ _
        _ = 2 ^ (2 ^ m) * (F.toNat x.hi + 1) := by ring
        _ ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m - 1) := Nat.mul_le_mul_left _ h1
    · intro hlt
      by_contra hge
      have h1 : 2 ^ (2 ^ m - 1) ≤ F.toNat x.hi := Nat.le_of_not_lt hge
      have h2 : 2 ^ (2 ^ m) * 2 ^ (2 ^ m - 1) ≤ F.toNat x.lo + 2 ^ (2 ^ m) * F.toNat x.hi :=
        le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_left _ _)
      omega

private theorem F.exists_sq {m : ℕ} (y : F m) : ∃ u : F m, u ^ 2 = y := by
  have hinj : Function.Injective (fun u : F m => u ^ 2) := by
    intro u v h
    dsimp only at h
    have h0 : (u + v) ^ 2 = 0 := by rw [F.add_sq, h, F.add_self]
    rw [sq] at h0
    rcases F.mul_eq_zero h0 with h1 | h1 <;> exact (F.add_eq_zero_iff u v).mp h1
  exact Finite.surjective_of_injective hinj y

private theorem F.exists_sq_add_of_lt_H {m : ℕ} (z : F m) (hz : F.toNat z < F.toNat (F.H m)) :
    ∃ u : F m, u ^ 2 + u = z := by
  set φ : F m → F m := fun u => u ^ 2 + u
  set K : Finset (F m) := Finset.univ.filter (fun w => F.Tr w = F0.zero)
  have hsub : Finset.univ.image φ ⊆ K := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.Tr_sq_add u⟩
  have hK_eq : K = (Finset.range (2 ^ (2 ^ m - 1))).image (F.ofNat m) := by
    ext w
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, F.Tr_eq_zero_iff,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      exact ⟨F.toNat w, hlt, F.ofNat_toNat w⟩
    · rintro ⟨n, hn, rfl⟩
      have hle : 2 ^ (2 ^ m - 1) ≤ 2 ^ (2 ^ m) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      rw [F.toNat_ofNat m n (lt_of_lt_of_le hn hle)]
      exact hn
  have hK_card : K.card = 2 ^ (2 ^ m - 1) := by
    rw [hK_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have hle : 2 ^ (2 ^ m - 1) ≤ 2 ^ (2 ^ m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have := congrArg F.toNat hab
    rw [F.toNat_ofNat m a (lt_of_lt_of_le ha hle), F.toNat_ofNat m b (lt_of_lt_of_le hb hle)] at this
    exact this
  have hfiber : ∀ y ∈ Finset.univ.image φ, (Finset.univ.filter (fun u => φ u = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u₀, _, rfl⟩
    have hset : Finset.univ.filter (fun u => φ u = φ u₀) = {u₀, u₀ + 1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hu
        have h0 : (u + u₀) * (u + u₀ + 1) = 0 := by
          have h1 : (u + u₀) * (u + u₀ + 1) = (u ^ 2 + u) + (u₀ ^ 2 + u₀) := by
            calc (u + u₀) * (u + u₀ + 1)
                = (u + u₀) ^ 2 + (u + u₀) := by ring
              _ = u ^ 2 + u₀ ^ 2 + (u + u₀) := by rw [F.add_sq]
              _ = (u ^ 2 + u) + (u₀ ^ 2 + u₀) := by ring
          rw [h1]
          exact (F.add_eq_zero_iff (φ u) (φ u₀)).mpr hu
        rcases F.mul_eq_zero h0 with h1 | h2
        · left; exact (F.add_eq_zero_iff u u₀).mp h1
        · right
          have h3 := congrArg (· + (u₀ + 1)) h2
          rw [zero_add] at h3
          calc u = u + (u₀ + 1) + (u₀ + 1) := (F.add_cancel_right u (u₀ + 1)).symm
            _ = (u + u₀ + 1) + (u₀ + 1) := by ring
            _ = u₀ + 1 := h3
      · rintro (rfl | rfl)
        · rfl
        · simp only [φ]
          rw [F.add_sq, one_pow]
          calc u₀ ^ 2 + 1 + (u₀ + 1)
              = (u₀ ^ 2 + u₀) + (1 + 1) := by ring
            _ = u₀ ^ 2 + u₀ + 0 := by rw [F.add_self]
            _ = u₀ ^ 2 + u₀ := add_zero _
    rw [hset, Finset.card_pair]
    intro heq
    have h1 := congrArg (u₀ + ·) heq
    rw [F.add_self, ← add_assoc, F.add_self, zero_add] at h1
    exact F.zero_ne_one h1
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
    (t := Finset.univ.image φ) (fun x hx => Finset.mem_image_of_mem φ hx)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ, F.card_eq] at hsum
  have hpow2 : 2 ^ (2 ^ m) = 2 ^ (2 ^ m - 1) * 2 := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
  have him_card : (Finset.univ.image φ).card = K.card := by
    rw [hK_card]
    omega
  have him_eq : Finset.univ.image φ = K :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq him_card.symm)
  have hzK : z ∈ K := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (F.Tr_eq_zero_iff z).mpr ?_⟩
    rw [← F.toNat_H]
    exact hz
  rw [← him_eq] at hzK
  rcases Finset.mem_image.mp hzK with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

/-! ### Part 5: Bridge to `nimMul` (`F.toNat (x * y) = nimMul (F.toNat x) (F.toNat y)`) -/

private theorem F.toNat_lt_mk_iff {m : ℕ} (a₀ a₁ b₀ b₁ : F m) :
    F.toNat (F.mk a₀ a₁) < F.toNat (F.mk b₀ b₁) ↔
      F.toNat a₁ < F.toNat b₁ ∨ (a₁ = b₁ ∧ F.toNat a₀ < F.toNat b₀) := by
  simp only [F.toNat_mk]
  have ha₀ := F.toNat_lt a₀
  have hb₀ := F.toNat_lt b₀
  constructor
  · intro h
    by_cases h1 : F.toNat a₁ < F.toNat b₁
    · exact Or.inl h1
    · right
      have hge : F.toNat b₁ ≤ F.toNat a₁ := Nat.le_of_not_lt h1
      have heq_nat : F.toNat a₁ = F.toNat b₁ := by
        by_contra hne
        have hgt : F.toNat b₁ + 1 ≤ F.toNat a₁ := by omega
        have hmul : 2 ^ (2 ^ m) * (F.toNat b₁ + 1) ≤ 2 ^ (2 ^ m) * F.toNat a₁ :=
          Nat.mul_le_mul_left _ hgt
        have : F.toNat b₀ + 2 ^ (2 ^ m) * F.toNat b₁ < 2 ^ (2 ^ m) * (F.toNat b₁ + 1) := by
          calc F.toNat b₀ + 2 ^ (2 ^ m) * F.toNat b₁
              < 2 ^ (2 ^ m) + 2 ^ (2 ^ m) * F.toNat b₁ := Nat.add_lt_add_right hb₀ _
            _ = 2 ^ (2 ^ m) * (F.toNat b₁ + 1) := by ring
        omega
      refine ⟨F.toNat_injective heq_nat, ?_⟩
      rw [heq_nat] at h
      omega
  · rintro (h1 | ⟨rfl, h0⟩)
    · have hle : F.toNat a₁ + 1 ≤ F.toNat b₁ := h1
      have hmul : 2 ^ (2 ^ m) * (F.toNat a₁ + 1) ≤ 2 ^ (2 ^ m) * F.toNat b₁ :=
        Nat.mul_le_mul_left _ hle
      calc F.toNat a₀ + 2 ^ (2 ^ m) * F.toNat a₁
          < 2 ^ (2 ^ m) + 2 ^ (2 ^ m) * F.toNat a₁ := Nat.add_lt_add_right ha₀ _
        _ = 2 ^ (2 ^ m) * (F.toNat a₁ + 1) := by ring
        _ ≤ 2 ^ (2 ^ m) * F.toNat b₁ := hmul
        _ ≤ F.toNat b₀ + 2 ^ (2 ^ m) * F.toNat b₁ := Nat.le_add_left _ _
    · omega

private theorem F.exists_factor_of_lt_mul {m : ℕ}
    (ihm : ∀ u v : F m, F.toNat (u * v) = nimMul (F.toNat u) (F.toNat v))
    (u v d : F m) (hlt : F.toNat (u * v + d) < F.toNat (u * v)) :
    ∃ u' v' : F m, F.toNat u' < F.toNat u ∧ F.toNat v' < F.toNat v ∧
      (u + u') * (v + v') = d := by
  have hlt' : F.toNat (u * v + d) < nimMul (F.toNat u) (F.toNat v) := by
    rw [← ihm u v]; exact hlt
  rw [nimMul_eq_mex] at hlt'
  have hmem := ((mex_eq_iff _ _).mp rfl).2 (F.toNat (u * v + d)) hlt'
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  set u' : F m := F.ofNat m p.1
  set v' : F m := F.ofNat m p.2
  have hu' : F.toNat u' = p.1 := F.toNat_ofNat m p.1 (lt_trans hp.1 (F.toNat_lt u))
  have hv' : F.toNat v' = p.2 := F.toNat_ofNat m p.2 (lt_trans hp.2 (F.toNat_lt v))
  refine ⟨u', v', by omega, by omega, ?_⟩
  rw [← hu', ← hv', ← ihm u' v, ← ihm u v', ← ihm u' v', ← F.toNat_add, ← F.toNat_add] at hpeq
  have heq : u' * v + u * v' + u' * v' = u * v + d := F.toNat_injective hpeq
  have hcalc : (u + u') * (v + v') = u * v + (u' * v + u * v' + u' * v') := by ring
  rw [hcalc, heq, ← add_assoc, F.add_self, zero_add]

private theorem F.toNat_mul : ∀ (m : ℕ) (x y : F m), F.toNat (x * y) = nimMul (F.toNat x) (F.toNat y)
  | 0 => by
    rintro ⟨⟩ ⟨⟩
    · change 0 = nimMul 0 0; rw [nimMul_eq_mex]; symm; rw [mex_eq_iff]; simp
    · change 0 = nimMul 0 1; rw [nimMul_eq_mex]; symm; rw [mex_eq_iff]; simp
    · change 0 = nimMul 1 0; rw [nimMul_eq_mex]; symm; rw [mex_eq_iff]; simp
    · change 1 = nimMul 1 1
      rw [nimMul_eq_mex]
      symm
      rw [mex_eq_iff]
      have h00 : nimMul 0 0 = 0 := by rw [nimMul_eq_mex, mex_eq_iff]; simp
      have h01 : nimMul 0 1 = 0 := by rw [nimMul_eq_mex, mex_eq_iff]; simp
      have h10 : nimMul 1 0 = 0 := by rw [nimMul_eq_mex, mex_eq_iff]; simp
      simp [h00, h01, h10]
  | m + 1 => by
    have ihm := F.toNat_mul m
    suffices h : ∀ s : ℕ, ∀ x y : F (m + 1), F.toNat x + F.toNat y = s →
        F.toNat (x * y) = nimMul (F.toNat x) (F.toNat y) by
      intro x y; exact h _ x y rfl
    intro s
    induction s using Nat.strong_induction_on with
    | h s ihs =>
      intro x y hxy
      rw [nimMul_eq_mex]
      symm
      rw [mex_eq_iff]
      set S := (Finset.range (F.toNat x) ×ˢ Finset.range (F.toNat y)).image fun p =>
        nimMul p.1 (F.toNat y) ^^^ nimMul (F.toNat x) p.2 ^^^ nimMul p.1 p.2
      have hmem_iff : ∀ w : F (m + 1), F.toNat w ∈ S ↔
          ∃ x' y' : F (m + 1), F.toNat x' < F.toNat x ∧ F.toNat y' < F.toNat y ∧
            (x + x') * (y + y') = x * y + w := by
        intro w
        simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, hpeq⟩
          set x' : F (m + 1) := F.ofNat (m + 1) p.1
          set y' : F (m + 1) := F.ofNat (m + 1) p.2
          have hx' : F.toNat x' = p.1 := F.toNat_ofNat (m + 1) p.1 (lt_trans hp1 (F.toNat_lt x))
          have hy' : F.toNat y' = p.2 := F.toNat_ofNat (m + 1) p.2 (lt_trans hp2 (F.toNat_lt y))
          refine ⟨x', y', by omega, by omega, ?_⟩
          have h1 := ihs (F.toNat x' + F.toNat y) (by omega) x' y rfl
          have h2 := ihs (F.toNat x + F.toNat y') (by omega) x y' rfl
          have h3 := ihs (F.toNat x' + F.toNat y') (by omega) x' y' rfl
          rw [← hx', ← hy', ← h1, ← h2, ← h3, ← F.toNat_add, ← F.toNat_add] at hpeq
          have heq : x' * y + x * y' + x' * y' = w := F.toNat_injective hpeq
          calc (x + x') * (y + y')
              = x * y + (x' * y + x * y' + x' * y') := by ring
            _ = x * y + w := by rw [heq]
        · rintro ⟨x', y', hx', hy', heq⟩
          refine ⟨(F.toNat x', F.toNat y'), ⟨hx', hy'⟩, ?_⟩
          have h1 := ihs (F.toNat x' + F.toNat y) (by omega) x' y rfl
          have h2 := ihs (F.toNat x + F.toNat y') (by omega) x y' rfl
          have h3 := ihs (F.toNat x' + F.toNat y') (by omega) x' y' rfl
          rw [← h1, ← h2, ← h3, ← F.toNat_add, ← F.toNat_add]
          congr 1
          have hcalc : x' * y + x * y' + x' * y' = x * y + (x + x') * (y + y') := by
            calc x' * y + x * y' + x' * y'
                = (x * y + x * y) + (x' * y + x * y' + x' * y') := by rw [F.add_self, zero_add]
              _ = x * y + (x + x') * (y + y') := by ring
          rw [hcalc, heq, ← add_assoc, F.add_self, zero_add]
      constructor
      · intro hmem
        rcases (hmem_iff (x * y)).mp hmem with ⟨x', y', hx', hy', heq⟩
        rw [F.add_self] at heq
        rcases F.mul_eq_zero heq with hx0 | hy0
        · have hxx : x = x' := (F.add_eq_zero_iff x x').mp hx0
          rw [hxx] at hx'; omega
        · have hyy : y = y' := (F.add_eq_zero_iff y y').mp hy0
          rw [hyy] at hy'; omega
      · intro z hz
        set w : F (m + 1) := F.ofNat (m + 1) z
        have hw : F.toNat w = z := F.toNat_ofNat (m + 1) z (lt_trans hz (F.toNat_lt (x * y)))
        rw [← hw, hmem_iff]
        set a₀ := x.lo; set a₁ := x.hi
        set b₀ := y.lo; set b₁ := y.hi
        set c₀ := w.lo; set c₁ := w.hi
        have hx_eq : x = F.mk a₀ a₁ := rfl
        have hy_eq : y = F.mk b₀ b₁ := rfl
        have hw_eq : w = F.mk c₀ c₁ := rfl
        rw [hx_eq, hy_eq, hw_eq]
        have hlt : F.toNat (F.mk c₀ c₁) <
            F.toNat (F.mk (a₀ * b₀ + a₁ * b₁ * F.H m) (a₀ * b₁ + a₁ * b₀ + a₁ * b₁)) := by
          rw [← hw_eq, hw]
          simpa [hx_eq, hy_eq, F.mul_mk] using hz
        rw [F.toNat_lt_mk_iff] at hlt
        set d₀ : F m := a₀ * b₀ + a₁ * b₁ * F.H m + c₀
        set d₁ : F m := a₀ * b₁ + a₁ * b₀ + a₁ * b₁ + c₁
        have hxyw : F.mk a₀ a₁ * F.mk b₀ b₁ + F.mk c₀ c₁ = F.mk d₀ d₁ := rfl
        rw [hxyw]
        rcases hlt with hc₁ | ⟨hc₁eq, hc₀⟩
        · have hc₁_xor : F.toNat c₁ < F.toNat (a₀ * b₁) ^^^ F.toNat (a₁ * b₀) ^^^ F.toNat (a₁ * b₁) := by
            simpa [F.toNat_add] using hc₁
          have hd₁_nat : F.toNat d₁ =
              F.toNat (a₀ * b₁) ^^^ F.toNat (a₁ * b₀) ^^^ F.toNat (a₁ * b₁) ^^^ F.toNat c₁ := by
            simp [d₁, F.toNat_add]
          rcases xor_lt_three _ _ _ _ hc₁_xor with h1 | h2 | h3
          · have hlt1 : F.toNat (a₀ * b₁ + d₁) < F.toNat (a₀ * b₁) := by
              rw [F.toNat_add, hd₁_nat]; exact h1
            rcases F.exists_factor_of_lt_mul ihm a₀ b₁ d₁ hlt1 with ⟨a₀', b₁', ha₀', hb₁', hfac⟩
            have hda₀ : a₀ + a₀' ≠ 0 := fun h0 => by
              have h := (F.add_eq_zero_iff a₀ a₀').mp h0; rw [h] at ha₀'; omega
            set b₀' : F m := b₀ + F.inv (a₀ + a₀') * d₀
            refine ⟨F.mk a₀' a₁, F.mk b₀' b₁', ?_, ?_, ?_⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inr ⟨rfl, ha₀'⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inl hb₁'
            · simp only [F.add_mk, F.mul_mk, F.add_self, F.mk_inj]
              refine ⟨?_, ?_⟩
              · have hb₀_eq : b₀ + b₀' = F.inv (a₀ + a₀') * d₀ := by
                  simp only [b₀', ← add_assoc, F.add_self, zero_add]
                rw [hb₀_eq, zero_mul, zero_mul, add_zero, ← mul_assoc,
                  F.mul_inv_cancel _ hda₀, one_mul]
              · simp [hfac]
          · have hlt2 : F.toNat (a₁ * b₀ + d₁) < F.toNat (a₁ * b₀) := by
              rw [F.toNat_add, hd₁_nat]; exact h2
            rcases F.exists_factor_of_lt_mul ihm a₁ b₀ d₁ hlt2 with ⟨a₁', b₀', ha₁', hb₀', hfac⟩
            have hdb₀ : b₀ + b₀' ≠ 0 := fun h0 => by
              have h := (F.add_eq_zero_iff b₀ b₀').mp h0; rw [h] at hb₀'; omega
            set a₀' : F m := a₀ + d₀ * F.inv (b₀ + b₀')
            refine ⟨F.mk a₀' a₁', F.mk b₀' b₁, ?_, ?_, ?_⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inl ha₁'
            · rw [F.toNat_lt_mk_iff]; exact Or.inr ⟨rfl, hb₀'⟩
            · simp only [F.add_mk, F.mul_mk, F.add_self, F.mk_inj]
              refine ⟨?_, ?_⟩
              · have ha₀_eq : a₀ + a₀' = d₀ * F.inv (b₀ + b₀') := by
                  simp only [a₀', ← add_assoc, F.add_self, zero_add]
                rw [ha₀_eq, mul_zero, zero_mul, add_zero, mul_assoc,
                  mul_comm (F.inv (b₀ + b₀')) (b₀ + b₀'), F.mul_inv_cancel _ hdb₀, mul_one]
              · simp [hfac]
          · have hlt3 : F.toNat (a₁ * b₁ + d₁) < F.toNat (a₁ * b₁) := by
              rw [F.toNat_add, hd₁_nat]; exact h3
            rcases F.exists_factor_of_lt_mul ihm a₁ b₁ d₁ hlt3 with ⟨a₁', b₁', ha₁', hb₁', hfac⟩
            have hda₁ : a₁ + a₁' ≠ 0 := fun h0 => by
              have h := (F.add_eq_zero_iff a₁ a₁').mp h0; rw [h] at ha₁'; omega
            have hdb₁ : b₁ + b₁' ≠ 0 := fun h0 => by
              have h := (F.add_eq_zero_iff b₁ b₁').mp h0; rw [h] at hb₁'; omega
            have hd₁_ne : d₁ ≠ 0 := by
              rw [← hfac]
              intro h0
              rcases F.mul_eq_zero h0 with h | h
              · exact hda₁ h
              · exact hdb₁ h
            rcases F.exists_sq (F.H m + d₀ * F.inv d₁) with ⟨U, hU⟩
            set a₀' : F m := a₀ + U * (a₁ + a₁')
            set b₀' : F m := b₀ + U * (b₁ + b₁')
            refine ⟨F.mk a₀' a₁', F.mk b₀' b₁', ?_, ?_, ?_⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inl ha₁'
            · rw [F.toNat_lt_mk_iff]; exact Or.inl hb₁'
            · simp only [F.add_mk, F.mul_mk, F.mk_inj]
              have ha₀_eq : a₀ + a₀' = U * (a₁ + a₁') := by
                simp only [a₀', ← add_assoc, F.add_self, zero_add]
              have hb₀_eq : b₀ + b₀' = U * (b₁ + b₁') := by
                simp only [b₀', ← add_assoc, F.add_self, zero_add]
              rw [ha₀_eq, hb₀_eq]
              constructor
              · calc U * (a₁ + a₁') * (U * (b₁ + b₁')) + (a₁ + a₁') * (b₁ + b₁') * F.H m
                    = (U ^ 2 + F.H m) * ((a₁ + a₁') * (b₁ + b₁')) := by ring
                  _ = (F.H m + d₀ * F.inv d₁ + F.H m) * d₁ := by rw [hU, hfac]
                  _ = (d₀ * F.inv d₁ + (F.H m + F.H m)) * d₁ := by ring
                  _ = (d₀ * F.inv d₁ + 0) * d₁ := by rw [F.add_self]
                  _ = d₀ * (d₁ * F.inv d₁) := by ring
                  _ = d₀ * 1 := by rw [F.mul_inv_cancel d₁ hd₁_ne]
                  _ = d₀ := mul_one d₀
              · calc U * (a₁ + a₁') * (b₁ + b₁') + (a₁ + a₁') * (U * (b₁ + b₁')) +
                      (a₁ + a₁') * (b₁ + b₁')
                    = (U * (a₁ + a₁') * (b₁ + b₁') + U * (a₁ + a₁') * (b₁ + b₁')) + d₁ := by
                      rw [← hfac]; ring
                  _ = 0 + d₁ := by rw [F.add_self]
                  _ = d₁ := zero_add d₁
        · have hd₁_zero : d₁ = 0 := by
            simp only [d₁, hc₁eq, F.add_self]
          rw [hd₁_zero]
          have hc₀_xor : F.toNat c₀ < F.toNat (a₀ * b₀) ^^^ F.toNat (a₁ * b₁ * F.H m) := by
            simpa [F.toNat_add] using hc₀
          have hd₀_nat : F.toNat d₀ =
              F.toNat (a₀ * b₀) ^^^ F.toNat (a₁ * b₁ * F.H m) ^^^ F.toNat c₀ := by
            simp [d₀, F.toNat_add]
          rcases xor_lt_two _ _ _ hc₀_xor with h1 | h2
          · have hlt1 : F.toNat (a₀ * b₀ + d₀) < F.toNat (a₀ * b₀) := by
              rw [F.toNat_add, hd₀_nat]; exact h1
            rcases F.exists_factor_of_lt_mul ihm a₀ b₀ d₀ hlt1 with ⟨a₀', b₀', ha₀', hb₀', hfac⟩
            refine ⟨F.mk a₀' a₁, F.mk b₀' b₁, ?_, ?_, ?_⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inr ⟨rfl, ha₀'⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inr ⟨rfl, hb₀'⟩
            · simp [F.add_self, hfac]
          · have hlt2 : F.toNat (a₁ * b₁ * F.H m + d₀) < F.toNat (a₁ * b₁ * F.H m) := by
              rw [F.toNat_add, hd₀_nat]; exact h2
            rcases F.exists_factor_of_lt_mul ihm (a₁ * b₁) (F.H m) d₀ hlt2 with
              ⟨p', h', hp', hh', hfac1⟩
            have hltp : F.toNat (a₁ * b₁ + (a₁ * b₁ + p')) < F.toNat (a₁ * b₁) := by
              rw [← add_assoc, F.add_self, zero_add]; exact hp'
            rcases F.exists_factor_of_lt_mul ihm a₁ b₁ (a₁ * b₁ + p') hltp with
              ⟨a₁', b₁', ha₁', hb₁', hfac2⟩
            rcases F.exists_sq_add_of_lt_H h' hh' with ⟨U, hU⟩
            set a₀' : F m := a₀ + U * (a₁ + a₁')
            set b₀' : F m := b₀ + (U + 1) * (b₁ + b₁')
            refine ⟨F.mk a₀' a₁', F.mk b₀' b₁', ?_, ?_, ?_⟩
            · rw [F.toNat_lt_mk_iff]; exact Or.inl ha₁'
            · rw [F.toNat_lt_mk_iff]; exact Or.inl hb₁'
            · simp only [F.add_mk, F.mul_mk, F.mk_inj]
              have ha₀_eq : a₀ + a₀' = U * (a₁ + a₁') := by
                simp only [a₀', ← add_assoc, F.add_self, zero_add]
              have hb₀_eq : b₀ + b₀' = (U + 1) * (b₁ + b₁') := by
                simp only [b₀', ← add_assoc, F.add_self, zero_add]
              rw [ha₀_eq, hb₀_eq]
              constructor
              · calc U * (a₁ + a₁') * ((U + 1) * (b₁ + b₁')) + (a₁ + a₁') * (b₁ + b₁') * F.H m
                    = ((a₁ + a₁') * (b₁ + b₁')) * (F.H m + (U ^ 2 + U)) := by ring
                  _ = (a₁ * b₁ + p') * (F.H m + h') := by rw [hfac2, hU]
                  _ = d₀ := hfac1
              · calc U * (a₁ + a₁') * (b₁ + b₁') + (a₁ + a₁') * ((U + 1) * (b₁ + b₁')) +
                      (a₁ + a₁') * (b₁ + b₁')
                    = ((U + U) + (1 + 1)) * ((a₁ + a₁') * (b₁ + b₁')) := by ring
                  _ = (0 + 0) * ((a₁ + a₁') * (b₁ + b₁')) := by rw [F.add_self, F.add_self]
                  _ = 0 := by simp

private theorem F.toNat_pow {m : ℕ} (x : F m) :
    ∀ i : ℕ, F.toNat (x ^ i) = nimPow (F.toNat x) i
  | 0 => by simp [nimPow, F.toNat_one]
  | i + 1 => by
    rw [pow_succ, F.toNat_mul, F.toNat_pow x i]
    rfl

/-! ### Part 6: Embeddings, Frobenius, Trace, and the Norm Tower -/

def F.emb (m : ℕ) : F m →+* F (m + 1) where
  toFun a := F.mk a 0
  map_one' := rfl
  map_mul' a b := by simp
  map_zero' := rfl
  map_add' a b := by simp

@[simp] private theorem F.emb_apply (m : ℕ) (a : F m) : F.emb m a = F.mk a 0 := rfl

private theorem F.emb_injective (m : ℕ) : Function.Injective (F.emb m) := by
  intro a b h
  exact (F.mk_inj.mp h).1

private theorem F.toNat_emb {m : ℕ} (a : F m) : F.toNat (F.emb m a) = F.toNat a := by
  rw [F.emb_apply, F.toNat_mk, F.toNat_zero, mul_zero, add_zero]

def F.X (m : ℕ) : F (m + 1) := F.mk 0 1

private theorem F.X_sq_add_X (m : ℕ) : F.X m ^ 2 + F.X m = F.emb m (F.H m) := by
  rw [sq]
  simp [F.X, F.emb_apply, F.add_self]

def F.embedF0 : (m : ℕ) → F0 → F m
  | _, F0.zero => 0
  | _, F0.one => 1

private theorem F.emb_embedF0 (m : ℕ) (b : F0) :
    F.emb m (F.embedF0 m b) = F.embedF0 (m + 1) b := by
  cases b <;> rfl

private theorem F.pow_card_eq_self {m : ℕ} (u : F m) : u ^ (2 ^ (2 ^ m)) = u := by
  by_cases hu : u = 0
  · subst hu
    exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos _))
  · let e : (F m)ˣ ≃ {x : F m // x ≠ 0} :=
      { toFun := fun a => ⟨a.val, fun h0 => F.zero_ne_one (by
          have := a.val_inv; rw [h0, zero_mul] at this; exact this)⟩
        invFun := fun x =>
          { val := x.val
            inv := F.inv x.val
            val_inv := F.mul_inv_cancel x.val x.property
            inv_val := by rw [mul_comm]; exact F.mul_inv_cancel x.val x.property }
        left_inv := fun a => Units.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    have hcard_units : Fintype.card (F m)ˣ = 2 ^ (2 ^ m) - 1 := by
      rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq, F.card_eq]
    let a : (F m)ˣ := e.symm ⟨u, hu⟩
    have ha_pow : a ^ (2 ^ (2 ^ m) - 1) = 1 := by
      rw [← hcard_units]
      exact pow_card_eq_one
    have hu_pow : u ^ (2 ^ (2 ^ m) - 1) = 1 := by
      have := congrArg Units.val ha_pow
      simpa [a, e] using this
    have hpos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, hu_pow, one_mul]

private theorem F.telescope_sq_add {m : ℕ} (y : F m) :
    ∀ N : ℕ, ∑ j ∈ Finset.range N, (y ^ 2 + y) ^ (2 ^ j) = y ^ (2 ^ N) + y
  | 0 => by simp [F.add_self]
  | N + 1 => by
    rw [Finset.sum_range_succ, F.telescope_sq_add y N, F.add_pow_two_pow, ← pow_mul,
      ← Nat.pow_succ']
    calc y ^ 2 ^ N + y + (y ^ 2 ^ (N + 1) + y ^ 2 ^ N)
        = (y ^ 2 ^ N + y ^ 2 ^ N) + (y ^ 2 ^ (N + 1) + y) := by ring
      _ = 0 + (y ^ 2 ^ (N + 1) + y) := by rw [F.add_self]
      _ = y ^ 2 ^ (N + 1) + y := zero_add _

private theorem F.absTr_and_X_frob : ∀ (m : ℕ),
    (∀ a : F m, ∑ j ∈ Finset.range (2 ^ m), a ^ (2 ^ j) = F.embedF0 m (F.Tr a)) ∧
    (F.X m ^ (2 ^ (2 ^ m)) = F.X m + 1) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun a => by cases a <;> decide, ?_⟩
    decide
  | succ m ih =>
    obtain ⟨ihTr, ihX⟩ := ih
    have hTr_succ : ∀ z : F (m + 1),
        ∑ j ∈ Finset.range (2 ^ (m + 1)), z ^ (2 ^ j) = F.embedF0 (m + 1) (F.Tr z) :=
      F.forall_succ fun a₀ a₁ => by
        have hz_eq : F.mk a₀ a₁ = F.emb m a₀ + F.emb m a₁ * F.X m := by
          simp [F.emb_apply, F.X]
        have hz_frob : F.mk a₀ a₁ ^ (2 ^ (2 ^ m)) = F.mk a₀ a₁ + F.emb m a₁ := by
          conv_lhs => rw [hz_eq]
          rw [F.add_pow_two_pow, mul_pow, ← map_pow, ← map_pow,
            F.pow_card_eq_self a₀, F.pow_card_eq_self a₁, ihX]
          rw [hz_eq]
          ring
        have hsum_split : ∑ j ∈ Finset.range (2 ^ (m + 1)), F.mk a₀ a₁ ^ (2 ^ j) =
            ∑ j ∈ Finset.range (2 ^ m), (F.emb m a₁) ^ (2 ^ j) := by
          rw [Nat.pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.pow_add, pow_mul, ← F.add_pow_two_pow, hz_frob, ← add_assoc, F.add_self, zero_add]
        rw [hsum_split]
        have hmap : ∑ j ∈ Finset.range (2 ^ m), (F.emb m a₁) ^ (2 ^ j) =
            F.emb m (∑ j ∈ Finset.range (2 ^ m), a₁ ^ (2 ^ j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (map_pow (F.emb m) a₁ (2 ^ j)).symm
        rw [hmap, ihTr a₁, F.emb_embedF0, F.Tr_mk]
    refine ⟨hTr_succ, ?_⟩
    have htel := F.telescope_sq_add (F.X (m + 1)) (2 ^ (m + 1))
    rw [F.X_sq_add_X (m + 1)] at htel
    have hmap : ∑ j ∈ Finset.range (2 ^ (m + 1)), (F.emb (m + 1) (F.H (m + 1))) ^ (2 ^ j) =
        F.emb (m + 1) (∑ j ∈ Finset.range (2 ^ (m + 1)), (F.H (m + 1)) ^ (2 ^ j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_pow (F.emb (m + 1)) _ (2 ^ j)).symm
    rw [hmap, hTr_succ (F.H (m + 1)), F.Tr_H (m + 1), F.emb_embedF0] at htel
    have h1 : F.X (m + 1) ^ (2 ^ (2 ^ (m + 1))) + F.X (m + 1) = 1 := htel.symm
    have h2 := congrArg (· + F.X (m + 1)) h1
    rw [F.add_cancel_right] at h2
    exact h2.trans (add_comm 1 (F.X (m + 1)))

private theorem F.X_frob (m : ℕ) : F.X m ^ (2 ^ (2 ^ m)) = F.X m + 1 :=
  (F.absTr_and_X_frob m).2

def F.g : (m : ℕ) → F m
  | 0 => 1
  | m + 1 => F.mk (F.g m) (F.g m)

@[simp] private theorem F.g_succ (m : ℕ) : F.g (m + 1) = F.mk (F.g m) (F.g m) := rfl

private theorem F.toNat_g : ∀ (m : ℕ), F.toNat (F.g m) = 2 ^ (2 ^ m) - 1
  | 0 => rfl
  | m + 1 => by
    rw [F.g_succ, F.toNat_mk, F.toNat_g m]
    have hpos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow
    have hpow : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [Nat.pow_succ, mul_two, Nat.pow_add]
    rw [hpow]
    have hpos2 : 1 ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [← hpow]; exact Nat.one_le_two_pow
    zify [hpos, hpos2]
    ring

private theorem F.g_succ_eq (m : ℕ) : F.g (m + 1) = F.emb m (F.g m) * (1 + F.X m) := by
  simp [F.g_succ, F.emb_apply, F.X]

private theorem F.H_succ_eq (m : ℕ) : F.H (m + 1) = F.emb m (F.H m) * F.X m := by
  simp [F.H_succ, F.emb_apply, F.X]

private theorem F.g_norm (m : ℕ) :
    F.g (m + 1) ^ (2 ^ (2 ^ m) + 1) = F.emb m (F.g m ^ 2 * F.H m) := by
  rw [pow_succ, F.g_succ_eq, mul_pow, ← map_pow, F.pow_card_eq_self (F.g m),
    F.add_pow_two_pow, one_pow, F.X_frob m]
  have h1X : (1 : F (m + 1)) + (F.X m + 1) = F.X m := by
    calc (1 : F (m + 1)) + (F.X m + 1) = F.X m + (1 + 1) := by ring
      _ = F.X m + 0 := by rw [F.add_self]
      _ = F.X m := add_zero _
  rw [h1X]
  calc F.emb m (F.g m) * F.X m * (F.emb m (F.g m) * (1 + F.X m))
      = F.emb m (F.g m) ^ 2 * (F.X m ^ 2 + F.X m) := by ring
    _ = F.emb m (F.g m ^ 2) * F.emb m (F.H m) := by rw [← map_pow, F.X_sq_add_X]
    _ = F.emb m (F.g m ^ 2 * F.H m) := (map_mul _ _ _).symm

private theorem F.H_norm (m : ℕ) :
    F.H (m + 1) ^ (2 ^ (2 ^ m) + 1) = F.emb m (F.H m ^ 3) := by
  rw [pow_succ, F.H_succ_eq, mul_pow, ← map_pow, F.pow_card_eq_self (F.H m), F.X_frob m]
  calc F.emb m (F.H m) * (F.X m + 1) * (F.emb m (F.H m) * F.X m)
      = F.emb m (F.H m) ^ 2 * (F.X m ^ 2 + F.X m) := by ring
    _ = F.emb m (F.H m ^ 2) * F.emb m (F.H m) := by rw [← map_pow, F.X_sq_add_X]
    _ = F.emb m (F.H m ^ 2 * F.H m) := (map_mul _ _ _).symm
    _ = F.emb m (F.H m ^ 3) := by ring_nf

def Q (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (2 ^ (2 ^ (b + d)) + 1) * Q b d

def F.embIter (b : ℕ) : (d : ℕ) → F b →+* F (b + d)
  | 0 => RingHom.id (F b)
  | d + 1 => (F.emb (b + d)).comp (F.embIter b d)

private theorem F.embIter_injective (b : ℕ) : ∀ d, Function.Injective (F.embIter b d)
  | 0 => Function.injective_id
  | d + 1 => (F.emb_injective (b + d)).comp (F.embIter_injective b d)

private theorem F.toNat_embIter (b : ℕ) :
    ∀ d (a : F b), F.toNat (F.embIter b d a) = F.toNat a
  | 0, _ => rfl
  | d + 1, a => by
    change F.toNat (F.emb (b + d) (F.embIter b d a)) = F.toNat a
    rw [F.toNat_emb, F.toNat_embIter b d a]

private theorem F.H_pow_Q (b : ℕ) :
    ∀ d : ℕ, F.H (b + d) ^ Q b d = F.embIter b d (F.H b ^ 3 ^ d)
  | 0 => by simp [Q, F.embIter]
  | d + 1 => by
    change F.H (b + d + 1) ^ ((2 ^ (2 ^ (b + d)) + 1) * Q b d) =
      F.emb (b + d) (F.embIter b d (F.H b ^ 3 ^ (d + 1)))
    rw [pow_mul, F.H_norm (b + d), ← map_pow, pow_right_comm, F.H_pow_Q b d, ← map_pow,
      ← pow_mul, ← Nat.pow_succ]

private theorem F.g_pow_Q (b : ℕ) :
    ∀ d : ℕ, F.g (b + d) ^ Q b d = F.embIter b d (F.g b ^ 2 ^ d * F.H b ^ (3 ^ d - 2 ^ d))
  | 0 => by simp [Q, F.embIter]
  | d + 1 => by
    change F.g (b + d + 1) ^ ((2 ^ (2 ^ (b + d)) + 1) * Q b d) =
      F.emb (b + d) (F.embIter b d (F.g b ^ 2 ^ (d + 1) * F.H b ^ (3 ^ (d + 1) - 2 ^ (d + 1))))
    rw [pow_mul, F.g_norm (b + d), ← map_pow, mul_pow, pow_right_comm, F.g_pow_Q b d, F.H_pow_Q b d,
      ← map_pow, ← map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    have h1 : 2 ^ d * 2 = 2 ^ (d + 1) := (Nat.pow_succ 2 d).symm
    have h2 : (3 ^ d - 2 ^ d) * 2 + 3 ^ d = 3 ^ (d + 1) - 2 ^ (d + 1) := by
      have hle : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    rw [h1, h2]

/-! ### Part 7: Concrete computation in `F 3` and contradiction at `k = 13, x = 255` -/

private theorem two_pow_two_pow_mod_255 (j : ℕ) (hj : 3 ≤ j) :
    2 ^ (2 ^ j) % 255 = 1 := by
  have h8 : 8 ∣ 2 ^ j := by
    have : 2 ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj
    simpa using this
  obtain ⟨t, ht⟩ := h8
  rw [ht, pow_mul]
  have hbase : 2 ^ 8 % 255 = 1 := by decide
  clear ht hj j
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih, hbase]

private theorem Q3_mod_255 : ∀ d : ℕ, Q 3 d % 255 = 2 ^ d % 255
  | 0 => rfl
  | d + 1 => by
    unfold Q
    rw [Nat.mul_mod, Nat.add_mod, two_pow_two_pow_mod_255 (3 + d) (by omega), Q3_mod_255 d]
    have h2 : (1 + 1 % 255) % 255 = 2 % 255 := by decide
    rw [h2, ← Nat.mul_mod, ← Nat.pow_succ']

private theorem f3_mul_ofNat (a b c : ℕ) (h : F.mul (F.ofNat 3 a) (F.ofNat 3 b) = F.ofNat 3 c) :
    F.ofNat 3 a * F.ofNat 3 b = F.ofNat 3 c := h

private theorem f3_g_eq : F.g 3 = F.ofNat 3 255 := by decide
private theorem f3_H_eq : F.H 3 = F.ofNat 3 128 := by decide
private theorem f3_one_eq : (1 : F 3) = F.ofNat 3 1 := by decide

private theorem F3_g_pow_255_aux : F.g 3 ^ 255 = F.ofNat 3 1 := by
  rw [f3_g_eq]
  have p1 : F.ofNat 3 255 ^ 1 = F.ofNat 3 255 := pow_one _
  have p2 : F.ofNat 3 255 ^ 2 = F.ofNat 3 156 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 255 255 156 (by decide)
  have p4 : F.ofNat 3 255 ^ 4 = F.ofNat 3 205 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 156 156 205 (by decide)
  have p8 : F.ofNat 3 255 ^ 8 = F.ofNat 3 179 := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, p4]
    exact f3_mul_ofNat 205 205 179 (by decide)
  have p16 : F.ofNat 3 255 ^ 16 = F.ofNat 3 240 := by
    rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, p8]
    exact f3_mul_ofNat 179 179 240 (by decide)
  have p32 : F.ofNat 3 255 ^ 32 = F.ofNat 3 149 := by
    rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, p16]
    exact f3_mul_ofNat 240 240 149 (by decide)
  have p64 : F.ofNat 3 255 ^ 64 = F.ofNat 3 193 := by
    rw [show (64 : ℕ) = 32 + 32 by norm_num, pow_add, p32]
    exact f3_mul_ofNat 149 149 193 (by decide)
  have p128 : F.ofNat 3 255 ^ 128 = F.ofNat 3 184 := by
    rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add, p64]
    exact f3_mul_ofNat 193 193 184 (by decide)
  have a3 : F.ofNat 3 255 ^ 3 = F.ofNat 3 61 := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, p1, p2]
    exact f3_mul_ofNat 255 156 61 (by decide)
  have a7 : F.ofNat 3 255 ^ 7 = F.ofNat 3 71 := by
    rw [show (7 : ℕ) = 3 + 4 by norm_num, pow_add, a3, p4]
    exact f3_mul_ofNat 61 205 71 (by decide)
  have a15 : F.ofNat 3 255 ^ 15 = F.ofNat 3 161 := by
    rw [show (15 : ℕ) = 7 + 8 by norm_num, pow_add, a7, p8]
    exact f3_mul_ofNat 71 179 161 (by decide)
  have a31 : F.ofNat 3 255 ^ 31 = F.ofNat 3 143 := by
    rw [show (31 : ℕ) = 15 + 16 by norm_num, pow_add, a15, p16]
    exact f3_mul_ofNat 161 240 143 (by decide)
  have a63 : F.ofNat 3 255 ^ 63 = F.ofNat 3 189 := by
    rw [show (63 : ℕ) = 31 + 32 by norm_num, pow_add, a31, p32]
    exact f3_mul_ofNat 143 149 189 (by decide)
  have a127 : F.ofNat 3 255 ^ 127 = F.ofNat 3 39 := by
    rw [show (127 : ℕ) = 63 + 64 by norm_num, pow_add, a63, p64]
    exact f3_mul_ofNat 189 193 39 (by decide)
  have a255 : F.ofNat 3 255 ^ 255 = F.ofNat 3 1 := by
    rw [show (255 : ℕ) = 127 + 128 by norm_num, pow_add, a127, p128]
    exact f3_mul_ofNat 39 184 1 (by decide)
  exact a255

private theorem F3_g_pow_255 : F.g 3 ^ 255 = 1 := by rw [F3_g_pow_255_aux, f3_one_eq]

private theorem F3_H_pow_255_aux : F.H 3 ^ 255 = F.ofNat 3 1 := by
  rw [f3_H_eq]
  have p1 : F.ofNat 3 128 ^ 1 = F.ofNat 3 128 := pow_one _
  have p2 : F.ofNat 3 128 ^ 2 = F.ofNat 3 222 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 128 128 222 (by decide)
  have p4 : F.ofNat 3 128 ^ 4 = F.ofNat 3 169 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 222 222 169 (by decide)
  have p8 : F.ofNat 3 128 ^ 8 = F.ofNat 3 230 := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, p4]
    exact f3_mul_ofNat 169 169 230 (by decide)
  have p16 : F.ofNat 3 128 ^ 16 = F.ofNat 3 136 := by
    rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, p8]
    exact f3_mul_ofNat 230 230 136 (by decide)
  have p32 : F.ofNat 3 128 ^ 32 = F.ofNat 3 211 := by
    rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, p16]
    exact f3_mul_ofNat 136 136 211 (by decide)
  have p64 : F.ofNat 3 128 ^ 64 = F.ofNat 3 163 := by
    rw [show (64 : ℕ) = 32 + 32 by norm_num, pow_add, p32]
    exact f3_mul_ofNat 211 211 163 (by decide)
  have p128 : F.ofNat 3 128 ^ 128 = F.ofNat 3 232 := by
    rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add, p64]
    exact f3_mul_ofNat 163 163 232 (by decide)
  have a3 : F.ofNat 3 128 ^ 3 = F.ofNat 3 74 := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, p1, p2]
    exact f3_mul_ofNat 128 222 74 (by decide)
  have a7 : F.ofNat 3 128 ^ 7 = F.ofNat 3 47 := by
    rw [show (7 : ℕ) = 3 + 4 by norm_num, pow_add, a3, p4]
    exact f3_mul_ofNat 74 169 47 (by decide)
  have a15 : F.ofNat 3 128 ^ 15 = F.ofNat 3 171 := by
    rw [show (15 : ℕ) = 7 + 8 by norm_num, pow_add, a7, p8]
    exact f3_mul_ofNat 47 230 171 (by decide)
  have a31 : F.ofNat 3 128 ^ 31 = F.ofNat 3 145 := by
    rw [show (31 : ℕ) = 15 + 16 by norm_num, pow_add, a15, p16]
    exact f3_mul_ofNat 171 136 145 (by decide)
  have a63 : F.ofNat 3 128 ^ 63 = F.ofNat 3 151 := by
    rw [show (63 : ℕ) = 31 + 32 by norm_num, pow_add, a31, p32]
    exact f3_mul_ofNat 145 211 151 (by decide)
  have a127 : F.ofNat 3 128 ^ 127 = F.ofNat 3 167 := by
    rw [show (127 : ℕ) = 63 + 64 by norm_num, pow_add, a63, p64]
    exact f3_mul_ofNat 151 163 167 (by decide)
  have a255 : F.ofNat 3 128 ^ 255 = F.ofNat 3 1 := by
    rw [show (255 : ℕ) = 127 + 128 by norm_num, pow_add, a127, p128]
    exact f3_mul_ofNat 167 232 1 (by decide)
  exact a255

private theorem F3_H_pow_255 : F.H 3 ^ 255 = 1 := by rw [F3_H_pow_255_aux, f3_one_eq]

private theorem F3_g_pow_4_aux : F.g 3 ^ 4 = F.ofNat 3 205 := by
  rw [f3_g_eq]
  have p1 : F.ofNat 3 255 ^ 1 = F.ofNat 3 255 := pow_one _
  have p2 : F.ofNat 3 255 ^ 2 = F.ofNat 3 156 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 255 255 156 (by decide)
  have p4 : F.ofNat 3 255 ^ 4 = F.ofNat 3 205 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 156 156 205 (by decide)
  exact p4

private theorem F3_H_pow_140_aux : F.H 3 ^ 140 = F.ofNat 3 235 := by
  rw [f3_H_eq]
  have p1 : F.ofNat 3 128 ^ 1 = F.ofNat 3 128 := pow_one _
  have p2 : F.ofNat 3 128 ^ 2 = F.ofNat 3 222 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 128 128 222 (by decide)
  have p4 : F.ofNat 3 128 ^ 4 = F.ofNat 3 169 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 222 222 169 (by decide)
  have p8 : F.ofNat 3 128 ^ 8 = F.ofNat 3 230 := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, p4]
    exact f3_mul_ofNat 169 169 230 (by decide)
  have p16 : F.ofNat 3 128 ^ 16 = F.ofNat 3 136 := by
    rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, p8]
    exact f3_mul_ofNat 230 230 136 (by decide)
  have p32 : F.ofNat 3 128 ^ 32 = F.ofNat 3 211 := by
    rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, p16]
    exact f3_mul_ofNat 136 136 211 (by decide)
  have p64 : F.ofNat 3 128 ^ 64 = F.ofNat 3 163 := by
    rw [show (64 : ℕ) = 32 + 32 by norm_num, pow_add, p32]
    exact f3_mul_ofNat 211 211 163 (by decide)
  have p128 : F.ofNat 3 128 ^ 128 = F.ofNat 3 232 := by
    rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add, p64]
    exact f3_mul_ofNat 163 163 232 (by decide)
  have a12 : F.ofNat 3 128 ^ 12 = F.ofNat 3 95 := by
    rw [show (12 : ℕ) = 4 + 8 by norm_num, pow_add, p4, p8]
    exact f3_mul_ofNat 169 230 95 (by decide)
  have a140 : F.ofNat 3 128 ^ 140 = F.ofNat 3 235 := by
    rw [show (140 : ℕ) = 12 + 128 by norm_num, pow_add, a12, p128]
    exact f3_mul_ofNat 95 232 235 (by decide)
  exact a140

private theorem F3_7_pow_15_aux : F.ofNat 3 7 ^ 15 = F.ofNat 3 1 := by
  have p1 : F.ofNat 3 7 ^ 1 = F.ofNat 3 7 := pow_one _
  have p2 : F.ofNat 3 7 ^ 2 = F.ofNat 3 4 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 7 7 4 (by decide)
  have p4 : F.ofNat 3 7 ^ 4 = F.ofNat 3 6 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 4 4 6 (by decide)
  have p8 : F.ofNat 3 7 ^ 8 = F.ofNat 3 5 := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, p4]
    exact f3_mul_ofNat 6 6 5 (by decide)
  have a3 : F.ofNat 3 7 ^ 3 = F.ofNat 3 10 := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, p1, p2]
    exact f3_mul_ofNat 7 4 10 (by decide)
  have a7 : F.ofNat 3 7 ^ 7 = F.ofNat 3 12 := by
    rw [show (7 : ℕ) = 3 + 4 by norm_num, pow_add, a3, p4]
    exact f3_mul_ofNat 10 6 12 (by decide)
  have a15 : F.ofNat 3 7 ^ 15 = F.ofNat 3 1 := by
    rw [show (15 : ℕ) = 7 + 8 by norm_num, pow_add, a7, p8]
    exact f3_mul_ofNat 12 5 1 (by decide)
  exact a15

private theorem F3_val_pow_15 : (F.g 3 ^ 4 * F.H 3 ^ 140) ^ 15 = 1 := by
  rw [F3_g_pow_4_aux, F3_H_pow_140_aux]
  rw [f3_mul_ofNat 205 235 7 (by decide)]
  rw [F3_7_pow_15_aux, f3_one_eq]

private theorem F3_g_pow_60_aux : F.g 3 ^ 60 = F.ofNat 3 130 := by
  rw [f3_g_eq]
  have p1 : F.ofNat 3 255 ^ 1 = F.ofNat 3 255 := pow_one _
  have p2 : F.ofNat 3 255 ^ 2 = F.ofNat 3 156 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, p1]
    exact f3_mul_ofNat 255 255 156 (by decide)
  have p4 : F.ofNat 3 255 ^ 4 = F.ofNat 3 205 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, p2]
    exact f3_mul_ofNat 156 156 205 (by decide)
  have p8 : F.ofNat 3 255 ^ 8 = F.ofNat 3 179 := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, p4]
    exact f3_mul_ofNat 205 205 179 (by decide)
  have p16 : F.ofNat 3 255 ^ 16 = F.ofNat 3 240 := by
    rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, p8]
    exact f3_mul_ofNat 179 179 240 (by decide)
  have p32 : F.ofNat 3 255 ^ 32 = F.ofNat 3 149 := by
    rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, p16]
    exact f3_mul_ofNat 240 240 149 (by decide)
  have a12 : F.ofNat 3 255 ^ 12 = F.ofNat 3 49 := by
    rw [show (12 : ℕ) = 4 + 8 by norm_num, pow_add, p4, p8]
    exact f3_mul_ofNat 205 179 49 (by decide)
  have a28 : F.ofNat 3 255 ^ 28 = F.ofNat 3 81 := by
    rw [show (28 : ℕ) = 12 + 16 by norm_num, pow_add, a12, p16]
    exact f3_mul_ofNat 49 240 81 (by decide)
  have a60 : F.ofNat 3 255 ^ 60 = F.ofNat 3 130 := by
    rw [show (60 : ℕ) = 28 + 32 by norm_num, pow_add, a28, p32]
    exact f3_mul_ofNat 81 149 130 (by decide)
  exact a60

private theorem F3_g_pow_60_ne_one : F.g 3 ^ 60 ≠ 1 := by
  rw [F3_g_pow_60_aux, f3_one_eq]
  decide

private theorem pow_mod_255_eq {u : F 3} (hu : u ^ 255 = 1) (n : ℕ) :
    u ^ n = u ^ (n % 255) := by
  conv_lhs => rw [← Nat.div_add_mod n 255]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

private theorem not_main : ¬ (type_of% @OMA.S_mo_356098.main) := by
  intro hmain
  have hlt : 255 < 2 ^ 2 ^ 13 := by
    have h1 : 255 < 2 ^ 2 ^ 3 := by norm_num
    have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ 13 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact lt_of_lt_of_le h1 h2
  obtain ⟨i, hi⟩ := hmain 13 255 (by omega) hlt
  set E : ℕ := 15 * Q 3 10
  have hg13_E : F.g 13 ^ E = 1 := by
    rw [show E = Q 3 10 * 15 by ring, pow_mul]
    have hQ := F.g_pow_Q 3 10
    change F.g 13 ^ Q 3 10 = F.embIter 3 10 (F.g 3 ^ 2 ^ 10 * F.H 3 ^ (3 ^ 10 - 2 ^ 10)) at hQ
    rw [hQ, ← map_pow]
    rw [pow_mod_255_eq F3_g_pow_255 (2 ^ 10), pow_mod_255_eq F3_H_pow_255 (3 ^ 10 - 2 ^ 10)]
    have he1 : 2 ^ 10 % 255 = 4 := by decide
    have he2 : (3 ^ 10 - 2 ^ 10) % 255 = 140 := by decide
    rw [he1, he2, F3_val_pow_15, map_one]
  set x : F 13 := F.embIter 3 10 (F.g 3)
  have hx_toNat : F.toNat x = 255 := by
    rw [F.toNat_embIter, F.toNat_g]
    decide
  have hgi_eq : F.g 13 ^ i = x := by
    apply F.toNat_injective
    rw [F.toNat_pow, F.toNat_g, hi, hx_toNat]
  have hx_E_one : x ^ E = 1 := by
    rw [← hgi_eq, ← pow_mul, mul_comm i E, pow_mul, hg13_E, one_pow]
  have hE_mod : E % 255 = 60 := by
    simp only [E]
    rw [Nat.mul_mod, Q3_mod_255 10]
    decide
  have hx_E_eq : x ^ E = F.embIter 3 10 (F.g 3 ^ 60) := by
    simp only [x]
    rw [← map_pow, pow_mod_255_eq F3_g_pow_255 E, hE_mod]
  rw [hx_E_eq, ← map_one (F.embIter 3 10)] at hx_E_one
  exact F3_g_pow_60_ne_one (F.embIter_injective 3 10 hx_E_one)

end OMA.Mo356098Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356098.main) :=
  OMA.Mo356098Disproof.not_main
