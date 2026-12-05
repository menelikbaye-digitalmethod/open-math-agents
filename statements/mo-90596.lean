import Mathlib

/-! Ed Wolf, “finding rank-3 tensors compatible with a rank-2 tensor projection”,
MathOverflow 90596 (2012), https://mathoverflow.net/questions/90596 .
Given the labelled pair margins, which symmetric 0/1 tensors can produce them?
On a nonempty alphabet write one distinguished symbol as `none` and label the
others by `I`. Choose the inner subtensor freely. The following successive
integer residuals test exactly whether it has a completion; if so it has only
one. This includes the one-symbol alphabet (I empty). Two adjacent index
swaps generate full symmetry; repeated indices are allowed. For general
integer three-way contingency tables and 2-marginals see De Loera and Onn,
SIAM J. Comput. 33 (2004), doi:10.1137/S0097539702403803. Here we use only
elementary margin elimination, not a complexity result. Formalization: AndrewG179. -/
namespace OMA.S_mo_90596

abbrev Arr (I : Type) := I → I → I → ℤ

def Sym {I : Type} (a : Arr I) : Prop :=
  (∀ i j k, a i j k = a j i k) ∧ (∀ i j k, a i j k = a i k j)

def Bit (x : ℤ) : Prop := x = 0 ∨ x = 1

def Compatible {I : Type} [Fintype I] (Ω : I → I → ℤ) (a : Arr I) : Prop :=
  Sym a ∧ (∀ i j k, Bit (a i j k)) ∧ ∀ i j, ∑ k, a i j k = Ω i j

def u {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) (i j : I) :=
  Ω (some i) (some j) - ∑ k, a i j k

def v {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) (i : I) :=
  Ω (some i) none - ∑ k, u Ω a i k

def w {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) :=
  Ω none none - ∑ k, v Ω a k

def Extends {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I)
    (b : Arr (Option I)) : Prop := Compatible Ω b ∧ ∀ i j k, b (some i) (some j) (some k) = a i j k

theorem main : ∀ (I : Type) [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I),
    (((∀ i j, Ω i j = Ω j i) ∧ Sym a ∧ (∀ i j k, Bit (a i j k)) ∧
      (∀ i j, Bit (u Ω a i j)) ∧ (∀ i, Bit (v Ω a i)) ∧ Bit (w Ω a)) ↔
      ∃ b, Extends Ω a b) ∧ (∀ b c, Extends Ω a b → Extends Ω a c → b = c) := by sorry

end OMA.S_mo_90596
