import Mathlib

/-!
# Unordered transfinite elementary symmetric sums

Source: https://mathoverflow.net/questions/46311

For complex sequences take each sum unconditionally, with products over
distinct positions as in the examples. The coordinates (b,k) represent
omega times b plus k. A nonsummable initial sequence stops at omega.
A summable nonzero one extends through every finite block, but its sum
at omega squared does not exist. The zero sequence extends by zero at
every ordinal. The generating function of each extension block is the
convergent elementary-symmetric product, at every complex argument.
-/

namespace OMA.S_mo_46311

abbrev Ix := ℕ × ℕ
noncomputable def coeff {I:Type*} (f:I→ℂ) (r:ℕ) : ℂ :=
  ∑' s:{s:Finset I // s.card=r},∏ i∈s.val,f i

noncomputable def portion (a:ℕ→ℂ) : ℕ→Ix→ℂ
  | 0 => fun i => if i.1=0 then a i.2 else 0
  | b+1 => fun i => if i.1=b+1 then coeff (portion a b) (i.2+1) else portion a b i

noncomputable def block (a:ℕ→ℂ) (i:Ix) : ℂ := portion a i.1 i

theorem main :
    (∀ (I:Type) (f:I→ℂ), Summable f → ∀ z:ℂ,
      HasSum (fun r:ℕ => coeff f r*z^r) (∏' i, (1+f i*z))) ∧
    (∀ (I:Type) (r:ℕ), coeff (fun _:I => 0) (r+1)=0) ∧
    ∀ a:ℕ→ℂ,
      (∀ k,block a (0,k)=a k) ∧
      (∀ b i,portion a b i=if i.1≤b then block a i else 0) ∧
      (∀ b k,block a (b+1,k)=coeff (portion a b) (k+1)) ∧
      (Summable a → ∀ b,Summable (portion a b)) ∧
      (Summable (block a) ↔ ∀ k,a k=0) := by
  sorry

end OMA.S_mo_46311
