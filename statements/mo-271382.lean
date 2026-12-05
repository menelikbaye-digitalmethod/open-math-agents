import Mathlib

/-! # K-theory of stunted complex projective spaces
Source: https://mathoverflow.net/questions/271382

Use the standard natural presentation of K⁰(CPʳ) by the reduced tautological
class X. Since K¹(CPᵐ)=0, the pair sequence identifies reduced
K⁰(CPʳ/CPᵐ) naturally with the kernel of restriction to CPᵐ. We express
the groups and pullbacks in these presentations.
-/
namespace OMA.S_mo_271382
noncomputable section

abbrev reln (r : ℕ) : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ (r+1)}
abbrev projectiveK (r : ℕ) := (Polynomial ℤ) ⧸ reln r

def powIncl (s r : ℕ) (h : s ≤ r) : reln r ≤ reln s :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.succ_le_succ h))

abbrev trunc {s r : ℕ} (h : s ≤ r) : projectiveK r →+* projectiveK s :=
  Ideal.Quotient.factor (S := reln r) (T := reln s) (powIncl s r h)

abbrev stuntedK {m r : ℕ} (h : m ≤ r) := RingHom.ker (trunc h)

def pullback {m s r : ℕ} (a : m ≤ s) (b : s ≤ r) (x : stuntedK (a.trans b)) : stuntedK a :=
  ⟨trunc b x.val, by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (I := reln r) x.val
    have hx : trunc (a.trans b) x.val = 0 := x.property
    change trunc a (trunc b x.val) = 0
    rw [← hz] at hx ⊢
    change Ideal.Quotient.mk (reln m) z = 0 at hx ⊢
    exact hx⟩

theorem main : ∀ (m n : ℕ) (h : m + 2 ≤ n),
    Function.Surjective (pullback (Nat.le_add_right m 2) h) := by sorry

end
end OMA.S_mo_271382
