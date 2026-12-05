import FormalConjectures.OEIS.«217703»

-- Reduction OeisA217703.conjecture_1.R2 of Recurrence $a(n+1) = 2n(n+1)a(n) - n^4 a(n-1)$ and associated polynomials — conjecture 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Reduce irreducibility to a restricted integer root test and a modular sieve for higher degrees. -/

namespace OMA.R_OeisA217703_conjecture_1_R2

open Polynomial OeisA217703

private theorem polyS_monic_degree (n : ℕ) :
    (polyS n).Monic ∧ (polyS n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyS]
  | one => simp [polyS]
  | more k ih₀ ih₁ =>
      rw [polyS]
      let m : ℤ := (k : ℤ) + 1
      let p := (X + C (2 * m * (m + 1))) * polyS (k + 1)
      let q := C (m ^ 4) * polyS k
      change (p - q).Monic ∧ (p - q).natDegree = k + 2
      have hp : p.Monic := (monic_X_add_C _).mul ih₁.1
      have hd : p.natDegree = k + 2 := by
        dsimp [p]
        rw [(monic_X_add_C _).natDegree_mul ih₁.1, natDegree_X_add_C, ih₁.2]
        omega
      have hlt : q.natDegree < p.natDegree := by
        rw [hd]
        exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih₀.2]; omega)
      have hdegree : q.degree < p.degree := by
        rw [degree_eq_natDegree hp.ne_zero]
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
      exact ⟨hp.sub_of_left hdegree, (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- Evaluation at 1 gives a factorial square. Every integer input at least 1 gives
a positive value. Both facts follow by induction in the defining recurrence. -/
def H1 : Prop :=
  (∀ n : ℕ, (polyS n).eval 1 = (n.factorial : ℤ) ^ 2) ∧
    (∀ (n : ℕ) (x : ℤ), 1 ≤ x → 0 < (polyS n).eval x)

/-- The linear case reduces to a finite set of candidate roots at each index. -/
def H2 : Prop :=
  ∀ (n : ℕ) (d : ℤ), 2 ≤ n → 0 < d → d ∣ (n.factorial : ℤ) ^ 2 →
    (polyS n).eval (1 - d) ≠ 0

/-- For higher degrees, rule out only pairs of degree and value at 1 that
survive reduction modulo every modulus greater than 1. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (a : ℤ), 2 ≤ d → 2 * d ≤ n → a ∣ (n.factorial : ℤ) ^ 2 →
    (∀ m : ℕ, 1 < m → ∃ g : Polynomial (ZMod m),
      g.Monic ∧ g.natDegree = d ∧ g.eval 1 = (a : ZMod m) ∧
        g ∣ (polyS n).map (Int.castRingHom (ZMod m))) →
    ∀ f : Polynomial ℤ, f.Monic → f.natDegree = d → f.eval 1 = a →
      ¬ f ∣ polyS n

-- Gauss's lemma is formalized in Mathlib as
-- Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast.
theorem main : H1 → H2 → H3 → type_of% @OeisA217703.conjecture_1 := by
  intro hval hlinear hhigher n hn
  obtain ⟨hm, hd⟩ := polyS_monic_degree n
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  have hne : polyS n ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    omega
  apply (hm.irreducible_iff_lt_natDegree_lt hne).mpr
  intro f hf hdeg hdiv
  rw [Finset.mem_Ioc, hd] at hdeg
  have hbound : 2 * f.natDegree ≤ n := by omega
  have hvalue : f.eval 1 ∣ (n.factorial : ℤ) ^ 2 := by
    rw [← hval.1 n]
    exact eval_dvd hdiv
  by_cases hdegree : f.natDegree = 1
  · have heq := hf.eq_X_add_C hdegree
    have hroot : (polyS n).eval (1 - f.eval 1) = 0 := by
      have hzero : f.eval (1 - f.eval 1) = 0 := by
        rw [heq]
        simp
      exact zero_dvd_iff.mp (hzero ▸ eval_dvd hdiv)
    have hpos : 0 < f.eval 1 := by
      by_contra! h
      exact (hval.2 n _ (by omega)).ne' hroot
    exact hlinear n (f.eval 1) (by omega) hpos hvalue hroot
  · apply hhigher n f.natDegree (f.eval 1) (by omega) hbound hvalue _ f hf rfl rfl hdiv
    intro m hm₁
    let : Fact (1 < m) := ⟨hm₁⟩
    let red := Int.castRingHom (ZMod m)
    refine ⟨f.map red, hf.map red, hf.natDegree_map red, ?_, Polynomial.map_dvd red hdiv⟩
    change (f.map red).eval 1 = red (f.eval 1)
    rw [← map_one red, eval_map_apply]

end OMA.R_OeisA217703_conjecture_1_R2
