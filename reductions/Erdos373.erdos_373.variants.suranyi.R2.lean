import FormalConjectures.ErdosProblems.«373»

-- Reduction Erdos373.erdos_373.variants.suranyi.R2 of Erdős Problem 373 — suranyi
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Cancel the larger factorial to obtain `n.descFactorial (n - a) = b!`.
A uniform bound of eight on the smaller index gives a finite search.
Every factor in the product exceeds `b`, so the gap is less than `b`.
The top two factors alone give `n * (n - 1) ≤ 8!`, hence `n < 202`.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R2

open scoped Nat

private theorem gap_lt_factor {n k b : ℕ} (hb : 2 ≤ b) (hba : b ≤ n - k)
    (heq : n.descFactorial k = b !) : k < b := by
  by_contra! hbk
  have hpow : (b + 1) ^ b ≤ (n + 1 - k) ^ k :=
    (Nat.pow_le_pow_left (by omega : b + 1 ≤ n + 1 - k) b).trans
      (Nat.pow_le_pow_right (by omega : 0 < n + 1 - k) hbk)
  have hlt : b ! < (b + 1) ^ b :=
    b.factorial_le_pow.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self b) (by omega))
  exact hlt.not_ge (hpow.trans (heq ▸ Nat.pow_sub_le_descFactorial n k))

private theorem small_factor_bounds_n {n k b : ℕ} (hk : 2 ≤ k) (hb : b ≤ 8)
    (heq : n.descFactorial k = b !) : n < 202 := by
  have hkn : k ≤ n := Nat.descFactorial_pos.mp (heq ▸ b.factorial_pos)
  have hprod := Nat.descFactorial_mul_descFactorial (n := n) hk
  have hpos : 1 ≤ (n - 2).descFactorial (k - 2) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hle : n.descFactorial 2 ≤ b ! := by
    calc
      n.descFactorial 2 = 1 * n.descFactorial 2 := (one_mul _).symm
      _ ≤ (n - 2).descFactorial (k - 2) * n.descFactorial 2 :=
        Nat.mul_le_mul_right _ hpos
      _ = b ! := hprod.trans heq
  by_contra! hn
  have h := (Nat.descFactorial_le 2 hn).trans (hle.trans (Nat.factorial_le hb))
  norm_num [Nat.descFactorial_succ] at h

/-- A uniform bound on the smaller factorial index in the cancelled equation.
Here `k` counts the consecutive factors in the product ending at `n`. -/
def H1 : Prop :=
  ∀ n k b : ℕ, 2 ≤ k → k < b → b ≤ n - k →
    n.descFactorial k = b ! → b ≤ 8

/-- Exhaust the ranges implied by the bound on `b`. The surviving triple records
`(n, k, b)`, with the original larger index given by `a = n - k`. -/
def H2 : Prop :=
  ∀ (n : Fin 202) (k : Fin 8) (b : Fin 9),
    2 ≤ k.val → k.val < b.val → b.val ≤ n.val - k.val →
    n.val.descFactorial k.val = b.val ! → (n.val, k.val, b.val) = (10, 3, 6)

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.suranyi := by
  intro bound search
  ext ⟨n, a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨heq, _, ha, hb, hba, hne⟩
    have han : a < n := by
      have hgt : a ! < a ! * b ! := by
        simpa using Nat.mul_lt_mul_of_pos_left (Nat.one_lt_factorial.mpr hb) a.factorial_pos
      exact (Nat.factorial_lt (by omega)).mp (heq ▸ hgt)
    let k := n - a
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hsub : n - k = a := by dsimp [k]; omega
    have hba' : b ≤ n - k := hsub.symm ▸ hba
    have hcancel : n.descFactorial k = b ! := by
      apply Nat.mul_left_cancel a.factorial_pos
      calc
        a ! * n.descFactorial k = n ! := by
          rw [← hsub]
          exact Nat.factorial_mul_descFactorial (Nat.sub_le n a)
        _ = a ! * b ! := heq
    have hkb := gap_lt_factor (by omega) hba' hcancel
    have hbound := bound n k b hk hkb hba' hcancel
    have hresult := search ⟨n, small_factor_bounds_n hk hbound hcancel⟩
      ⟨k, by omega⟩ ⟨b, by omega⟩ hk hkb hba' hcancel
    change (n, k, b) = (10, 3, 6) at hresult
    simp only [Prod.mk.injEq] at hresult ⊢
    omega
  · rintro ⟨⟩
    decide

end OMA.R_Erdos373_erdos_373_variants_suranyi_R2
