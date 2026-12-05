import OMAStatements.S_mo_429742

/-!
Proof. In a commutative group a representation with `n` occurrences of `x` is `f x = c x^n`
with `c` the product of the coefficients. Since `x^e = 1` for `e = exp(X) ≥ 1`, the exponent
`m = (n − 1) mod e + 1 ∈ [1, e]` gives `x^m = x^n`, so `deg f ≤ e`. For the constant `1`,
`x^e = 1` gives a representation with `e` occurrences, and any representation `1 = c x^n`
forces `c = 1` (at `x = 1`) and `x^n = 1` for all `x`, so `e ∣ n` and `e ≤ n`.
-/

namespace OMA.P_mo_429742

open OMA.S_mo_429742

lemma rep_eval {X : Type} [CommGroup X] (n : ℕ) (a : Fin (n + 1) → X) (x : X) :
    a 0 * (List.ofFn fun i : Fin n => x * a i.succ).prod = (a 0 * ∏ i : Fin n, a i.succ) * x ^ n := by
  rw [List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [mul_comm (x ^ n), mul_assoc]

lemma isRep_of {X : Type} [CommGroup X] (f : X → X) (c : X) (m : ℕ) (h : ∀ x, f x = c * x ^ m) :
    IsRep f m := by
  refine ⟨fun i => if i = 0 then c else 1, fun x => ?_⟩
  rw [rep_eval m (fun i => if i = 0 then c else 1) x, h]
  simp [Fin.succ_ne_zero]

end OMA.P_mo_429742

open OMA.S_mo_429742 OMA.P_mo_429742 in
theorem OMA.solution : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  have hE : 0 < Monoid.exponent X := Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite
  set e := Monoid.exponent X with he
  have hpow : ∀ x : X, x ^ e = 1 := Monoid.pow_exponent_eq_one
  constructor
  · rintro f ⟨n, hn, a, ha⟩
    set m := (n - 1) % e + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hme : m ≤ e := by have := Nat.mod_lt (n - 1) hE; omega
    have hxm : ∀ x : X, x ^ n = x ^ m := by
      intro x
      have hn' : n = e * ((n - 1) / e) + m := by
        have := Nat.div_add_mod (n - 1) e; omega
      rw [hn', pow_add, pow_mul, hpow, one_pow, one_mul]
    have hrep : IsRep f m := isRep_of f (a 0 * ∏ i : Fin n, a i.succ) m fun x => by
      rw [ha, rep_eval, hxm]
    exact le_trans (Nat.sInf_le ⟨hm1, hrep⟩) hme
  · have hmem : e ∈ {n | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n} :=
      ⟨hE, isRep_of _ 1 e fun x => by rw [hpow, one_mul]⟩
    unfold deg
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · apply le_csInf ⟨e, hmem⟩
      rintro n ⟨hn, a, ha⟩
      have hc : a 0 * ∏ i : Fin n, a i.succ = 1 := by
        have := ha 1
        rw [rep_eval, one_pow, mul_one] at this
        exact this.symm
      have hall : ∀ x : X, x ^ n = 1 := by
        intro x
        have := ha x
        rw [rep_eval, hc, one_mul] at this
        exact this.symm
      exact Nat.le_of_dvd hn (Monoid.exponent_dvd_iff_forall_pow_eq_one.2 hall)
