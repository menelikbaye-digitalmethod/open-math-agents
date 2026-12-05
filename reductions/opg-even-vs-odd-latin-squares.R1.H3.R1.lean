import OMAReductions.R_opg_even_vs_odd_latin_squares_R1
import Mathlib

/-!
# Structural three-way reduction of the open frontier of the Alon-Tarsi conjecture

Target: `OMA.R_opg_even_vs_odd_latin_squares_R1.H3`, which states that for every even integer
`n = m + 1` with both `m` and `m + 2` composite, the numbers of even and odd reduced Latin squares
of order `n` differ. This is the exact open frontier of the Alon-Tarsi conjecture (first open
order `n = 26`, since Drisko 1997 settled `n = p + 1` and Glynn 2010 settled `n = p - 1`, while
Zappa's 1997 doubling argument for `n = 2^r * p` was later shown to have a gap).

We unconditionally prove five structural theorems and partition the open frontier into three
disjoint branches matched to the three principal attack mechanisms:

1. **Exact lower bounds** (`h3_ge_26`, `h2_ge_50`, `h3_rem_ge_64`):
   - Every open order satisfies `26 ≤ n`.
   - Excluding `n = 2^r * p` (`r ≥ 1`, `p` odd prime) forces `50 ≤ n` (first case `50 = 7^2 + 1`).
   - Excluding prime-power neighbors `p^k ± 1` forces `64 ≤ n` (first case `64 = 2^6`).
2. **Three-way sign identity** (`three_way_sign_identity`):
   For every Latin square `L` of order `n`, its row-column sign equals
   `Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * ∏ k, Perm.sign (sym L k)`.
3. **Fixed-diagonal equivalence** (`fdls_signed_diff_eq`, `fdls_signed_ne_iff_reduced_ne`):
   For every positive even `n`, the even-minus-odd excess on fixed-diagonal Latin squares
   `FD(n) = {L : LatinSquare n // ∀ i, (L.val i i).val = 0}` equals `(n - 1)!` times the
   corresponding excess on reduced Latin squares.
4. **Drisko's (1998) prime-order theorem** (`drisko_prime_order`, EJC 5 #R28 Theorem 4):
   For every odd prime `p`, acting on `FD(p)` by simultaneous cyclic diagonal shifts in `ZMod p`
   cancels all non-fixed orbits modulo `p` while the `(p - 1)!` fixed squares `L(i, j) = f(i - j)`
   all share sign `(-1)^((p - 1) / 2)`, proving
   `fdels(p) - fdols(p) ≡ (-1)^((p - 1) / 2) * (p - 1)! [ZMOD p]` and `fdels(p) ≠ fdols(p)`.
5. **Determinant-power & Rademacher sign-matrix polarization**
   (`det_pow_coeff_eq_signed_count`, `rademacher_det_pow_eq`):
   The multilinear coefficient `[∏ i j, X (i, j)] det(X)^n` equals
   `Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * (els(n) - ols(n))`, and
   `∑ A : Matrix (Fin n) (Fin n) ℤˣ, (∏ i j, A i j) * (det A)^n = 2^(n^2) * [∏ X_{ij}] det(X)^n`.

The three resulting disjoint hypotheses are:
- `H1`: The `2^r * p` doubling family (`n = 26, 34, 56, 76, 86, ...`), formulated on fixed-diagonal
  Latin squares and supplied with Drisko's proved odd-prime congruence and nonvanishing.
- `H2`: The prime-power-neighbor family (`n = 50, 120, 170, 288, 290, ...`), formulated as
  nonvanishing of the multilinear coefficient of `det(X)^n` (finite-field / Glynn setting).
- `H3`: The remaining general composite-neighbor even orders (`n = 64, 144, 154, 186, ...`),
  formulated via Rademacher sign-matrix polarization.
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1

open OMA.S_opg_even_vs_odd_latin_squares
open OMA.R_opg_even_vs_odd_latin_squares_R1
open Equiv Finset

/-- Branch 1 (`n = 2^r * p`, first open case `n = 26`): fixed-diagonal doubling from Drisko's
proved odd-prime base theorem `fdels(p) - fdols(p) ≡ (-1)^((p - 1) / 2) * (p - 1)! [ZMOD p]`. -/
def H1 : Prop :=
  ∀ r p : ℕ, 1 ≤ r → p.Prime → Odd p → 26 ≤ 2 ^ r * p →
    ¬ (2 ^ r * p - 1).Prime → ¬ (2 ^ r * p + 1).Prime →
    let FDp := {L : LatinSquare p // ∀ i : Fin p, (L.val i i).val = 0}
    let FDn := {L : LatinSquare (2 ^ r * p) // ∀ i : Fin (2 ^ r * p), (L.val i i).val = 0}
    (((Nat.card {L : FDp // sign L.val = 1} : ℤ) -
        (Nat.card {L : FDp // sign L.val = -1} : ℤ)) ≡
      (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) [ZMOD (p : ℤ)]) →
    Nat.card {L : FDp // sign L.val = 1} ≠ Nat.card {L : FDp // sign L.val = -1} →
    Nat.card {L : FDn // sign L.val = 1} ≠ Nat.card {L : FDn // sign L.val = -1}

/-- Branch 2 (prime-power-neighbor orders `q ± 1`, first case `n = 50 = 7^2 + 1`): nonvanishing
of the multilinear coefficient of `det(X)^n` in `ℤ[X_{i,j}]`. -/
def H2 : Prop :=
  ∀ m : ℕ, 50 ≤ m + 1 → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) →
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) × Fin (m + 1) => 1))
      ((Matrix.of fun i j : Fin (m + 1) =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ)).det ^ (m + 1)) ≠ 0

/-- Branch 3 (general composite-neighbor even orders, first case `n = 64`): Rademacher
sign-matrix polarization `∑ A ∈ {±1}^{n×n}, (∏ A_{i,j}) * (det A)^n ≠ 0`. -/
def H3 : Prop :=
  ∀ m : ℕ, 64 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

/-! ### Section 1: Exact lower bounds on the three branches -/

theorem h3_ge_26 {m : ℕ} (he : Even (m + 1)) (hm : ¬ m.Prime) (hm2 : ¬ (m + 2).Prime) :
    26 ≤ m + 1 := by
  by_contra! hlt
  have hle : m ≤ 24 := by omega
  interval_cases m
  all_goals
    first
    | exact absurd he (by decide)
    | exact hm (by decide)
    | exact hm2 (by decide)

theorem h2_ge_50 {m : ℕ} (he : Even (m + 1)) (hm : ¬ m.Prime) (hm2 : ¬ (m + 2).Prime)
    (h2rp : ¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) :
    50 ≤ m + 1 := by
  have h26 : 26 ≤ m + 1 := h3_ge_26 he hm hm2
  by_contra! hlt
  have hge : 25 ≤ m := by omega
  have hle : m ≤ 48 := by omega
  interval_cases m
  all_goals
    first
    | exact absurd he (by decide)
    | exact hm (by decide)
    | exact hm2 (by decide)
    | exact h2rp ⟨1, 13, by decide, by decide, by decide, by decide⟩
    | exact h2rp ⟨1, 17, by decide, by decide, by decide, by decide⟩

theorem h3_rem_ge_64 {m : ℕ} (he : Even (m + 1))
    (h2rp : ¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p)
    (hpp1 : ¬ IsPrimePow m) (hpp2 : ¬ IsPrimePow (m + 2)) :
    64 ≤ m + 1 := by
  have hm : ¬ m.Prime := fun h => hpp1 h.isPrimePow
  have hm2 : ¬ (m + 2).Prime := fun h => hpp2 h.isPrimePow
  have h50 : 50 ≤ m + 1 := h2_ge_50 he hm hm2 h2rp
  by_contra! hlt
  have hge : 49 ≤ m := by omega
  have hle : m ≤ 62 := by omega
  interval_cases m
  all_goals
    first
    | exact absurd he (by decide)
    | exact hm (by decide)
    | exact hm2 (by decide)
    | exact hpp1 ⟨7, 2, Nat.prime_iff.mp (by decide), by decide, by decide⟩
    | exact h2rp ⟨3, 7, by decide, by decide, by decide, by decide⟩

/-! ### Section 2: Three-way sign identity and signed cardinality helpers -/

lemma three_way_sign_identity {n : ℕ} (L : LatinSquare n)
    (sym : Fin n → Equiv.Perm (Fin n)) (hsym : ∀ k i, L.val i (sym k i) = k) :
    sign L =
      Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
        ∏ k : Fin n, Equiv.Perm.sign (sym k) := by
  let row (i : Fin n) : Equiv.Perm (Fin n) := Equiv.ofBijective _ (L.2.1 i)
  let col (j : Fin n) : Equiv.Perm (Fin n) := Equiv.ofBijective _ (L.2.2 j)
  let Prow : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrRight row
  let Pcol : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrRight col
  let Psym : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrRight sym
  let S : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  have hcomp : Prow.trans (S.trans (Psym.trans S)) = S.trans Pcol := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    have hsym_eq : sym (L.val i j) i = j :=
      (L.2.1 i).1 (hsym (L.val i j) i)
    change (sym (L.val i j) i, L.val i j) = (j, L.val i j)
    rw [hsym_eq]
  have hsign := congrArg Equiv.Perm.sign hcomp
  simp only [Equiv.Perm.sign_trans, Prow, Pcol, Psym,
    Equiv.Perm.sign_prodCongrRight] at hsign
  have hS2 : Equiv.Perm.sign S * Equiv.Perm.sign S = 1 := Int.units_mul_self _
  have hP2 : (∏ j : Fin n, Equiv.Perm.sign (col j)) *
      (∏ j : Fin n, Equiv.Perm.sign (col j)) = 1 := Int.units_mul_self _
  have hY2 : (∏ k : Fin n, Equiv.Perm.sign (sym k)) *
      (∏ k : Fin n, Equiv.Perm.sign (sym k)) = 1 := Int.units_mul_self _
  change (∏ i, Equiv.Perm.sign (row i)) * (∏ j, Equiv.Perm.sign (col j)) =
    Equiv.Perm.sign S * ∏ k, Equiv.Perm.sign (sym k)
  have h1 : (∏ i, Equiv.Perm.sign (row i)) * (∏ k, Equiv.Perm.sign (sym k)) =
      Equiv.Perm.sign S * (∏ j, Equiv.Perm.sign (col j)) := by
    calc (∏ i, Equiv.Perm.sign (row i)) * (∏ k, Equiv.Perm.sign (sym k))
        = (Equiv.Perm.sign S * Equiv.Perm.sign S) *
            ((∏ i, Equiv.Perm.sign (row i)) * (∏ k, Equiv.Perm.sign (sym k))) := by
          rw [hS2, one_mul]
      _ = Equiv.Perm.sign S * (∏ k, Equiv.Perm.sign (sym k)) * Equiv.Perm.sign S *
            (∏ i, Equiv.Perm.sign (row i)) := by ac_rfl
      _ = (∏ j, Equiv.Perm.sign (col j)) * Equiv.Perm.sign S := hsign
      _ = Equiv.Perm.sign S * (∏ j, Equiv.Perm.sign (col j)) := mul_comm _ _
  calc (∏ i, Equiv.Perm.sign (row i)) * (∏ j, Equiv.Perm.sign (col j))
      = ((∏ i, Equiv.Perm.sign (row i)) * (∏ k, Equiv.Perm.sign (sym k))) *
          ((∏ k, Equiv.Perm.sign (sym k)) * (∏ j, Equiv.Perm.sign (col j))) := by
        calc (∏ i, Equiv.Perm.sign (row i)) * (∏ j, Equiv.Perm.sign (col j))
            = (∏ i, Equiv.Perm.sign (row i)) * (∏ j, Equiv.Perm.sign (col j)) *
                ((∏ k, Equiv.Perm.sign (sym k)) * (∏ k, Equiv.Perm.sign (sym k))) := by
              rw [hY2, mul_one]
          _ = ((∏ i, Equiv.Perm.sign (row i)) * (∏ k, Equiv.Perm.sign (sym k))) *
                ((∏ k, Equiv.Perm.sign (sym k)) * (∏ j, Equiv.Perm.sign (col j))) := by ac_rfl
    _ = (Equiv.Perm.sign S * (∏ j, Equiv.Perm.sign (col j))) *
          ((∏ k, Equiv.Perm.sign (sym k)) * (∏ j, Equiv.Perm.sign (col j))) := by rw [h1]
    _ = ((∏ j, Equiv.Perm.sign (col j)) * (∏ j, Equiv.Perm.sign (col j))) *
          (Equiv.Perm.sign S * (∏ k, Equiv.Perm.sign (sym k))) := by ac_rfl
    _ = Equiv.Perm.sign S * (∏ k, Equiv.Perm.sign (sym k)) := by rw [hP2, one_mul]

private lemma signed_card_of_prod_equiv {A U B : Type} (e : A ≃ U × B)
    (sA : A → ℤˣ) (sB : B → ℤˣ) (h : ∀ x, sB (e x).2 = sA x) (s : ℤˣ) :
    Nat.card {x : A // sA x = s} = Nat.card U * Nat.card {b : B // sB b = s} := by
  let F : {x : A // sA x = s} ≃ U × {b : B // sB b = s} :=
    { toFun := fun x => ((e x.1).1, ⟨(e x.1).2, (h x.1).trans x.2⟩)
      invFun := fun ⟨u, b⟩ => ⟨e.symm (u, b.1), by rw [← h, e.apply_symm_apply]; exact b.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun ⟨u, b⟩ => by simp }
  simpa [Nat.card_prod] using Nat.card_congr F

private lemma card_perm_fix_zero (n : ℕ) [NeZero n] :
    Nat.card {a : Equiv.Perm (Fin n) // a 0 = 0} = (n - 1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let e : {a : Equiv.Perm (Fin (m + 1)) // a 0 = 0} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun a => (Equiv.Perm.decomposeFin a.1).2
      invFun := fun σ => ⟨Equiv.Perm.decomposeFin.symm (0, σ), by simp⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        have h1 : (Equiv.Perm.decomposeFin a).1 = 0 := by
          rcases hq : Equiv.Perm.decomposeFin a with ⟨x, τ⟩
          have h0 : Equiv.Perm.decomposeFin.symm (x, τ) 0 = x := by simp
          rw [← hq, Equiv.symm_apply_apply] at h0
          exact h0.symm.trans ha
        calc Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin a).2)
            = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin a) := by rw [← h1]
          _ = a := Equiv.Perm.decomposeFin.symm_apply_apply a
      right_inv := fun σ => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  simp

private lemma card_all_eq_mul_reduced {n : ℕ} [NeZero n] (he : Even n) (s : ℤˣ) :
    let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    Nat.card {L : LatinSquare n // sign L = s} =
      n.factorial * ((n - 1).factorial * Nat.card {L : R // sign L.val = s}) := by
  let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
  let Stab := {a : Equiv.Perm (Fin n) // a 0 = 0}
  let act (L : LatinSquare n) (a b : Equiv.Perm (Fin n)) : LatinSquare n :=
    ⟨fun i j => L.val (a i) (b j), fun i => (L.2.1 (a i)).comp b.bijective,
      fun j => (L.2.2 (b j)).comp a.bijective⟩
  obtain ⟨E, hE⟩ := latin_normalize_equiv n act (fun _ _ _ _ _ => rfl)
  let E' : LatinSquare n ≃ (Equiv.Perm (Fin n) × Stab) × R :=
    E.trans (Equiv.prodAssoc _ _ _).symm
  have hs : ∀ L : LatinSquare n, sign (E' L).2.val = sign L := by
    intro L
    change sign (E L).2.2.val = sign L
    rw [hE]
    exact latin_sign_of_reindex he L _ _ _ (fun _ _ => rfl)
  have hc := signed_card_of_prod_equiv E' sign (fun r : R => sign r.val) hs s
  rw [Nat.card_prod] at hc
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hc, hperm, card_perm_fix_zero n, mul_assoc]

lemma card_all_eq_of_card_reduced_eq {n : ℕ} [NeZero n] (he : Even n)
    (hred : let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
      Nat.card {L : R // sign L.val = 1} = Nat.card {L : R // sign L.val = -1}) :
    Nat.card {L : LatinSquare n // sign L = 1} = Nat.card {L : LatinSquare n // sign L = -1} := by
  rw [card_all_eq_mul_reduced he 1, card_all_eq_mul_reduced he (-1), hred]

/-! ### Section 3: Fixed-diagonal Latin squares equivalence -/

theorem fdls_card_eq_mul_reduced {n : ℕ} [NeZero n] (he : Even n) (s : ℤˣ) :
    let FD := {L : LatinSquare n // ∀ i : Fin n, (L.val i i).val = 0}
    let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    Nat.card {L : FD // sign L.val = s} =
      (n - 1).factorial * Nat.card {L : R // sign L.val = s} := by
  let FD := {L : LatinSquare n // ∀ i : Fin n, (L.val i i).val = 0}
  let zeroRow (L : LatinSquare n) : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j : Fin n => (Equiv.ofBijective _ (L.2.2 j)).symm 0) (by
      refine Finite.injective_iff_bijective.mp fun j₁ j₂ h => ?_
      set i := (Equiv.ofBijective _ (L.2.2 j₁)).symm 0
      have h1 : L.val i j₁ = 0 := (Equiv.ofBijective _ (L.2.2 j₁)).apply_symm_apply 0
      have h2 : L.val i j₂ = 0 := by
        have := (Equiv.ofBijective _ (L.2.2 j₂)).apply_symm_apply 0
        rwa [← h] at this
      exact (L.2.1 i).1 (h1.trans h2.symm))
  have hzeroRow : ∀ (L : LatinSquare n) (j : Fin n), L.val (zeroRow L j) j = 0 := fun L j =>
    (Equiv.ofBijective _ (L.2.2 j)).apply_symm_apply 0
  let toFD (L : LatinSquare n) : FD :=
    ⟨⟨fun i j => L.val (zeroRow L i) j,
      fun i => L.2.1 (zeroRow L i),
      fun j => (L.2.2 j).comp (zeroRow L).bijective⟩,
     fun i => by
       change (L.val (zeroRow L i) i).val = 0
       rw [hzeroRow L i]
       rfl⟩
  let E : LatinSquare n ≃ Equiv.Perm (Fin n) × FD :=
    { toFun := fun L => (zeroRow L, toFD L)
      invFun := fun ⟨τ, F⟩ =>
        ⟨fun i j => F.val.val (τ.symm i) j,
         fun i => F.val.2.1 (τ.symm i),
         fun j => (F.val.2.2 j).comp τ.symm.bijective⟩
      left_inv := fun L => by
        apply Subtype.ext
        funext i j
        change L.val (zeroRow L ((zeroRow L).symm i)) j = L.val i j
        simp
      right_inv := fun ⟨τ, F⟩ => by
        let L : LatinSquare n :=
          ⟨fun i j => F.val.val (τ.symm i) j,
           fun i => F.val.2.1 (τ.symm i),
           fun j => (F.val.2.2 j).comp τ.symm.bijective⟩
        have hzr : zeroRow L = τ := by
          apply Equiv.ext
          intro j
          apply (L.2.2 j).1
          change L.val (zeroRow L j) j = L.val (τ j) j
          rw [hzeroRow L j]
          change 0 = F.val.val (τ.symm (τ j)) j
          rw [Equiv.symm_apply_apply]
          exact Fin.ext (F.2 j).symm
        apply Prod.ext hzr
        apply Subtype.ext
        apply Subtype.ext
        funext i j
        change F.val.val (τ.symm (zeroRow L i)) j = F.val.val i j
        rw [hzr, Equiv.symm_apply_apply] }
  have hs : ∀ L : LatinSquare n, sign (E L).2.val = sign L := fun L =>
    latin_sign_of_reindex he L (toFD L).val (zeroRow L) 1 (fun _ _ => rfl)
  have hc1 := signed_card_of_prod_equiv E sign (fun F : FD => sign F.val) hs s
  have hc2 := card_all_eq_mul_reduced he s
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hperm] at hc1
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (hc1.symm.trans hc2)

theorem fdls_signed_diff_eq {n : ℕ} [NeZero n] (he : Even n) :
    let FD := {L : LatinSquare n // ∀ i : Fin n, (L.val i i).val = 0}
    let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    (Nat.card {L : FD // sign L.val = 1} : ℤ) - (Nat.card {L : FD // sign L.val = -1} : ℤ) =
      ((n - 1).factorial : ℤ) *
        ((Nat.card {L : R // sign L.val = 1} : ℤ) - (Nat.card {L : R // sign L.val = -1} : ℤ)) := by
  dsimp only
  rw [fdls_card_eq_mul_reduced he 1, fdls_card_eq_mul_reduced he (-1)]
  push_cast
  ring

theorem fdls_signed_ne_iff_reduced_ne {n : ℕ} [NeZero n] (he : Even n) :
    let FD := {L : LatinSquare n // ∀ i : Fin n, (L.val i i).val = 0}
    let R := {L : LatinSquare n // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    Nat.card {L : FD // sign L.val = 1} ≠ Nat.card {L : FD // sign L.val = -1} ↔
      Nat.card {L : R // sign L.val = 1} ≠ Nat.card {L : R // sign L.val = -1} := by
  dsimp only
  rw [fdls_card_eq_mul_reduced he 1, fdls_card_eq_mul_reduced he (-1)]
  exact (mul_right_injective₀ (Nat.factorial_ne_zero (n - 1))).ne_iff

/-! ### Section 4: Drisko's (1998) prime-order theorem (`AT(p) ≡ (-1)^((p - 1) / 2) (mod p)`) -/

private lemma unit_pow_odd (u : ℤˣ) {p : ℕ} (hodd : Odd p) : u ^ p = u := by
  rcases hodd with ⟨k, rfl⟩
  rw [pow_add, pow_mul, pow_one, sq, Int.units_mul_self, one_pow, one_mul]

private lemma sign_addLeft_zmod {p : ℕ} [NeZero p] (hodd : Odd p) (a : ZMod p) :
    Equiv.Perm.sign (Equiv.addLeft a) = 1 := by
  have hpow : (Equiv.addLeft a) ^ p = 1 := by
    apply Equiv.ext
    intro x
    have hiter : ∀ k : ℕ, ((Equiv.addLeft a) ^ k) x = (k : ZMod p) * a + x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change a + ((Equiv.addLeft a) ^ k) x = _
        rw [ih]
        push_cast
        ring
    rw [hiter p, ZMod.natCast_self, zero_mul, zero_add]
    rfl
  have hs : (Equiv.Perm.sign (Equiv.addLeft a)) ^ p = 1 := by
    rw [← map_pow, hpow, map_one]
  rwa [unit_pow_odd _ hodd] at hs

private lemma sign_neg_zmod {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p) :
    Equiv.Perm.sign (Equiv.neg (ZMod p)) = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
  have hp2 : 2 < p := by
    have h1 := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hstep : ∀ r : ℕ, r ≤ (p - 1) / 2 →
      ∃ σ : Equiv.Perm (ZMod p),
        Equiv.Perm.sign σ = (-1 : ℤˣ) ^ r ∧
        ∀ x : ZMod p, σ x = if (1 ≤ x.val ∧ x.val ≤ r) ∨ p - r ≤ x.val then -x else x := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, by simp, fun x => ?_⟩
      have hlt : x.val < p := x.val_lt
      have hcond : ¬ ((1 ≤ x.val ∧ x.val ≤ 0) ∨ p - 0 ≤ x.val) := by omega
      rw [if_neg hcond]
      rfl
    | succ r ih =>
      intro hr
      obtain ⟨σ, hsign, hσ⟩ := ih (by omega)
      let a : ZMod p := ((r + 1 : ℕ) : ZMod p)
      let b : ZMod p := -a
      have ha_val : a.val = r + 1 := ZMod.val_natCast_of_lt (by omega)
      have hb_val : b.val = p - (r + 1) := by
        have ha_ne : a ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [ha_val, ZMod.val_zero] at this
          omega
        rw [show b = -a from rfl, ZMod.neg_val, if_neg ha_ne, ha_val]
      have hab : a ≠ b := by
        intro h
        have := congrArg ZMod.val h
        rw [ha_val, hb_val] at this
        omega
      refine ⟨Equiv.swap a b * σ, ?_, fun x => ?_⟩
      · rw [map_mul, Equiv.Perm.sign_swap hab, hsign, pow_succ']
      · rw [Equiv.Perm.mul_apply]
        have hxlt : x.val < p := x.val_lt
        by_cases hxa : x = a
        · subst hxa
          have h1 : ¬ ((1 ≤ a.val ∧ a.val ≤ r) ∨ p - r ≤ a.val) := by omega
          have h2 : (1 ≤ a.val ∧ a.val ≤ r + 1) ∨ p - (r + 1) ≤ a.val := by omega
          rw [hσ a, if_neg h1, if_pos h2, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            have h1 : ¬ ((1 ≤ b.val ∧ b.val ≤ r) ∨ p - r ≤ b.val) := by omega
            have h2 : (1 ≤ b.val ∧ b.val ≤ r + 1) ∨ p - (r + 1) ≤ b.val := by omega
            rw [hσ b, if_neg h1, if_pos h2, Equiv.swap_apply_right]
            exact (neg_neg a).symm
          · have hxa_v : x.val ≠ r + 1 := fun hv => hxa (ZMod.val_injective p (hv.trans ha_val.symm))
            have hxb_v : x.val ≠ p - (r + 1) := fun hv => hxb (ZMod.val_injective p (hv.trans hb_val.symm))
            have hiff : ((1 ≤ x.val ∧ x.val ≤ r) ∨ p - r ≤ x.val) ↔
                ((1 ≤ x.val ∧ x.val ≤ r + 1) ∨ p - (r + 1) ≤ x.val) := by omega
            have hσa : σ x ≠ a := by
              rw [hσ x]
              split_ifs with hc
              · intro hneg
                have : x = b := by
                  calc x = -(-x) := (neg_neg x).symm
                    _ = -a := congrArg Neg.neg hneg
                exact hxb this
              · exact hxa
            have hσb : σ x ≠ b := by
              rw [hσ x]
              split_ifs with hc
              · intro hneg
                have : x = a := by
                  calc x = -(-x) := (neg_neg x).symm
                    _ = -b := congrArg Neg.neg hneg
                    _ = a := neg_neg a
                exact hxa this
              · exact hxb
            rw [Equiv.swap_apply_of_ne_of_ne hσa hσb, hσ x]
            exact if_congr hiff rfl rfl
  obtain ⟨σ, hsign, hσ⟩ := hstep ((p - 1) / 2) le_rfl
  have hEq : σ = Equiv.neg (ZMod p) := by
    apply Equiv.ext
    intro x
    rw [hσ x]
    change (if (1 ≤ x.val ∧ x.val ≤ (p - 1) / 2) ∨ p - (p - 1) / 2 ≤ x.val then -x else x) = -x
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun hv => hx0 (ZMod.val_injective p (hv.trans ZMod.val_zero.symm))
      have hlt : x.val < p := x.val_lt
      have hcond : (1 ≤ x.val ∧ x.val ≤ (p - 1) / 2) ∨ p - (p - 1) / 2 ≤ x.val := by
        rcases hodd with ⟨k, hk⟩
        omega
      rw [if_pos hcond]
  rwa [← hEq]

theorem drisko_prime_order (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    let FDp := {L : LatinSquare p // ∀ i : Fin p, (L.val i i).val = 0}
    (((Nat.card {L : FDp // sign L.val = 1} : ℤ) -
        (Nat.card {L : FDp // sign L.val = -1} : ℤ)) ≡
      (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) [ZMOD (p : ℤ)]) ∧
    Nat.card {L : FDp // sign L.val = 1} ≠ Nat.card {L : FDp // sign L.val = -1} := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let FDp := {L : LatinSquare p // ∀ i : Fin p, (L.val i i).val = 0}
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => by simp }
  have he0 : e 0 = 0 := by simp [e]
  have he0_symm : e.symm 0 = 0 := by
    apply e.injective; rw [Equiv.apply_symm_apply, he0]
  have he_val : ∀ i : Fin p, (e i).val = i.val := fun i => ZMod.val_natCast_of_lt i.isLt
  have hes_val : ∀ z : ZMod p, (e.symm z).val = z.val := fun _ => rfl
  let shift (k : ZMod p) : Equiv.Perm (Fin p) := e.trans ((Equiv.addLeft k).trans e.symm)
  have hshift_zero : shift 0 = 1 := by
    apply Equiv.ext; intro i; simp [shift]
  have hshift_add : ∀ k₁ k₂ : ZMod p, ∀ i : Fin p,
      shift k₁ (shift k₂ i) = shift (k₁ + k₂) i := by
    intro k₁ k₂ i
    simp [shift]
  have hshift_sign : ∀ k : ZMod p, Equiv.Perm.sign (shift k) = 1 := by
    intro k
    have hconj : shift k = e.symm.permCongr (Equiv.addLeft k) := by
      apply Equiv.ext; intro i; simp [shift, Equiv.permCongr_apply]
    rw [hconj, Equiv.Perm.sign_permCongr, sign_addLeft_zmod hodd k]
  let act (k : ZMod p) (L : FDp) : FDp :=
    ⟨⟨fun i j => L.val.val (shift k i) (shift k j),
      fun i => (L.val.2.1 (shift k i)).comp (shift k).bijective,
      fun j => (L.val.2.2 (shift k j)).comp (shift k).bijective⟩,
     fun i => L.2 (shift k i)⟩
  have hact_zero : ∀ L : FDp, act 0 L = L := fun L => by
    apply Subtype.ext; apply Subtype.ext; funext i j
    change L.val.val (shift 0 i) (shift 0 j) = L.val.val i j
    rw [hshift_zero]; rfl
  have hact_add : ∀ k₁ k₂ : ZMod p, ∀ L : FDp, act k₁ (act k₂ L) = act (k₁ + k₂) L :=
    fun k₁ k₂ L => by
      apply Subtype.ext; apply Subtype.ext; funext i j
      change L.val.val (shift k₂ (shift k₁ i)) (shift k₂ (shift k₁ j)) =
        L.val.val (shift (k₁ + k₂) i) (shift (k₁ + k₂) j)
      rw [hshift_add, hshift_add, add_comm k₂ k₁]
  have hact_sign : ∀ k : ZMod p, ∀ L : FDp, sign (act k L).val = sign L.val := by
    intro k L
    let row (M : LatinSquare p) (i : Fin p) := Equiv.ofBijective _ (M.2.1 i)
    let col (M : LatinSquare p) (j : Fin p) := Equiv.ofBijective _ (M.2.2 j)
    have hrow (i) : row (act k L).val i = (shift k).trans (row L.val (shift k i)) :=
      Equiv.ext (fun _ => rfl)
    have hcol (j) : col (act k L).val j = (shift k).trans (col L.val (shift k j)) :=
      Equiv.ext (fun _ => rfl)
    change (∏ i, Equiv.Perm.sign (row (act k L).val i)) *
        (∏ j, Equiv.Perm.sign (col (act k L).val j)) =
      (∏ i, Equiv.Perm.sign (row L.val i)) * (∏ j, Equiv.Perm.sign (col L.val j))
    simp_rw [hrow, hcol, Equiv.Perm.sign_trans, hshift_sign k, mul_one]
    rw [Equiv.prod_comp (shift k) (fun i => Equiv.Perm.sign (row L.val i)),
      Equiv.prod_comp (shift k) (fun j => Equiv.Perm.sign (col L.val j))]
  have hact_inj : ∀ L : FDp, act 1 L ≠ L → Function.Injective (fun k : ZMod p => act k L) := by
    intro L hne k₁ k₂ heq
    dsimp only at heq
    by_contra hkne
    let d : ZMod p := k₁ - k₂
    have hd : d ≠ 0 := sub_ne_zero.mpr hkne
    have hfix_d : act d L = L := by
      calc act d L = act (-k₂ + k₁) L := by rw [show d = -k₂ + k₁ by ring]
        _ = act (-k₂) (act k₁ L) := (hact_add (-k₂) k₁ L).symm
        _ = act (-k₂) (act k₂ L) := by rw [heq]
        _ = act (-k₂ + k₂) L := hact_add (-k₂) k₂ L
        _ = act 0 L := by rw [neg_add_cancel]
        _ = L := hact_zero L
    have hmul : ∀ t : ℕ, act ((t : ZMod p) * d) L = L := by
      intro t
      induction t with
      | zero => simpa using hact_zero L
      | succ t ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← hact_add, hfix_d, ih]
    have h1 := hmul (d⁻¹).val
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hd] at h1
    exact hne h1
  have : Finite (LatinSquare p) :=
    Finite.of_injective (fun L : LatinSquare p => L.val) (fun _ _ h => Subtype.ext h)
  let : Fintype FDp := Fintype.ofFinite FDp
  -- Non-fixed orbits all have size p, so p divides the number of non-fixed squares of each sign.
  have hdvd_nonfix : ∀ s : ℤˣ,
      p ∣ (Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = s).card := by
    intro s
    let S := Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = s
    let orb (L : FDp) : Finset FDp := Finset.univ.image (fun k : ZMod p => act k L)
    have horb_mem : ∀ L ∈ S, ∀ x ∈ orb L, x ∈ S := by
      intro L hL x hx
      rcases Finset.mem_filter.mp hL with ⟨_, hne, hsign⟩
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hfix
        have : act 1 L = L := by
          calc act 1 L = act (-k) (act k (act 1 L)) := by
                rw [hact_add, neg_add_cancel, hact_zero]
            _ = act (-k) (act 1 (act k L)) := by
                rw [hact_add k 1, add_comm k 1, ← hact_add 1 k]
            _ = act (-k) (act k L) := by rw [hfix]
            _ = L := by rw [hact_add, neg_add_cancel, hact_zero]
        exact hne this
      · rw [hact_sign]; exact hsign
    have horb_eq : ∀ L₁ L₂ : FDp, ∀ x, x ∈ orb L₁ → x ∈ orb L₂ → orb L₁ = orb L₂ := by
      intro L₁ L₂ x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨k₂, _, hk⟩
      have hL2 : L₂ = act (k₁ - k₂) L₁ := by
        calc L₂ = act (-k₂) (act k₂ L₂) := by rw [hact_add, neg_add_cancel, hact_zero]
          _ = act (-k₂) (act k₁ L₁) := by rw [hk]
          _ = act (k₁ - k₂) L₁ := by rw [hact_add, show -k₂ + k₁ = k₁ - k₂ by ring]
      ext y
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k - (k₁ - k₂), ?_⟩
        rw [hL2, hact_add, sub_add_cancel]
      · rintro ⟨k, rfl⟩
        refine ⟨k + (k₁ - k₂), ?_⟩
        rw [hL2, hact_add]
    let O : Finset (Finset FDp) := S.image orb
    have hbi : O.biUnion id = S := by
      ext x
      simp only [O, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨L, hL, rfl⟩, hx⟩
        exact horb_mem L hL x hx
      · intro hx
        exact ⟨orb x, ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hact_zero x⟩⟩
    have hdisj : Set.PairwiseDisjoint (O : Set (Finset FDp)) id := by
      intro A hA B hB hAB
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hA with ⟨L₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨L₂, _, rfl⟩
      exact hAB (horb_eq L₁ L₂ x hxA hxB)
    have hcard_orb : ∀ A ∈ O, A.card = p := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨L, hL, rfl⟩
      have hne := (Finset.mem_filter.mp hL).2.1
      rw [Finset.card_image_of_injective _ (hact_inj L hne), Finset.card_univ, ZMod.card]
    have hcardS : S.card = O.card * p := by
      rw [← hbi, Finset.card_biUnion hdisj]
      calc ∑ A ∈ O, A.card = ∑ _A ∈ O, p := Finset.sum_congr rfl hcard_orb
        _ = O.card * p := by simp
    exact ⟨O.card, by rw [hcardS, mul_comm]⟩
  -- Fixed points correspond bijectively to `{f : Perm (ZMod p) // f 0 = 0}`, all of sign `(-1)^((p-1)/2)`.
  let FixType := {L : FDp // act 1 L = L}
  have hfix_diff : ∀ L : FixType, ∀ i j : Fin p,
      L.1.val.val i j = L.1.val.val (e.symm (e i - e j)) 0 := by
    intro L i j
    have hstep : ∀ t : ℕ, ∀ x y : Fin p,
        L.1.val.val (shift (t : ZMod p) x) (shift (t : ZMod p) y) = L.1.val.val x y := by
      intro t
      induction t with
      | zero => intro x y; simp [hshift_zero]
      | succ t ih =>
        intro x y
        have h1 : ∀ a b, L.1.val.val (shift 1 a) (shift 1 b) = L.1.val.val a b := fun a b => by
          have := congrArg (fun M : FDp => M.val.val a b) L.2
          exact this
        calc L.1.val.val (shift ((t + 1 : ℕ) : ZMod p) x) (shift ((t + 1 : ℕ) : ZMod p) y)
            = L.1.val.val (shift 1 (shift (t : ZMod p) x)) (shift 1 (shift (t : ZMod p) y)) := by
              rw [hshift_add, hshift_add, Nat.cast_succ, add_comm]
          _ = L.1.val.val (shift (t : ZMod p) x) (shift (t : ZMod p) y) := h1 _ _
          _ = L.1.val.val x y := ih x y
    have hk := hstep (-e j).val i j
    rw [ZMod.natCast_zmod_val] at hk
    have hsi : shift (-e j) i = e.symm (e i - e j) := by
      simp [shift, sub_eq_add_neg, add_comm]
    have hsj : shift (-e j) j = 0 := by
      simp [shift, he0_symm]
    rw [hsi, hsj] at hk
    exact hk.symm
  let fixEquiv : FixType ≃ {f : Equiv.Perm (ZMod p) // f 0 = 0} :=
    { toFun := fun L =>
        ⟨e.symm.trans ((Equiv.ofBijective _ (L.1.val.2.2 0)).trans e), by
          change e (L.1.val.val (e.symm 0) 0) = 0
          rw [he0_symm]
          have h0 : L.1.val.val 0 0 = 0 := Fin.ext (L.1.2 0)
          rw [h0, he0]⟩
      invFun := fun f =>
        ⟨⟨⟨fun i j => e.symm (f.1 (e i - e j)),
          fun i => by
            have hbi : Function.Bijective (fun j : Fin p => e i - e j) := by
              have hfun : (fun j : Fin p => e i - e j) =
                  ((Equiv.addLeft (e i)) ∘ (Equiv.neg (ZMod p))) ∘ e := by
                funext j; simp [sub_eq_add_neg]
              rw [hfun]
              exact ((Equiv.addLeft (e i)).bijective.comp (Equiv.neg (ZMod p)).bijective).comp e.bijective
            exact (e.symm.bijective.comp f.1.bijective).comp hbi,
          fun j => by
            have hbi : Function.Bijective (fun i : Fin p => e i - e j) := by
              have hfun : (fun i : Fin p => e i - e j) =
                  (Equiv.addRight (-e j)) ∘ e := by
                funext i; simp [sub_eq_add_neg]
              rw [hfun]
              exact (Equiv.addRight (-e j)).bijective.comp e.bijective
            exact (e.symm.bijective.comp f.1.bijective).comp hbi⟩,
         fun i => by
           change (e.symm (f.1 (e i - e i))).val = 0
           rw [sub_self, f.2, hes_val, ZMod.val_zero]⟩,
         by
           apply Subtype.ext; apply Subtype.ext; funext i j
           change e.symm (f.1 (e (shift 1 i) - e (shift 1 j))) = e.symm (f.1 (e i - e j))
           simp [shift]⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i j
        change e.symm (e (L.1.val.val (e.symm (e i - e j)) 0)) = L.1.val.val i j
        rw [Equiv.symm_apply_apply]
        exact (hfix_diff L i j).symm
      right_inv := fun f => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change e (e.symm (f.1 (e (e.symm x) - e 0))) = f.1 x
        rw [he0, sub_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hfix_sign : ∀ L : FixType, sign L.1.val = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
    intro L
    let f := (fixEquiv L).1
    have hLij : ∀ i j : Fin p, L.1.val.val i j = e.symm (f (e i - e j)) := fun i j => by
      have h := congrArg (fun M : FixType => M.1.val.val i j) (fixEquiv.left_inv L)
      exact h.symm
    let row (i : Fin p) : Equiv.Perm (Fin p) := Equiv.ofBijective _ (L.1.val.2.1 i)
    let col (j : Fin p) : Equiv.Perm (Fin p) := Equiv.ofBijective _ (L.1.val.2.2 j)
    have hrow : ∀ i : Fin p,
        row i = e.symm.permCongr ((Equiv.neg (ZMod p)).trans ((Equiv.addLeft (e i)).trans f)) := by
      intro i
      apply Equiv.ext; intro j
      change L.1.val.val i j = e.symm (f (e i + -(e j)))
      rw [hLij i j, sub_eq_add_neg]
    have hcol : ∀ j : Fin p,
        col j = e.symm.permCongr ((Equiv.addLeft (-e j)).trans f) := by
      intro j
      apply Equiv.ext; intro i
      change L.1.val.val i j = e.symm (f (-e j + e i))
      rw [hLij i j, sub_eq_add_neg, add_comm]
    change (∏ i, Equiv.Perm.sign (row i)) * (∏ j, Equiv.Perm.sign (col j)) =
      (-1 : ℤˣ) ^ ((p - 1) / 2)
    simp_rw [hrow, hcol, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_trans,
      sign_addLeft_zmod hodd, sign_neg_zmod hp hodd, mul_one]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, unit_pow_odd _ hodd, unit_pow_odd _ hodd]
    calc Equiv.Perm.sign f * (-1 : ℤˣ) ^ ((p - 1) / 2) * Equiv.Perm.sign f
        = (Equiv.Perm.sign f * Equiv.Perm.sign f) * (-1 : ℤˣ) ^ ((p - 1) / 2) := by ac_rfl
      _ = (-1 : ℤˣ) ^ ((p - 1) / 2) := by rw [Int.units_mul_self, one_mul]
  have hfix_card : Fintype.card FixType = (p - 1).factorial := by
    have h1 : Nat.card FixType = Nat.card {f : Equiv.Perm (ZMod p) // f 0 = 0} :=
      Nat.card_congr fixEquiv
    let e2 : {f : Equiv.Perm (ZMod p) // f 0 = 0} ≃ {a : Equiv.Perm (Fin p) // a 0 = 0} :=
      { toFun := fun f => ⟨e.symm.permCongr f.1, by simp [Equiv.permCongr_apply, he0, f.2, he0_symm]⟩
        invFun := fun a => ⟨e.permCongr a.1, by simp [Equiv.permCongr_apply, he0_symm, a.2, he0]⟩
        left_inv := fun f => by apply Subtype.ext; apply Equiv.ext; intro x; simp [Equiv.permCongr_apply]
        right_inv := fun a => by apply Subtype.ext; apply Equiv.ext; intro i; simp [Equiv.permCongr_apply] }
    rw [← Nat.card_eq_fintype_card, h1, Nat.card_congr e2, card_perm_fix_zero p]
  -- Combine fixed and non-fixed contributions modulo p.
  have hsum_eq :
      (Nat.card {L : FDp // sign L.val = 1} : ℤ) - (Nat.card {L : FDp // sign L.val = -1} : ℤ) =
        ∑ L : FDp, (sign L.val : ℤ) := by
    have hsplit : ∑ L : FDp, (sign L.val : ℤ) =
        (∑ _L ∈ Finset.univ.filter (fun L : FDp => sign L.val = 1), (1 : ℤ)) +
        (∑ _L ∈ Finset.univ.filter (fun L : FDp => sign L.val = -1), (-1 : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun L : FDp => sign L.val = 1)]
      congr 1
      · exact Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]; rfl
      · have hfilt : Finset.univ.filter (fun L : FDp => ¬ sign L.val = 1) =
            Finset.univ.filter (fun L : FDp => sign L.val = -1) := by
          ext L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Int.units_eq_one_or (sign L.val) with h | h <;> simp [h]
        rw [hfilt]
        exact Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]; rfl
    rw [hsplit]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  have hsum_split : ∑ L : FDp, (sign L.val : ℤ) =
      ((-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ)) +
      (((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1).card : ℤ) -
       ((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1).card : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun L : FDp => act 1 L = L)]
    congr 1
    · calc ∑ L ∈ Finset.univ.filter (fun L : FDp => act 1 L = L), (sign L.val : ℤ)
          = ∑ L : FixType, (sign L.1.val : ℤ) :=
            Finset.sum_subtype (Finset.univ.filter fun L : FDp => act 1 L = L)
              (fun _ => by simp) (fun L => (sign L.val : ℤ))
        _ = ∑ _L : FixType, (-1 : ℤ) ^ ((p - 1) / 2) := by
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [hfix_sign L]
            simp [Units.val_pow_eq_pow_val]
        _ = (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, hfix_card, nsmul_eq_mul, mul_comm]
    · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun L : FDp => ¬ act 1 L = L) (fun L : FDp => sign L.val = 1)]
      have hf1 : (Finset.univ.filter fun L : FDp => ¬ act 1 L = L).filter (fun L => sign L.val = 1) =
          Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1 := by
        ext L; simp [Finset.mem_filter]
      have hf2 : (Finset.univ.filter fun L : FDp => ¬ act 1 L = L).filter (fun L => ¬ sign L.val = 1) =
          Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1 := by
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Int.units_eq_one_or (sign L.val) with h | h <;> simp [h]
      rw [hf1, hf2]
      have hs1 : ∑ L ∈ Finset.univ.filter (fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1),
          (sign L.val : ℤ) =
          ((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1).card : ℤ) := by
        calc _ = ∑ _L ∈ Finset.univ.filter (fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1), (1 : ℤ) :=
              Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2.2]; rfl
          _ = _ := by simp
      have hs2 : ∑ L ∈ Finset.univ.filter (fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1),
          (sign L.val : ℤ) =
          -((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1).card : ℤ) := by
        calc _ = ∑ _L ∈ Finset.univ.filter (fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1), (-1 : ℤ) :=
              Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2.2]; rfl
          _ = _ := by simp
      rw [hs1, hs2, sub_eq_add_neg]
  have hmod :
      ((Nat.card {L : FDp // sign L.val = 1} : ℤ) -
          (Nat.card {L : FDp // sign L.val = -1} : ℤ)) ≡
        (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) [ZMOD (p : ℤ)] := by
    rw [hsum_eq, hsum_split, Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hsub : ((-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) +
        (((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1).card : ℤ) -
         ((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1).card : ℤ))) -
        (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) =
        ((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = 1).card : ℤ) -
        ((Finset.univ.filter fun L : FDp => act 1 L ≠ L ∧ sign L.val = -1).card : ℤ) := by ring
    rw [hsub, Int.emod_eq_zero_of_dvd]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr (hdvd_nonfix 1))
      (Int.natCast_dvd_natCast.mpr (hdvd_nonfix (-1)))
  refine ⟨hmod, ?_⟩
  intro heq
  have h0 : (0 : ℤ) ≡ (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) [ZMOD (p : ℤ)] := by
    rw [heq, sub_self] at hmod
    exact hmod
  have hdvd : (p : ℤ) ∣ (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).factorial : ℤ) := by
    exact (Int.modEq_zero_iff_dvd.mp h0.symm)
  have hdvd_fac : (p : ℤ) ∣ ((p - 1).factorial : ℤ) := by
    have hu : IsUnit ((-1 : ℤ) ^ ((p - 1) / 2)) :=
      (isUnit_one.neg).pow ((p - 1) / 2)
    exact (hu.dvd_mul_left).mp hdvd
  have hnat : p ∣ (p - 1).factorial := Int.natCast_dvd_natCast.mp hdvd_fac
  have hle : p ≤ p - 1 := (hp.dvd_factorial).mp hnat
  have hp_pos : 0 < p := hp.pos
  omega

/-! ### Section 5: Multilinear determinant-power coefficient and Rademacher polarization -/

private lemma det_pow_expand (n : ℕ) :
    (Matrix.of fun i j : Fin n =>
        (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℤ)).det ^ n =
      ∑ f : Fin n → Equiv.Perm (Fin n),
        MvPolynomial.monomial (∑ k : Fin n, ∑ j : Fin n, Finsupp.single (f k j, j) 1)
          (∏ k : Fin n, (Equiv.Perm.sign (f k) : ℤ)) := by
  let XMat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  calc XMat.det ^ n
      = ∏ _k : Fin n, ∑ σ : Equiv.Perm (Fin n),
          MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin n, XMat (σ j) j := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.det_apply']
        congr 1
    _ = ∑ f : Fin n → Equiv.Perm (Fin n), ∏ k : Fin n,
          (MvPolynomial.C (Equiv.Perm.sign (f k) : ℤ) * ∏ j : Fin n, XMat (f k j) j) :=
        Fintype.prod_sum _
    _ = ∑ f : Fin n → Equiv.Perm (Fin n),
          MvPolynomial.monomial (∑ k : Fin n, ∑ j : Fin n, Finsupp.single (f k j, j) 1)
            (∏ k : Fin n, (Equiv.Perm.sign (f k) : ℤ)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]
        have hmon : ∏ k : Fin n, ∏ j : Fin n, XMat (f k j) j =
            MvPolynomial.monomial (∑ k : Fin n, ∑ j : Fin n, Finsupp.single (f k j, j) 1) 1 := by
          have hinner : ∀ k : Fin n, ∏ j : Fin n, XMat (f k j) j =
              MvPolynomial.monomial (∑ j : Fin n, Finsupp.single (f k j, j) 1) 1 := fun k => by
            simpa [XMat, MvPolynomial.X] using
              (MvPolynomial.monomial_sum_one (R := ℤ) (Finset.univ : Finset (Fin n))
                (fun j => Finsupp.single (f k j, j) 1)).symm
          simp_rw [hinner]
          exact (MvPolynomial.monomial_sum_one (R := ℤ) (Finset.univ : Finset (Fin n))
            (fun k => ∑ j : Fin n, Finsupp.single (f k j, j) 1)).symm
        rw [hmon, ← map_prod, MvPolynomial.C_mul_monomial, mul_one]

theorem det_pow_coeff_eq_signed_count (n : ℕ) :
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin n × Fin n => 1))
      ((Matrix.of fun i j : Fin n =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℤ)).det ^ n) =
      (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) : ℤ) *
        ((Nat.card {L : LatinSquare n // sign L = 1} : ℤ) -
         (Nat.card {L : LatinSquare n // sign L = -1} : ℤ)) := by
  classical
  let oneM : (Fin n × Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  let TupleType := {f : Fin n → Equiv.Perm (Fin n) // ∀ j : Fin n, Function.Bijective fun k => f k j}
  let latinEquiv : TupleType ≃ LatinSquare n :=
    { toFun := fun f =>
        ⟨fun i j => (Equiv.ofBijective _ (f.2 j)).symm i,
         fun i => by
           refine Finite.injective_iff_bijective.mp fun j₁ j₂ h => ?_
           set k := (Equiv.ofBijective _ (f.2 j₁)).symm i
           have h1 : f.1 k j₁ = i := (Equiv.ofBijective _ (f.2 j₁)).apply_symm_apply i
           have h2 : f.1 k j₂ = i := by
             dsimp only at h
             have := (Equiv.ofBijective _ (f.2 j₂)).apply_symm_apply i
             rwa [← h] at this
           exact (f.1 k).injective (h1.trans h2.symm),
         fun j => (Equiv.ofBijective _ (f.2 j)).symm.bijective⟩
      invFun := fun ⟨L, hL1, hL2⟩ =>
        ⟨fun k => Equiv.ofBijective
            (fun j => (Equiv.ofBijective (fun i => L i j) (hL2 j)).symm k) (by
          refine Finite.injective_iff_bijective.mp fun j₁ j₂ h => ?_
          set i := (Equiv.ofBijective (fun i => L i j₁) (hL2 j₁)).symm k
          have h1 : L i j₁ = k := (Equiv.ofBijective (fun i => L i j₁) (hL2 j₁)).apply_symm_apply k
          have h2 : L i j₂ = k := by
            have := (Equiv.ofBijective (fun i => L i j₂) (hL2 j₂)).apply_symm_apply k
            rwa [← h] at this
          exact (hL1 i).1 (h1.trans h2.symm)),
         fun j => by
           have heq : (fun k => (Equiv.ofBijective (fun i => L i j) (hL2 j)).symm k) =
               (Equiv.ofBijective (fun i => L i j) (hL2 j)).symm := rfl
           simp [heq]⟩
      left_inv := fun f => by
        apply Subtype.ext; funext k; apply Equiv.ext; intro j
        change (Equiv.ofBijective _ (Equiv.ofBijective _ (f.2 j)).symm.bijective).symm k = f.1 k j
        exact (Equiv.ofBijective _ (f.2 j)).symm.injective (by
          simp only [Equiv.ofBijective_apply_symm_apply]
          exact ((Equiv.ofBijective _ (f.2 j)).symm_apply_apply k).symm)
      right_inv := fun ⟨L, hL1, hL2⟩ => by
        apply Subtype.ext; funext i j
        let g : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => L i j) (hL2 j)
        let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun k => g.symm k) g.symm.bijective
        change e.symm i = L i j
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact (g.symm_apply_apply i).symm }
  have htuple_sign : ∀ f : TupleType,
      ∏ k : Fin n, Equiv.Perm.sign (f.1 k) =
        Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * sign (latinEquiv f) := by
    intro f
    have hL : ∀ k j, (latinEquiv f).val (f.1 k j) j = k := fun k j =>
      (Equiv.ofBijective _ (f.2 j)).symm_apply_apply k
    -- `f.1 k` maps column `j` to row `i`, so `(f.1 k).symm` maps row `i` to column `j` with `L(i, j) = k`.
    have hsym : ∀ k i, (latinEquiv f).val i ((f.1 k).symm i) = k := fun k i => by
      have h := hL k ((f.1 k).symm i)
      rwa [Equiv.apply_symm_apply] at h
    have h3 := three_way_sign_identity (latinEquiv f) (fun k => (f.1 k).symm) hsym
    have hsym_sign : ∀ k : Fin n, Equiv.Perm.sign (f.1 k).symm = Equiv.Perm.sign (f.1 k) := fun k => by
      change Equiv.Perm.sign (f.1 k)⁻¹ = Equiv.Perm.sign (f.1 k)
      rw [map_inv]
      exact inv_eq_of_mul_eq_one_right (Int.units_mul_self _)
    simp_rw [hsym_sign] at h3
    have hS2 : Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
        Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) = 1 := Int.units_mul_self _
    calc ∏ k : Fin n, Equiv.Perm.sign (f.1 k)
        = (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
            Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n))) *
            ∏ k : Fin n, Equiv.Perm.sign (f.1 k) := by rw [hS2, one_mul]
      _ = Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
            (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
              ∏ k : Fin n, Equiv.Perm.sign (f.1 k)) := mul_assoc _ _ _
      _ = Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * sign (latinEquiv f) := by rw [← h3]
  have hiff : ∀ f : Fin n → Equiv.Perm (Fin n),
      (∑ k : Fin n, ∑ j : Fin n, Finsupp.single (f k j, j) 1) = oneM ↔
        ∀ j : Fin n, Function.Bijective fun k => f k j := by
    intro f
    rw [Finsupp.ext_iff]
    have hterm : ∀ i j k j', (Finsupp.single (f k j', j') 1 : (Fin n × Fin n) →₀ ℕ) (i, j) =
        if j' = j ∧ f k j = i then 1 else 0 := by
      intro i j k j'
      rw [Finsupp.single_apply]
      by_cases hj' : j' = j
      · subst hj'; simp [Prod.ext_iff]
      · have : (f k j', j') ≠ (i, j) := fun h => hj' (congrArg Prod.snd h)
        simp [this, hj']
    have honeM : ∀ x : Fin n × Fin n, oneM x = 1 := fun _ => rfl
    constructor
    · intro h j
      refine Finite.surjective_iff_bijective.mp fun i => ?_
      have hij := h (i, j)
      simp only [Finsupp.finsetSum_apply, honeM] at hij
      simp_rw [hterm i j] at hij
      by_contra! hnone
      have : ∑ k : Fin n, ∑ j' : Fin n, (if j' = j ∧ f k j = i then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j' _ => by simp [hnone k]
      omega
    · intro hbij ⟨i, j⟩
      simp only [Finsupp.finsetSum_apply, honeM]
      simp_rw [hterm i j]
      obtain ⟨k0, hk0⟩ := (hbij j).2 i
      calc ∑ k : Fin n, ∑ j' : Fin n, (if j' = j ∧ f k j = i then (1 : ℕ) else 0)
          = ∑ k : Fin n, (if f k j = i then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl fun k _ => by by_cases hk : f k j = i <;> simp [hk]
        _ = 1 := by
            rw [Finset.sum_eq_single k0]
            · simp [hk0]
            · intro k _ hkne
              have : f k j ≠ i := fun h => hkne ((hbij j).1 (h.trans hk0.symm))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ k0) h
  change MvPolynomial.coeff oneM _ = _
  rw [det_pow_expand n, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, hiff]
  let : Fintype (LatinSquare n) := Fintype.ofEquiv _ latinEquiv
  calc ∑ f : Fin n → Equiv.Perm (Fin n),
        (if ∀ j : Fin n, Function.Bijective fun k => f k j then
          ∏ k : Fin n, (Equiv.Perm.sign (f k) : ℤ) else 0)
      = ∑ f : TupleType, ∏ k : Fin n, (Equiv.Perm.sign (f.1 k) : ℤ) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype
          (Finset.univ.filter fun f : Fin n → Equiv.Perm (Fin n) =>
            ∀ j : Fin n, Function.Bijective fun k => f k j)
          (fun _ => by simp)
          (fun f => ∏ k : Fin n, (Equiv.Perm.sign (f k) : ℤ))
    _ = ∑ f : TupleType,
          (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) : ℤ) *
            (sign (latinEquiv f) : ℤ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        have hs := congrArg (fun u : ℤˣ => (u : ℤ)) (htuple_sign f)
        simpa [Units.val_mul] using hs
    _ = (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) : ℤ) *
          ∑ L : LatinSquare n, (sign L : ℤ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv latinEquiv _ _ (fun _ => rfl)
    _ = (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) : ℤ) *
          ((Nat.card {L : LatinSquare n // sign L = 1} : ℤ) -
           (Nat.card {L : LatinSquare n // sign L = -1} : ℤ)) := by
        congr 1
        have hsplit : ∑ L : LatinSquare n, (sign L : ℤ) =
            (∑ _L ∈ Finset.univ.filter (fun L : LatinSquare n => sign L = 1), (1 : ℤ)) +
            (∑ _L ∈ Finset.univ.filter (fun L : LatinSquare n => sign L = -1), (-1 : ℤ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun L : LatinSquare n => sign L = 1)]
          congr 1
          · exact Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]; rfl
          · have hfilt : Finset.univ.filter (fun L : LatinSquare n => ¬ sign L = 1) =
                Finset.univ.filter (fun L : LatinSquare n => sign L = -1) := by
              ext L
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases Int.units_eq_one_or (sign L) with h | h <;> simp [h]
            rw [hfilt]
            exact Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]; rfl
        rw [hsplit]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]

theorem rademacher_det_pow_eq (n : ℕ) :
    ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
      (∏ i : Fin n, ∏ j : Fin n, (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ n =
      (2 : ℤ) ^ (n ^ 2) *
        MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm (fun _ : Fin n × Fin n => 1))
          ((Matrix.of fun i j : Fin n =>
              (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℤ)).det ^ n) := by
  let P : MvPolynomial (Fin n × Fin n) ℤ :=
    (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℤ)).det ^ n
  let oneM : (Fin n × Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have hdeg : ∀ d ∈ P.support, ∑ p : Fin n × Fin n, d p = n ^ 2 := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    have hex : ∃ f : Fin n → Equiv.Perm (Fin n),
        (∑ k : Fin n, ∑ j : Fin n, Finsupp.single (f k j, j) 1) = d := by
      by_contra! hnone
      have h0 : MvPolynomial.coeff d P = 0 := by
        dsimp only [P]
        rw [det_pow_expand n, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (hnone f)]
      exact hd h0
    rcases hex with ⟨f, rfl⟩
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ p : Fin n × Fin n,
          ∑ j : Fin n, (Finsupp.single (f k j, j) 1 : (Fin n × Fin n) →₀ ℕ) p
        = ∑ k : Fin n, ∑ j : Fin n,
          ∑ p : Fin n × Fin n, (Finsupp.single (f k j, j) 1 : (Fin n × Fin n) →₀ ℕ) p :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ _k : Fin n, ∑ _j : Fin n, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (f k j, j)]
          · simp
          · intro p _ hne; exact Finsupp.single_eq_of_ne hne
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = n ^ 2 := by simp [sq]
  have heval : ∀ A : Matrix (Fin n) (Fin n) ℤˣ,
      (Matrix.det (fun i j => (A i j : ℤ))) ^ n =
        ∑ d ∈ P.support, MvPolynomial.coeff d P *
          ∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p) := by
    intro A
    have h1 : MvPolynomial.eval (fun p : Fin n × Fin n => (A p.1 p.2 : ℤ)) P =
        (Matrix.det (fun i j => (A i j : ℤ))) ^ n := by
      dsimp only [P]
      rw [map_pow, RingHom.map_det]
      congr 1
      apply congrArg Matrix.det
      ext i j
      simp
    rw [← h1, MvPolynomial.eval_eq']
  have hsum_units : ∀ k : ℕ, ∑ u : ℤˣ, (u : ℤ) ^ (k + 1) = (1 : ℤ) ^ (k + 1) + (-1 : ℤ) ^ (k + 1) := by
    intro k
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact Int.units_eq_one_or u
    rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
    rfl
  have hinner : ∀ d : (Fin n × Fin n) →₀ ℕ,
      ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
        (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ)) *
          (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p)) =
        ∏ p : Fin n × Fin n, ((1 : ℤ) ^ (d p + 1) + (-1 : ℤ) ^ (d p + 1)) := by
    intro d
    let eM : Matrix (Fin n) (Fin n) ℤˣ ≃ (Fin n × Fin n → ℤˣ) :=
      { toFun := fun A p => A p.1 p.2
        invFun := fun g i j => g (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
          (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ)) *
            (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p))
        = ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
            ∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p + 1) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => by rw [pow_succ']
      _ = ∑ g : Fin n × Fin n → ℤˣ, ∏ p : Fin n × Fin n, (g p : ℤ) ^ (d p + 1) :=
          Fintype.sum_equiv eM _ _ (fun _ => rfl)
      _ = ∏ p : Fin n × Fin n, ∑ u : ℤˣ, (u : ℤ) ^ (d p + 1) :=
          (Fintype.prod_sum fun p (u : ℤˣ) => (u : ℤ) ^ (d p + 1)).symm
      _ = ∏ p : Fin n × Fin n, ((1 : ℤ) ^ (d p + 1) + (-1 : ℤ) ^ (d p + 1)) :=
          Finset.prod_congr rfl fun p _ => hsum_units (d p)
  have hvanish : ∀ d ∈ P.support, d ≠ oneM →
      ∏ p : Fin n × Fin n, ((1 : ℤ) ^ (d p + 1) + (-1 : ℤ) ^ (d p + 1)) = 0 := by
    intro d hd hne
    have hzero : ∃ p0 : Fin n × Fin n, d p0 = 0 := by
      by_contra! hpos
      have hge1 : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), 1 ≤ d p := fun p _ =>
        Nat.pos_of_ne_zero (hpos p)
      have hsum1 : ∑ p : Fin n × Fin n, (1 : ℕ) = ∑ p : Fin n × Fin n, d p := by
        rw [hdeg d hd]
        simp [sq]
      have hall1 := (Finset.sum_eq_sum_iff_of_le hge1).mp hsum1
      apply hne
      ext p
      exact (hall1 p (Finset.mem_univ p)).symm
    rcases hzero with ⟨p0, hp0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ p0) (by rw [hp0]; norm_num)
  have hone : ∏ p : Fin n × Fin n, ((1 : ℤ) ^ (oneM p + 1) + (-1 : ℤ) ^ (oneM p + 1)) =
      (2 : ℤ) ^ (n ^ 2) := by
    have hval : ∀ p : Fin n × Fin n, oneM p = 1 := fun _ => rfl
    simp_rw [hval]
    norm_num
    exact (sq n).symm
  calc ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
        (∏ i : Fin n, ∏ j : Fin n, (A i j : ℤ)) *
          (Matrix.det (fun i j => (A i j : ℤ))) ^ n
      = ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
          ∑ d ∈ P.support, MvPolynomial.coeff d P *
            ((∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ)) *
              (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p))) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [heval A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hprodA : (∏ i : Fin n, ∏ j : Fin n, (A i j : ℤ)) =
            ∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) :=
          (Fintype.prod_prod_type (fun p : Fin n × Fin n => (A p.1 p.2 : ℤ))).symm
        rw [hprodA]
        ring
    _ = ∑ d ∈ P.support, MvPolynomial.coeff d P *
          ∑ A : Matrix (Fin n) (Fin n) ℤˣ,
            (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ)) *
              (∏ p : Fin n × Fin n, (A p.1 p.2 : ℤ) ^ (d p)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ d ∈ P.support, MvPolynomial.coeff d P *
          ∏ p : Fin n × Fin n, ((1 : ℤ) ^ (d p + 1) + (-1 : ℤ) ^ (d p + 1)) := by
        refine Finset.sum_congr rfl fun d _ => by rw [hinner d]
    _ = (2 : ℤ) ^ (n ^ 2) * MvPolynomial.coeff oneM P := by
        by_cases hmem : oneM ∈ P.support
        · rw [Finset.sum_eq_single oneM]
          · rw [hone, mul_comm]
          · intro d hd hne; rw [hvanish d hd hne, mul_zero]
          · intro h; exact absurd hmem h
        · have hzero : MvPolynomial.coeff oneM P = 0 :=
            MvPolynomial.notMem_support_iff.mp hmem
          rw [hzero, mul_zero]
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : d ≠ oneM := fun h => hmem (h ▸ hd)
          rw [hvanish d hd hne, mul_zero]

/-! ### Section 6: Main three-way reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_opg_even_vs_odd_latin_squares_R1.H3 := by
  intro h1 h2 h3 m he hm hm2
  dsimp only
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  by_cases h2rp : ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p
  · rcases h2rp with ⟨r, p, hr, hp, hodd, hEq⟩
    have h26 : 26 ≤ 2 ^ r * p := hEq ▸ h3_ge_26 he hm hm2
    have hsub : 2 ^ r * p - 1 = m := by omega
    have hadd : 2 ^ r * p + 1 = m + 2 := by omega
    have hdr := drisko_prime_order p hp hodd
    have hfd_2rp := h1 r p hr hp hodd h26 (hsub ▸ hm) (hadd ▸ hm2) hdr.1 hdr.2
    have hcast : ∀ {a b : ℕ}, a = b →
        (Nat.card {L : {L : LatinSquare b // ∀ i : Fin b, (L.val i i).val = 0} // sign L.val = 1} ≠
         Nat.card {L : {L : LatinSquare b // ∀ i : Fin b, (L.val i i).val = 0} // sign L.val = -1}) →
        (Nat.card {L : {L : LatinSquare a // ∀ i : Fin a, (L.val i i).val = 0} // sign L.val = 1} ≠
         Nat.card {L : {L : LatinSquare a // ∀ i : Fin a, (L.val i i).val = 0} // sign L.val = -1}) := by
      rintro a _ rfl h; exact h
    exact (fdls_signed_ne_iff_reduced_ne he).mp (hcast hEq hfd_2rp)
  · by_cases hpp : IsPrimePow m ∨ IsPrimePow (m + 2)
    · have h50 : 50 ≤ m + 1 := h2_ge_50 he hm hm2 h2rp
      have hcoeff := h2 m h50 he hm hm2 h2rp hpp
      intro hred
      have hall := card_all_eq_of_card_reduced_eq he hred
      rw [det_pow_coeff_eq_signed_count, hall, sub_self, mul_zero] at hcoeff
      exact hcoeff rfl
    · rcases not_or.mp hpp with ⟨hpp1, hpp2⟩
      have h64 : 64 ≤ m + 1 := h3_rem_ge_64 he h2rp hpp1 hpp2
      have hrad := h3 m h64 he h2rp hpp1 hpp2
      intro hred
      have hall := card_all_eq_of_card_reduced_eq he hred
      rw [rademacher_det_pow_eq, det_pow_coeff_eq_signed_count, hall, sub_self, mul_zero, mul_zero] at hrad
      exact hrad rfl

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1
