import OMAStatements.S_arxiv_2610_41155

namespace OMA.R_arxiv_2610_41155_R1

open scoped BigOperators

/-! ### Hypotheses (cleared-denominator polynomial form over `MvPolynomial (Option (Fin (d + 1))) ℤ`)

All single-column shapes (`(lambda 0).val ≤ 1` for every `d ≥ 0`) and all partitions of weight
`d ≤ 2` are proved unconditionally below without using `H1`, `H2`, or `H3`. We also prove
unconditionally that `H2` only arises for `4 ≤ d` and `H3` only arises for `5 ≤ d`, and establish
the exact `↔` equivalence from `FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)` to
`MvPolynomial (Option (Fin (d + 1))) ℤ`.

* `H1`: Hook shapes (`3 ≤ d`, `2 ≤ (lambda 0).val`, `(lambda 1).val ≤ 1`), corresponding to
  Bhattacharya, Dai, Hou and Tong (arXiv:2610.41155), Theorem 1.1 / Theorem 6.1.
* `H2`: Two-column non-hook shapes (`4 ≤ d`, `(lambda 0).val = 2`, `2 ≤ (lambda 1).val`),
  corresponding to Bhattacharya, Dai, Hou and Tong (arXiv:2610.41155), Theorem 1.3 / Theorem 7.3.
* `H3`: Higher-width non-hook shapes (`5 ≤ d`, `3 ≤ (lambda 0).val`, `2 ≤ (lambda 1).val`),
  the open frontier of Conjecture 1.2.
-/

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    ∀ lambda ∈ parts, 2 ≤ (lambda 0).val → (lambda 1).val ≤ 1 →
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let T : MvPolynomial (Option (Fin (d + 1))) ℤ := MvPolynomial.X none
        let x : Fin (d + 1) → MvPolynomial (Option (Fin (d + 1))) ℤ :=
          fun i => MvPolynomial.X (some i)
        let norm : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∏ a : Fin (d + 1),
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
        let alt : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∑ sigma : Equiv.Perm (Fin (d + 1)),
            (Equiv.Perm.sign sigma : MvPolynomial (Option (Fin (d + 1))) ℤ) *
              (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (x (sigma i) - u * x (sigma j))
        alt lambda T * (∏ nu ∈ parts, norm nu (T + 1)) =
          norm lambda T * ∑ mu ∈ parts,
            (b mu).eval₂ (Int.castRingHom (MvPolynomial (Option (Fin (d + 1))) ℤ)) T *
              alt mu (T + 1) * (∏ nu ∈ parts.erase mu, norm nu (T + 1))

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    ∀ lambda ∈ parts, (lambda 0).val = 2 → 2 ≤ (lambda 1).val →
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let T : MvPolynomial (Option (Fin (d + 1))) ℤ := MvPolynomial.X none
        let x : Fin (d + 1) → MvPolynomial (Option (Fin (d + 1))) ℤ :=
          fun i => MvPolynomial.X (some i)
        let norm : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∏ a : Fin (d + 1),
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
        let alt : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∑ sigma : Equiv.Perm (Fin (d + 1)),
            (Equiv.Perm.sign sigma : MvPolynomial (Option (Fin (d + 1))) ℤ) *
              (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (x (sigma i) - u * x (sigma j))
        alt lambda T * (∏ nu ∈ parts, norm nu (T + 1)) =
          norm lambda T * ∑ mu ∈ parts,
            (b mu).eval₂ (Int.castRingHom (MvPolynomial (Option (Fin (d + 1))) ℤ)) T *
              alt mu (T + 1) * (∏ nu ∈ parts.erase mu, norm nu (T + 1))

def H3 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    ∀ lambda ∈ parts, 3 ≤ (lambda 0).val → 2 ≤ (lambda 1).val →
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let T : MvPolynomial (Option (Fin (d + 1))) ℤ := MvPolynomial.X none
        let x : Fin (d + 1) → MvPolynomial (Option (Fin (d + 1))) ℤ :=
          fun i => MvPolynomial.X (some i)
        let norm : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∏ a : Fin (d + 1),
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
        let alt : (Fin (d + 1) → Fin (d + 1)) → MvPolynomial (Option (Fin (d + 1))) ℤ →
            MvPolynomial (Option (Fin (d + 1))) ℤ := fun p u =>
          ∑ sigma : Equiv.Perm (Fin (d + 1)),
            (Equiv.Perm.sign sigma : MvPolynomial (Option (Fin (d + 1))) ℤ) *
              (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (x (sigma i) - u * x (sigma j))
        alt lambda T * (∏ nu ∈ parts, norm nu (T + 1)) =
          norm lambda T * ∑ mu ∈ parts,
            (b mu).eval₂ (Int.castRingHom (MvPolynomial (Option (Fin (d + 1))) ℤ)) T *
              alt mu (T + 1) * (∏ nu ∈ parts.erase mu, norm nu (T + 1))

/-! ### Section 1: Vandermonde sign algebra, denominator non-vanishing, symmetry, Schur specialization, and exact `MvPolynomial ℤ` equivalence -/

lemma filter_lt_eq_Ioi {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
  ext j
  simp

lemma vandermonde_prod_eq_sign_det {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (v i - v j)) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R)) * (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [filter_lt_eq_Ioi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

theorem vandermonde_prod_perm {R : Type*} [CommRing R] {n : ℕ}
    (y : Fin n → R) (sigma : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (sigma i) - y (sigma j))) =
      (Equiv.Perm.sign sigma : R) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (y i - y j) := by
  have hsub : Matrix.vandermonde (y ∘ sigma) = (Matrix.vandermonde y).submatrix sigma id := by
    ext i j
    simp [Matrix.vandermonde]
  calc
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (sigma i) - y (sigma j)))
      = (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R)) *
          (Matrix.vandermonde (y ∘ sigma)).det := vandermonde_prod_eq_sign_det (y ∘ sigma)
    _ = (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R)) *
          ((Equiv.Perm.sign sigma : R) * (Matrix.vandermonde y).det) := by
          rw [hsub, Matrix.det_permute]
    _ = (Equiv.Perm.sign sigma : R) *
          ((∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R)) * (Matrix.vandermonde y).det) := by
          ring
    _ = (Equiv.Perm.sign sigma : R) *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (y i - y j) := by
          rw [← vandermonde_prod_eq_sign_det y]

lemma units_int_cast_sq {R : Type*} [CommRing R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma mvPoly_int_to_functions_injective (n : ℕ) :
    Function.Injective
      ((algebraMap (MvPolynomial (Option (Fin n)) ℚ)
          (FractionRing (MvPolynomial (Option (Fin n)) ℚ))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))) := by
  exact (IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ)
    (FractionRing (MvPolynomial (Option (Fin n)) ℚ))).comp
      (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

lemma varAt_some_ne_zero {n : ℕ} (i : Fin n) :
    algebraMap (MvPolynomial (Option (Fin n)) ℚ)
      (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) (MvPolynomial.X (some i)) ≠ 0 := by
  intro h
  rw [← map_zero (algebraMap (MvPolynomial (Option (Fin n)) ℚ)
    (FractionRing (MvPolynomial (Option (Fin n)) ℚ)))] at h
  have h0 : (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ)
      (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) h
  have hev := congrArg (MvPolynomial.eval (fun _ : Option (Fin n) => (1 : ℚ))) h0
  simp at hev

lemma varAt_some_injective (n : ℕ) :
    Function.Injective (fun i : Fin n =>
      algebraMap (MvPolynomial (Option (Fin n)) ℚ)
        (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) (MvPolynomial.X (some i))) := by
  intro i j hij
  have hX : (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℚ) =
      MvPolynomial.X (some j) :=
    IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ)
      (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) hij
  have hev := congrArg (MvPolynomial.eval (fun o : Option (Fin n) =>
    match o with
    | none => (0 : ℚ)
    | some k => (k.val : ℚ))) hX
  simp only [MvPolynomial.eval_X] at hev
  exact Fin.ext (Nat.cast_injective hev)

lemma vandermonde_functions_ne_zero (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (algebraMap (MvPolynomial (Option (Fin n)) ℚ)
        (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) (MvPolynomial.X (some i)) -
      algebraMap (MvPolynomial (Option (Fin n)) ℚ)
        (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) (MvPolynomial.X (some j)))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_filter] at hj
  exact sub_ne_zero.mpr fun heq => (ne_of_lt hj.2) (varAt_some_injective n heq)

lemma qfact_norm_functions_ne_zero {n : ℕ} (part : Fin n → Fin n)
    (u_poly : MvPolynomial (Option (Fin n)) ℚ)
    (hu : 0 < MvPolynomial.eval (fun _ : Option (Fin n) => (1 : ℚ)) u_poly) :
    let u := algebraMap (MvPolynomial (Option (Fin n)) ℚ)
      (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) u_poly
    (∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k) ≠ 0 := by
  intro u
  have hpoly_pos : 0 < MvPolynomial.eval (fun _ : Option (Fin n) => (1 : ℚ))
      (∏ a : Fin n,
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), u_poly ^ k) := by
    rw [map_prod]
    refine Finset.prod_pos fun a _ => ?_
    rw [map_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_pos (fun k _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
    rw [map_pow]
    exact pow_pos hu k
  have hpoly_ne : (∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u_poly ^ k) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hpoly_pos
    exact lt_irrefl 0 hpoly_pos
  have hmap : (∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k) =
      algebraMap (MvPolynomial (Option (Fin n)) ℚ)
        (FractionRing (MvPolynomial (Option (Fin n)) ℚ))
        (∏ a : Fin n,
          ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
            ∑ k ∈ Finset.range (j + 1), u_poly ^ k) := by
    simp [u, map_prod, map_sum, map_pow]
  rw [hmap]
  intro hzero
  rw [← map_zero (algebraMap (MvPolynomial (Option (Fin n)) ℚ)
    (FractionRing (MvPolynomial (Option (Fin n)) ℚ)))] at hzero
  exact hpoly_ne (IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ)
    (FractionRing (MvPolynomial (Option (Fin n)) ℚ)) hzero)

/-- Bialternant ratio formula for Hall–Littlewood `P`-functions over any field `K` with distinct
variables `y`, pulling the common Vandermonde product outside the symmetric group sum. -/
theorem hallLittlewoodP_eq_alt_div {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (hy : Function.Injective y) (part : Fin n → Fin n) (u : K) :
    let norm := ∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k
    let vand := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (y i - y j)
    let alt := ∑ sigma : Equiv.Perm (Fin n),
      (Equiv.Perm.sign sigma : K) * (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j))
    (∑ sigma : Equiv.Perm (Fin n),
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / norm =
      alt / (vand * norm) := by
  intro norm vand alt
  have hvand : vand ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_filter] at hj
    exact sub_ne_zero.mpr fun heq => (ne_of_lt hj.2) (hy heq)
  have hsum :
      (∑ sigma : Equiv.Perm (Fin n),
        (∏ i, y (sigma i) ^ (part i).val) *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) =
        alt / vand := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun sigma _ => ?_
    have hprod_div :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) =
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (y (sigma i) - u * y (sigma j))) /
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (y (sigma i) - y (sigma j))) := by
      simp_rw [Finset.prod_div_distrib]
    rw [hprod_div, vandermonde_prod_perm y sigma]
    change (∏ i, y (sigma i) ^ (part i).val) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j))) /
          ((Equiv.Perm.sign sigma : K) * vand)) =
      (Equiv.Perm.sign sigma : K) * (∏ i, y (sigma i) ^ (part i).val) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j))) / vand
    have hsq : ((Equiv.Perm.sign sigma : ℤ) : K) * ((Equiv.Perm.sign sigma : ℤ) : K) = 1 :=
      units_int_cast_sq (Equiv.Perm.sign sigma)
    have hs_ne : ((Equiv.Perm.sign sigma : ℤ) : K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsq
      exact one_ne_zero hsq.symm
    apply mul_right_cancel₀ (mul_ne_zero hs_ne hvand)
    calc
      (∏ i, y (sigma i) ^ (part i).val) *
          ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (y (sigma i) - u * y (sigma j))) /
            (((Equiv.Perm.sign sigma : ℤ) : K) * vand)) *
          (((Equiv.Perm.sign sigma : ℤ) : K) * vand)
        = (∏ i, y (sigma i) ^ (part i).val) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (y (sigma i) - u * y (sigma j))) := by
            rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hs_ne hvand)]
      _ = (((Equiv.Perm.sign sigma : ℤ) : K) * ((Equiv.Perm.sign sigma : ℤ) : K)) *
            (∏ i, y (sigma i) ^ (part i).val) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (y (sigma i) - u * y (sigma j))) := by
            rw [hsq, one_mul]
      _ = (((Equiv.Perm.sign sigma : ℤ) : K) * (∏ i, y (sigma i) ^ (part i).val) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (y (sigma i) - u * y (sigma j))) / vand) *
            (((Equiv.Perm.sign sigma : ℤ) : K) * vand) := by
            have hv_cancel : ∀ a : K, a / vand * (((Equiv.Perm.sign sigma : ℤ) : K) * vand) =
                a * ((Equiv.Perm.sign sigma : ℤ) : K) := by
              intro a
              calc
                a / vand * (((Equiv.Perm.sign sigma : ℤ) : K) * vand)
                  = (a / vand * vand) * ((Equiv.Perm.sign sigma : ℤ) : K) := by ring
                _ = a * ((Equiv.Perm.sign sigma : ℤ) : K) := by rw [div_mul_cancel₀ a hvand]
            rw [hv_cancel]
            ring
  rw [hsum, div_div]

/-- Full `S_n`-symmetry of the Hall–Littlewood `P`-function in the variables `y_0, ..., y_{n-1}`. -/
theorem hallLittlewoodP_symm {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (tau : Equiv.Perm (Fin n)) (part : Fin n → Fin n) (u : K) :
    let norm := ∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k
    (∑ sigma : Equiv.Perm (Fin n),
      (∏ i, y (tau (sigma i)) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (tau (sigma i)) - u * y (tau (sigma j))) /
          (y (tau (sigma i)) - y (tau (sigma j)))) / norm =
    (∑ sigma : Equiv.Perm (Fin n),
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / norm := by
  intro norm
  congr 1
  simpa [Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulLeft tau) (fun sigma : Equiv.Perm (Fin n) =>
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j)))

/-- Specialization at `u = 0`: `P_lambda(y; 0)` equals Weyl's bialternant Schur ratio
`s_lambda(y) = (∑_{sigma ∈ S_n} sign(sigma) ∏_i y_{sigma(i)}^{lambda_i + (n - 1 - i)}) / V(y)`. -/
theorem hallLittlewoodP_zero_eq_schur {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (hy : Function.Injective y) (part : Fin n → Fin n) :
    let norm0 := ∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), (0 : K) ^ k
    let vand := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (y i - y j)
    (∑ sigma : Equiv.Perm (Fin n),
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - (0 : K) * y (sigma j)) / (y (sigma i) - y (sigma j))) / norm0 =
    (∑ sigma : Equiv.Perm (Fin n),
      (Equiv.Perm.sign sigma : K) *
        ∏ i : Fin n, y (sigma i) ^ ((part i).val + (n - 1 - i.val))) / vand := by
  intro norm0 vand
  rw [hallLittlewoodP_eq_alt_div y hy part 0]
  have hnorm0 : (∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), (0 : K) ^ k) = 1 := by
    refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun j _ => ?_
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact zero_pow hk0
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  rw [hnorm0, mul_one]
  dsimp only [vand]
  congr 1
  refine Finset.sum_congr rfl fun sigma _ => ?_
  rw [mul_assoc]
  congr 1
  have hstair :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (sigma i) - (0 : K) * y (sigma j))) =
        ∏ i : Fin n, y (sigma i) ^ (n - 1 - i.val) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcard : (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := by
      rw [filter_lt_eq_Ioi, Fin.card_Ioi]
    simp [zero_mul, sub_zero, Finset.prod_const, hcard]
  rw [hstair, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_add]

/-- Exact `↔` equivalence between the rational-function transition equation in
`FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)` and the cleared-denominator polynomial
identity in `MvPolynomial (Option (Fin (d + 1))) ℤ`. -/
theorem expansion_iff_int_mvPolynomial (d : ℕ)
    (lambda : Fin (d + 1) → Fin (d + 1))
    (b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ) :
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
    let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
    let hlP : (Fin (d + 1) → Fin (d + 1)) → F → F := fun p u =>
      let x : Fin (d + 1) → F := fun i =>
        algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
      let normalization := ∏ a : Fin (d + 1),
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k
      (∑ sigma : Equiv.Perm (Fin (d + 1)),
        (∏ i, x (sigma i) ^ (p i).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization
    let PZ := MvPolynomial (Option (Fin (d + 1))) ℤ
    let T : PZ := MvPolynomial.X none
    let xZ : Fin (d + 1) → PZ := fun i => MvPolynomial.X (some i)
    let normZ : (Fin (d + 1) → Fin (d + 1)) → PZ → PZ := fun p u =>
      ∏ a : Fin (d + 1),
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k
    let altZ : (Fin (d + 1) → Fin (d + 1)) → PZ → PZ := fun p u =>
      ∑ sigma : Equiv.Perm (Fin (d + 1)),
        (Equiv.Perm.sign sigma : PZ) *
          (∏ i, xZ (sigma i) ^ (p i).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (xZ (sigma i) - u * xZ (sigma j))
    (hlP lambda t =
      ∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1)) ↔
    (altZ lambda T * (∏ nu ∈ parts, normZ nu (T + 1)) =
      normZ lambda T * ∑ mu ∈ parts,
        (b mu).eval₂ (Int.castRingHom PZ) T *
          altZ mu (T + 1) * (∏ nu ∈ parts.erase mu, normZ nu (T + 1))) := by
  intro parts F t hlP PZ T xZ normZ altZ
  let iota : PZ →+* F :=
    (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F).comp
      (MvPolynomial.map (Int.castRingHom ℚ))
  have hiota_inj : Function.Injective iota := mvPoly_int_to_functions_injective (d + 1)
  let xF : Fin (d + 1) → F := fun i =>
    algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
  have hxF_inj : Function.Injective xF := varAt_some_injective (d + 1)
  let vandF : F := ∏ i : Fin (d + 1),
    ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j), (xF i - xF j)
  have hvandF_ne : vandF ≠ 0 := vandermonde_functions_ne_zero (d + 1)
  have hiota_T : iota T = t := by
    dsimp only [iota, T, PZ, t, RingHom.comp_apply]
    rw [MvPolynomial.map_X]
  have hiota_T1 : iota (T + 1) = t + 1 := by
    rw [map_add, map_one, hiota_T]
  have hiota_x : ∀ i : Fin (d + 1), iota (xZ i) = xF i := by
    intro i
    dsimp only [iota, xZ, PZ, xF, RingHom.comp_apply]
    rw [MvPolynomial.map_X]
  have hiota_norm : ∀ (p : Fin (d + 1) → Fin (d + 1)) (uZ : PZ),
      iota (normZ p uZ) =
        ∏ a : Fin (d + 1),
          ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
            ∑ k ∈ Finset.range (j + 1), (iota uZ) ^ k := by
    intro p uZ
    simp [normZ, map_prod, map_sum, map_pow]
  have hiota_alt : ∀ (p : Fin (d + 1) → Fin (d + 1)) (uZ : PZ),
      iota (altZ p uZ) =
        ∑ sigma : Equiv.Perm (Fin (d + 1)),
          (Equiv.Perm.sign sigma : F) * (∏ i, xF (sigma i) ^ (p i).val) *
            ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
              (xF (sigma i) - iota uZ * xF (sigma j)) := by
    intro p uZ
    simp [altZ, map_sum, map_mul, map_prod, map_pow, map_sub, hiota_x]
  have hiota_eval : ∀ q : Polynomial ℤ,
      iota (q.eval₂ (Int.castRingHom PZ) T) = q.eval₂ (Int.castRingHom F) t := by
    intro q
    have hcomp : iota.comp (Int.castRingHom PZ) = Int.castRingHom F := Subsingleton.elim _ _
    rw [Polynomial.hom_eval₂, hcomp, hiota_T]
  have hnorm_t_ne : iota (normZ lambda T) ≠ 0 := by
    rw [hiota_norm, hiota_T]
    exact qfact_norm_functions_ne_zero lambda (MvPolynomial.X none) (by simp)
  have hnorm_t1_ne : ∀ nu : Fin (d + 1) → Fin (d + 1), iota (normZ nu (T + 1)) ≠ 0 := by
    intro nu
    rw [hiota_norm, hiota_T1]
    have ht1 : t + 1 = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F
        (MvPolynomial.X none + 1) := by simp [t]
    rw [ht1]
    exact qfact_norm_functions_ne_zero nu (MvPolynomial.X none + 1) (by norm_num)
  have hprod_t1_ne : (∏ nu ∈ parts, iota (normZ nu (T + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun nu _ => hnorm_t1_ne nu
  have hhlP_t : hlP lambda t = iota (altZ lambda T) / (vandF * iota (normZ lambda T)) := by
    simpa [hlP, xF, vandF, hiota_norm, hiota_alt, hiota_T] using
      hallLittlewoodP_eq_alt_div xF hxF_inj lambda t
  have hhlP_t1 : ∀ mu : Fin (d + 1) → Fin (d + 1),
      hlP mu (t + 1) = iota (altZ mu (T + 1)) / (vandF * iota (normZ mu (T + 1))) := by
    intro mu
    simpa [hlP, xF, vandF, hiota_norm, hiota_alt, hiota_T1] using
      hallLittlewoodP_eq_alt_div xF hxF_inj mu (t + 1)
  have hclear_ne : vandF * iota (normZ lambda T) * (∏ nu ∈ parts, iota (normZ nu (T + 1))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hvandF_ne hnorm_t_ne) hprod_t1_ne
  rw [← hiota_inj.eq_iff]
  simp only [map_mul, map_prod, map_sum, hiota_eval]
  constructor
  · intro hF
    have hmul := congrArg (fun z => z *
      (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)))) hF
    have hlhs : hlP lambda t *
        (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1))) =
        iota (altZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by
      rw [hhlP_t]
      calc
        iota (altZ lambda T) / (vandF * iota (normZ lambda T)) *
            (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)))
          = (iota (altZ lambda T) / (vandF * iota (normZ lambda T)) *
              (vandF * iota (normZ lambda T))) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by ring
        _ = iota (altZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by
              rw [div_mul_cancel₀ _ (mul_ne_zero hvandF_ne hnorm_t_ne)]
    have hrhs : (∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1)) *
        (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1))) =
        iota (normZ lambda T) * ∑ mu ∈ parts,
          (b mu).eval₂ (Int.castRingHom F) t * iota (altZ mu (T + 1)) *
            ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mu hmu => ?_
      rw [hhlP_t1 mu, ← Finset.mul_prod_erase parts (fun nu => iota (normZ nu (T + 1))) hmu]
      have hden_mu : vandF * iota (normZ mu (T + 1)) ≠ 0 := mul_ne_zero hvandF_ne (hnorm_t1_ne mu)
      calc
        (b mu).eval₂ (Int.castRingHom F) t *
            (iota (altZ mu (T + 1)) / (vandF * iota (normZ mu (T + 1)))) *
            (vandF * iota (normZ lambda T) *
              (iota (normZ mu (T + 1)) * ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))))
          = iota (normZ lambda T) * ((b mu).eval₂ (Int.castRingHom F) t *
              (iota (altZ mu (T + 1)) / (vandF * iota (normZ mu (T + 1))) *
                (vandF * iota (normZ mu (T + 1)))) *
              ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))) := by ring
        _ = iota (normZ lambda T) * ((b mu).eval₂ (Int.castRingHom F) t *
              iota (altZ mu (T + 1)) *
              ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))) := by
              rw [div_mul_cancel₀ _ hden_mu]
    rw [hlhs, hrhs] at hmul
    exact hmul
  · intro hZ
    apply mul_right_cancel₀ hclear_ne
    have hlhs : hlP lambda t *
        (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1))) =
        iota (altZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by
      rw [hhlP_t]
      calc
        iota (altZ lambda T) / (vandF * iota (normZ lambda T)) *
            (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)))
          = (iota (altZ lambda T) / (vandF * iota (normZ lambda T)) *
              (vandF * iota (normZ lambda T))) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by ring
        _ = iota (altZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1)) := by
              rw [div_mul_cancel₀ _ (mul_ne_zero hvandF_ne hnorm_t_ne)]
    have hrhs : (∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1)) *
        (vandF * iota (normZ lambda T) * ∏ nu ∈ parts, iota (normZ nu (T + 1))) =
        iota (normZ lambda T) * ∑ mu ∈ parts,
          (b mu).eval₂ (Int.castRingHom F) t * iota (altZ mu (T + 1)) *
            ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mu hmu => ?_
      rw [hhlP_t1 mu, ← Finset.mul_prod_erase parts (fun nu => iota (normZ nu (T + 1))) hmu]
      have hden_mu : vandF * iota (normZ mu (T + 1)) ≠ 0 := mul_ne_zero hvandF_ne (hnorm_t1_ne mu)
      calc
        (b mu).eval₂ (Int.castRingHom F) t *
            (iota (altZ mu (T + 1)) / (vandF * iota (normZ mu (T + 1)))) *
            (vandF * iota (normZ lambda T) *
              (iota (normZ mu (T + 1)) * ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))))
          = iota (normZ lambda T) * ((b mu).eval₂ (Int.castRingHom F) t *
              (iota (altZ mu (T + 1)) / (vandF * iota (normZ mu (T + 1))) *
                (vandF * iota (normZ mu (T + 1)))) *
              ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))) := by ring
        _ = iota (normZ lambda T) * ((b mu).eval₂ (Int.castRingHom F) t *
              iota (altZ mu (T + 1)) *
              ∏ nu ∈ parts.erase mu, iota (normZ nu (T + 1))) := by
              rw [div_mul_cancel₀ _ hden_mu]
    rw [hlhs, hrhs]
    exact hZ

/-! ### Section 2: Lagrange interpolation identities, Macdonald's Poincaré symmetrization identity, single-row closed form, and single-column independence of `u` -/

lemma coeff_prod_X_sub_C_pred {K : Type*} [Field K] :
    ∀ (m : ℕ) (f : Fin (m + 1) → K),
      (∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (f s))).coeff m =
        - ∑ s : Fin (m + 1), f s
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hmon : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (f i.castSucc))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (f i.castSucc)
    have hdeg : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (f i.castSucc))).natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (f i.castSucc)]
      simp [Polynomial.natDegree_X]
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have hlead : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (f i.castSucc))).coeff (m + 1) = 1 := by
      have hc := hmon.coeff_natDegree
      rwa [hdeg] at hc
    rw [coeff_prod_X_sub_C_pred m (fun i => f i.castSucc), hlead]
    ring

theorem lagrange_sum_prod_sub_div {K : Type*} [Field K] {m : ℕ}
    (y : Fin (m + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0) (u : K) :
    (∑ r : Fin (m + 1),
      ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s)) =
      ∑ k ∈ Finset.range (m + 1), u ^ k := by
  by_cases hu : u = 1
  · subst hu
    have hterm : ∀ r : Fin (m + 1),
        (∏ s ∈ Finset.univ.erase r, (y r - 1 * y s) / (y r - y s)) = 1 := by
      intro r
      refine Finset.prod_eq_one fun s hs => ?_
      rw [one_mul]
      exact div_self (sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hs).1 (hy heq).symm)
    simp_rw [hterm]
    simp
  · let P1 : Polynomial K := ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (u * y s))
    let P2 : Polynomial K := ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (y s))
    let Q : Polynomial K := P1 - P2
    have hm1 : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
    have hm2 : P2.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
    have hd1 : P1.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      change (∏ s ∈ (Finset.univ : Finset (Fin (m + 1))),
        (Polynomial.X - Polynomial.C (u * y s))).degree = ((m + 1 : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hd2 : P2.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      change (∏ s ∈ (Finset.univ : Finset (Fin (m + 1))),
        (Polynomial.X - Polynomial.C (y s))).degree = ((m + 1 : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hQdeg : Q.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
      have hlt : Q.degree < P1.degree :=
        Polynomial.degree_sub_lt_left (hd1.trans hd2.symm) hm1.ne_zero
          (hm1.leadingCoeff.trans hm2.leadingCoeff.symm)
      simpa [hd1] using hlt
    have hQinterp := Lagrange.eq_interpolate (s := Finset.univ) hy.injOn hQdeg
    have heval_r : ∀ r : Fin (m + 1),
        Q.eval (y r) = (1 - u) * y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) := by
      intro r
      have hP2r : P2.eval (y r) = 0 := by
        simp only [P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
      have hP1r : P1.eval (y r) = (1 - u) * y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) := by
        simp only [P1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.mul_prod_erase Finset.univ (fun s => y r - u * y s) (Finset.mem_univ r)]
        ring
      simp [Q, hP1r, hP2r]
    have hQ0_lhs : Q.eval 0 =
        (u ^ (m + 1) - 1) * (-1 : K) ^ (m + 1) * ∏ s : Fin (m + 1), y s := by
      simp only [Q, P1, P2, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub]
      have h1 : (∏ s : Fin (m + 1), -(u * y s)) =
          (-1 : K) ^ (m + 1) * u ^ (m + 1) * ∏ s : Fin (m + 1), y s := by
        have hstep : (∏ s : Fin (m + 1), -(u * y s)) =
            ∏ s : Fin (m + 1), (((-1 : K) * u) * y s) :=
          Finset.prod_congr rfl fun s _ => by ring
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow]
      have h2 : (∏ s : Fin (m + 1), -y s) = (-1 : K) ^ (m + 1) * ∏ s : Fin (m + 1), y s := by
        have hstep : (∏ s : Fin (m + 1), -y s) = ∏ s : Fin (m + 1), ((-1 : K) * y s) :=
          Finset.prod_congr rfl fun s _ => by ring
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, h2]
      ring
    have hQ0_rhs : Q.eval 0 =
        (u - 1) * (-1 : K) ^ (m + 1) * (∏ s : Fin (m + 1), y s) *
          ∑ r : Fin (m + 1), ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s) := by
      conv_lhs => rw [hQinterp, Lagrange.interpolate_eq_sum]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [heval_r r]
      have herase_y : (∏ j ∈ Finset.univ.erase r, -y j) =
          (-1 : K) ^ m * ∏ j ∈ Finset.univ.erase r, y j := by
        have hcard : (Finset.univ.erase r).card = m := by simp
        have hstep : (∏ j ∈ Finset.univ.erase r, -y j) =
            ∏ j ∈ Finset.univ.erase r, ((-1 : K) * y j) :=
          Finset.prod_congr rfl fun j _ => by ring
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      have hprod_y : y r * (∏ j ∈ Finset.univ.erase r, y j) = ∏ s : Fin (m + 1), y s :=
        Finset.mul_prod_erase Finset.univ y (Finset.mem_univ r)
      rw [herase_y, Finset.prod_div_distrib]
      calc
        (1 - u) * y r * (∏ s ∈ Finset.univ.erase r, (y r - u * y s)) /
            (∏ j ∈ Finset.univ.erase r, (y r - y j)) *
            ((-1 : K) ^ m * ∏ j ∈ Finset.univ.erase r, y j)
          = (1 - u) * (-1 : K) ^ m * (y r * ∏ j ∈ Finset.univ.erase r, y j) *
              ((∏ s ∈ Finset.univ.erase r, (y r - u * y s)) /
                (∏ j ∈ Finset.univ.erase r, (y r - y j))) := by ring
        _ = (u - 1) * (-1 : K) ^ (m + 1) * (∏ s : Fin (m + 1), y s) *
              ((∏ s ∈ Finset.univ.erase r, (y r - u * y s)) /
                (∏ j ∈ Finset.univ.erase r, (y r - y j))) := by
              rw [hprod_y, pow_succ]
              ring
    have hgeom : (∑ k ∈ Finset.range (m + 1), u ^ k) * (u - 1) = u ^ (m + 1) - 1 :=
      geom_sum_mul u (m + 1)
    have hfactor_ne : (u - 1) * (-1 : K) ^ (m + 1) * (∏ s : Fin (m + 1), y s) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu) (pow_ne_zero _ (by norm_num))) ?_
      exact Finset.prod_ne_zero_iff.mpr fun s _ => hy0 s
    apply mul_left_cancel₀ hfactor_ne
    rw [← hQ0_rhs, hQ0_lhs]
    calc
      (u ^ (m + 1) - 1) * (-1 : K) ^ (m + 1) * ∏ s : Fin (m + 1), y s
        = ((∑ k ∈ Finset.range (m + 1), u ^ k) * (u - 1)) * (-1 : K) ^ (m + 1) *
            ∏ s : Fin (m + 1), y s := by rw [hgeom]
      _ = (u - 1) * (-1 : K) ^ (m + 1) * (∏ s : Fin (m + 1), y s) *
            ∑ k ∈ Finset.range (m + 1), u ^ k := by ring

theorem lagrange_sum_mul_prod_sub_div {K : Type*} [Field K] {m : ℕ}
    (y : Fin (m + 1) → K) (hy : Function.Injective y) (u : K) :
    (∑ r : Fin (m + 1),
      y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s)) =
      ∑ r : Fin (m + 1), y r := by
  by_cases hu : u = 1
  · subst hu
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : (∏ s ∈ Finset.univ.erase r, (y r - 1 * y s) / (y r - y s)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      rw [one_mul]
      exact div_self (sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hs).1 (hy heq).symm)
    rw [h1, mul_one]
  · let P1 : Polynomial K := ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (u * y s))
    let P2 : Polynomial K := ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (y s))
    let Q : Polynomial K := P1 - P2
    have hm1 : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
    have hm2 : P2.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
    have hd1 : P1.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      change (∏ s ∈ (Finset.univ : Finset (Fin (m + 1))),
        (Polynomial.X - Polynomial.C (u * y s))).degree = ((m + 1 : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hd2 : P2.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      change (∏ s ∈ (Finset.univ : Finset (Fin (m + 1))),
        (Polynomial.X - Polynomial.C (y s))).degree = ((m + 1 : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hQdeg : Q.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
      have hlt : Q.degree < P1.degree :=
        Polynomial.degree_sub_lt_left (hd1.trans hd2.symm) hm1.ne_zero
          (hm1.leadingCoeff.trans hm2.leadingCoeff.symm)
      simpa [hd1] using hlt
    have hcoeff_lhs : Q.coeff m = (1 - u) * ∑ r : Fin (m + 1), y r := by
      simp only [Q, P1, P2, Polynomial.coeff_sub, coeff_prod_X_sub_C_pred]
      rw [← Finset.mul_sum]
      ring
    have hcoeff_rhs : Q.coeff m =
        (1 - u) * ∑ r : Fin (m + 1),
          y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s) := by
      have hc := Lagrange.coeff_eq_sum (s := Finset.univ) hy.injOn hQdeg
      have hcard : (Finset.univ : Finset (Fin (m + 1))).card - 1 = m := by simp
      rw [hcard] at hc
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hP2r : P2.eval (y r) = 0 := by
        simp only [P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
      have hP1r : P1.eval (y r) = (1 - u) * y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) := by
        simp only [P1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.mul_prod_erase Finset.univ (fun s => y r - u * y s) (Finset.mem_univ r)]
        ring
      have hQr : Q.eval (y r) = (1 - u) * y r * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) := by
        simp [Q, hP1r, hP2r]
      rw [hQr, Finset.prod_div_distrib]
      ring
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu))
    rw [← hcoeff_rhs, hcoeff_lhs]

lemma swap_zero_succ_map_eq_erase {m : ℕ} (p : Fin (m + 1)) :
    Finset.univ.map ⟨fun k : Fin m => (Equiv.swap 0 p) k.succ,
      (Equiv.swap 0 p).injective.comp (Fin.succ_injective m)⟩ =
      Finset.univ.erase p := by
  ext s
  simp only [Finset.mem_map, Finset.mem_univ, true_and, and_true, Function.Embedding.coeFn_mk,
    Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨k, rfl⟩ h
    have h0 : (Equiv.swap (0 : Fin (m + 1)) p) k.succ = (Equiv.swap 0 p) 0 := by
      rw [h, Equiv.swap_apply_left]
    exact Fin.succ_ne_zero k ((Equiv.swap 0 p).injective h0)
  · intro hs
    have ht0 : (Equiv.swap 0 p) s ≠ 0 := by
      intro h0
      have hs' := congrArg (Equiv.swap 0 p) h0
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at hs'
      exact hs hs'
    refine ⟨((Equiv.swap 0 p) s).pred ht0, ?_⟩
    rw [Fin.succ_pred]
    exact Equiv.swap_apply_self 0 p s

/-- Macdonald's symmetrization / Poincaré polynomial identity (Macdonald, Ch. III, (1.4)):
`∑_{sigma ∈ S_n} ∏_{i < j} (y_{sigma(i)} - u y_{sigma(j)}) / (y_{sigma(i)} - y_{sigma(j)}) = ∏_{j < n} [j + 1]_u`. -/
theorem macdonald_poincare_sum {K : Type*} [Field K] :
    ∀ (n : ℕ) (y : Fin n → K), Function.Injective y → (∀ i, y i ≠ 0) → ∀ (u : K),
      (∑ sigma : Equiv.Perm (Fin n),
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) =
        ∏ j ∈ Finset.range n, ∑ k ∈ Finset.range (j + 1), u ^ k
  | 0, _, _, _, _ => by simp
  | m + 1, y, hy, hy0, u => by
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hsplit : ∀ (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)),
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            u * y (Equiv.Perm.decomposeFin.symm (p, e) j)) /
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            y (Equiv.Perm.decomposeFin.symm (p, e) j))) =
        (∏ s ∈ Finset.univ.erase p, (y p - u * y s) / (y p - y s)) *
          ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
            (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
      intro p e
      rw [Fin.prod_univ_succ]
      congr 1
      · have hf0 : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            exact ⟨j.pred (ne_of_gt hj), Fin.succ_pred j (ne_of_gt hj)⟩
          · rintro ⟨k, rfl⟩
            exact Fin.succ_pos k
        rw [hf0, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, Equiv.Perm.decomposeFin_symm_apply_zero,
          Equiv.Perm.decomposeFin_symm_apply_succ]
        have hecomp := Equiv.prod_comp e (fun k : Fin m =>
          (y p - u * y ((Equiv.swap 0 p) k.succ)) / (y p - y ((Equiv.swap 0 p) k.succ)))
        rw [hecomp, ← swap_zero_succ_map_eq_erase p, Finset.prod_map]
        rfl
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hfi : Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j) =
            (Finset.univ.filter (fun j : Fin m => i < j)).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
            refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]
            exact hj
          · rintro ⟨k, hik, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hik
        rw [hfi, Finset.prod_map]
        simp [Equiv.Perm.decomposeFin_symm_apply_succ]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hind : ∀ p : Fin (m + 1),
        (∑ e : Equiv.Perm (Fin m),
          ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
            (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ))) =
          ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), u ^ k := by
      intro p
      exact macdonald_poincare_sum m (fun k : Fin m => y ((Equiv.swap 0 p) k.succ))
        (hy.comp ((Equiv.swap 0 p).injective.comp (Fin.succ_injective m)))
        (fun k => hy0 ((Equiv.swap 0 p) k.succ)) u
    simp_rw [hind, ← Finset.sum_mul, lagrange_sum_prod_sub_div y hy hy0 u, Finset.prod_range_succ,
      mul_comm]

/-- Macdonald's `(d + 1)`-term closed form for single-row Hall–Littlewood functions `P_{(d)}(y; u)`. -/
theorem single_row_closed_form {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (part : Fin (d + 1) → Fin (d + 1))
    (hp0 : (part 0).val = d) (hprest : ∀ i : Fin (d + 1), i ≠ 0 → part i = 0)
    (u : K)
    (hnorm_ne : (∏ j ∈ Finset.range d, ∑ k ∈ Finset.range (j + 1), u ^ k) ≠ 0) :
    let norm := ∏ a : Fin (d + 1),
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k
    (∑ sigma : Equiv.Perm (Fin (d + 1)),
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / norm =
      ∑ r : Fin (d + 1), y r ^ d * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s) := by
  intro norm
  have hp0_ne : part 0 ≠ 0 := by
    intro h0
    have hv := congrArg Fin.val h0
    simp [hp0] at hv
    omega
  have hnorm_eq : norm = ∏ j ∈ Finset.range d, ∑ k ∈ Finset.range (j + 1), u ^ k := by
    dsimp only [norm]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a : Fin (d + 1) =>
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k) (Finset.mem_univ 0)]
    have hcard0 : (Finset.univ.filter fun i : Fin (d + 1) => part i = 0).card = d := by
      have hf : (Finset.univ.filter fun i : Fin (d + 1) => part i = 0) = Finset.univ.erase 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
        constructor
        · intro hi h0
          subst h0
          exact hp0_ne hi
        · intro hi
          exact hprest i hi
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    have herase_one : (∏ a ∈ Finset.univ.erase (0 : Fin (d + 1)),
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      by_cases hap : part 0 = a
      · have hsub : (Finset.univ.filter fun i : Fin (d + 1) => part i = a) = {0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hia
            by_contra hi0
            exact ha0 (hia.symm.trans (hprest i hi0))
          · rintro rfl
            exact hap
        rw [hsub]
        simp
      · have hsub : (Finset.univ.filter fun i : Fin (d + 1) => part i = a) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hi0 : i = 0
          · subst hi0; exact hap
          · rw [hprest i hi0]; exact ha0.symm
        rw [hsub]
        simp
    rw [hcard0, herase_one, mul_one]
  rw [hnorm_eq, ← Equiv.Perm.decomposeFin.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (p : Fin (d + 1)) (e : Equiv.Perm (Fin d)),
      (∏ i : Fin (d + 1), y (Equiv.Perm.decomposeFin.symm (p, e) i) ^ (part i).val) *
        (∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            u * y (Equiv.Perm.decomposeFin.symm (p, e) j)) /
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            y (Equiv.Perm.decomposeFin.symm (p, e) j))) =
      (y p ^ d * ∏ s ∈ Finset.univ.erase p, (y p - u * y s) / (y p - y s)) *
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
    intro p e
    have hmon : (∏ i : Fin (d + 1), y (Equiv.Perm.decomposeFin.symm (p, e) i) ^ (part i).val) =
        y p ^ d := by
      rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero, hp0]
      have hrest_one : (∏ i : Fin d,
          y (Equiv.Perm.decomposeFin.symm (p, e) i.succ) ^ (part i.succ).val) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [hprest i.succ (Fin.succ_ne_zero i)]
        simp
      rw [hrest_one, mul_one]
    rw [hmon, Fin.prod_univ_succ, mul_assoc]
    congr 1
    congr 1
    · have hf0 : Finset.univ.filter (fun j : Fin (d + 1) => (0 : Fin (d + 1)) < j) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj => ⟨j.pred (ne_of_gt hj), Fin.succ_pred j (ne_of_gt hj)⟩,
          fun ⟨k, hk⟩ => hk ▸ Fin.succ_pos k⟩
      rw [hf0, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ]
      rw [Equiv.prod_comp e (fun k : Fin d =>
        (y p - u * y ((Equiv.swap 0 p) k.succ)) / (y p - y ((Equiv.swap 0 p) k.succ))),
        ← swap_zero_succ_map_eq_erase p, Finset.prod_map]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hfi : Finset.univ.filter (fun j : Fin (d + 1) => i.succ < j) =
          (Finset.univ.filter (fun j : Fin d => i < j)).map ⟨Fin.succ, Fin.succ_injective d⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
          refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]
          exact hj
        · rintro ⟨k, hik, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hik
      rw [hfi, Finset.prod_map]
      simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  simp_rw [hterm, ← Finset.mul_sum]
  have hind : ∀ p : Fin (d + 1),
      (∑ e : Equiv.Perm (Fin d),
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ))) =
        ∏ j ∈ Finset.range d, ∑ k ∈ Finset.range (j + 1), u ^ k := by
    intro p
    exact macdonald_poincare_sum d (fun k : Fin d => y ((Equiv.swap 0 p) k.succ))
      (hy.comp ((Equiv.swap 0 p).injective.comp (Fin.succ_injective d)))
      (fun k => hy0 ((Equiv.swap 0 p) k.succ)) u
  simp_rw [hind, ← Finset.sum_mul, mul_div_cancel_right₀ _ hnorm_ne]

lemma single_col_shape_of_first_le_one {m : ℕ}
    {part : Fin (m + 2) → Fin (m + 2)}
    (hant : Antitone part) (hsum : (∑ i : Fin (m + 2), (part i).val) = m + 1)
    (h0 : (part 0).val ≤ 1) :
    part (Fin.last (m + 1)) = 0 ∧ ∀ k : Fin (m + 1), (part k.castSucc).val = 1 := by
  have hle1 : ∀ i : Fin (m + 2), (part i).val ≤ 1 := fun i =>
    le_trans (hant (Fin.zero_le i)) h0
  have hlast : part (Fin.last (m + 1)) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (part (Fin.last (m + 1))).val :=
      Nat.one_le_iff_ne_zero.mpr fun hv => hne (Fin.ext hv)
    have hall1 : ∀ i : Fin (m + 2), 1 ≤ (part i).val := fun i =>
      le_trans hge1 (hant (Fin.le_last i))
    have hbig : m + 2 ≤ ∑ i : Fin (m + 2), (part i).val := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 2)))) fun i _ => hall1 i
    omega
  refine ⟨hlast, fun k => ?_⟩
  have hsum_cast : (∑ j : Fin (m + 1), (part j.castSucc).val) = m + 1 := by
    rw [Fin.sum_univ_castSucc, hlast] at hsum
    simpa using hsum
  by_contra hk_ne
  have hk0 : (part k.castSucc).val = 0 := by
    have hk_le := hle1 k.castSucc
    omega
  have hlt : (∑ j : Fin (m + 1), (part j.castSucc).val) < ∑ _j : Fin (m + 1), 1 := by
    refine Finset.sum_lt_sum (fun j _ => hle1 j.castSucc) ⟨k, Finset.mem_univ k, ?_⟩
    omega
  simp at hlt
  omega

/-- Exact evaluation of `hallLittlewoodP` for the single-column partition `(1^{m+1}, 0)`:
`P_{(1^{m+1})}(y; u) = e_{m+1}(y_0, ..., y_{m+1})`, which is completely independent of `u`. -/
theorem single_col_closed_form {K : Type*} [Field K] {m : ℕ}
    (y : Fin (m + 2) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (part : Fin (m + 2) → Fin (m + 2))
    (hlast : part (Fin.last (m + 1)) = 0)
    (hcast : ∀ k : Fin (m + 1), (part k.castSucc).val = 1)
    (u : K)
    (hnorm_ne : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), u ^ k) ≠ 0) :
    let norm := ∏ a : Fin (m + 2),
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (m + 2) => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), u ^ k
    (∑ sigma : Equiv.Perm (Fin (m + 2)),
      (∏ i, y (sigma i) ^ (part i).val) *
        ∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / norm =
      ∑ r : Fin (m + 2), ∏ s ∈ Finset.univ.erase r, y s := by
  intro norm
  let oneFin : Fin (m + 2) := ⟨1, by omega⟩
  have hcast_eq : ∀ k : Fin (m + 1), part k.castSucc = oneFin := fun k => Fin.ext (hcast k)
  have hnorm_eq : norm = ∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), u ^ k := by
    dsimp only [norm]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a : Fin (m + 2) =>
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (m + 2) => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k) (Finset.mem_univ oneFin)]
    have hcard1 : (Finset.univ.filter fun i : Fin (m + 2) => part i = oneFin).card = m + 1 := by
      have hf : (Finset.univ.filter fun i : Fin (m + 2) => part i = oneFin) =
          Finset.univ.erase (Fin.last (m + 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        refine Fin.lastCases ?_ ?_ i
        · simp [hlast, oneFin]
        · intro k
          simp [hcast_eq k, Fin.castSucc_ne_last]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have herase_one : (∏ a ∈ Finset.univ.erase oneFin,
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (m + 2) => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      have ha1 : a ≠ oneFin := (Finset.mem_erase.mp ha).1
      by_cases ha0 : a = 0
      · subst ha0
        have hf0 : (Finset.univ.filter fun i : Fin (m + 2) => part i = 0) = {Fin.last (m + 1)} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine Fin.lastCases ?_ ?_ i
          · simp [hlast]
          · intro k
            simp [hcast_eq k, Fin.castSucc_ne_last, oneFin]
        rw [hf0]
        simp
      · have hf_empty : (Finset.univ.filter fun i : Fin (m + 2) => part i = a) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          refine Fin.lastCases ?_ ?_ i
          · rw [hlast]; exact Ne.symm ha0
          · intro k; rw [hcast_eq k]; exact ha1.symm
        rw [hf_empty]
        simp
    rw [hcard1, herase_one, mul_one]
  let c : Equiv.Perm (Fin (m + 2)) := finSuccEquivLast.trans (finSuccEquiv (m + 1)).symm
  have hc_last : c (Fin.last (m + 1)) = 0 := by
    simp [c, finSuccEquivLast_last, finSuccEquiv_symm_none]
  have hc_cast : ∀ k : Fin (m + 1), c k.castSucc = k.succ := by
    intro k
    simp [c, finSuccEquivLast_castSucc, finSuccEquiv_symm_some]
  let decompLast : (Fin (m + 2) × Equiv.Perm (Fin (m + 1))) ≃ Equiv.Perm (Fin (m + 2)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight c)
  rw [hnorm_eq, ← decompLast.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (p : Fin (m + 2)) (e : Equiv.Perm (Fin (m + 1))),
      (∏ i : Fin (m + 2), y (decompLast (p, e) i) ^ (part i).val) *
        (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
          (y (decompLast (p, e) i) - u * y (decompLast (p, e) j)) /
          (y (decompLast (p, e) i) - y (decompLast (p, e) j))) =
      ((∏ s ∈ Finset.univ.erase p, y s) *
        ∏ s ∈ Finset.univ.erase p, (y s - u * y p) / (y s - y p)) *
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
    intro p e
    have hd_last : decompLast (p, e) (Fin.last (m + 1)) = p := by
      simp [decompLast, Equiv.Perm.mul_apply, hc_last]
    have hd_cast : ∀ k : Fin (m + 1), decompLast (p, e) k.castSucc = (Equiv.swap 0 p) (e k).succ := by
      intro k
      simp [decompLast, Equiv.Perm.mul_apply, hc_cast]
    have hmon : (∏ i : Fin (m + 2), y (decompLast (p, e) i) ^ (part i).val) =
        ∏ s ∈ Finset.univ.erase p, y s := by
      rw [Fin.prod_univ_castSucc, hlast, Fin.val_zero, pow_zero, mul_one]
      have h1 : (∏ k : Fin (m + 1), y (decompLast (p, e) k.castSucc) ^ (part k.castSucc).val) =
          ∏ k : Fin (m + 1), y ((Equiv.swap 0 p) (e k).succ) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hd_cast k, hcast k, pow_one]
      rw [h1, Equiv.prod_comp e (fun k : Fin (m + 1) => y ((Equiv.swap 0 p) k.succ)),
        ← swap_zero_succ_map_eq_erase p, Finset.prod_map]
      rfl
    have hvratio :
        (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
          (y (decompLast (p, e) i) - u * y (decompLast (p, e) j)) /
          (y (decompLast (p, e) i) - y (decompLast (p, e) j))) =
        (∏ s ∈ Finset.univ.erase p, (y s - u * y p) / (y s - y p)) *
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
            (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
            (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
      rw [Fin.prod_univ_castSucc]
      have hlast_one :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => Fin.last (m + 1) < j),
            (y (decompLast (p, e) (Fin.last (m + 1))) - u * y (decompLast (p, e) j)) /
            (y (decompLast (p, e) (Fin.last (m + 1))) - y (decompLast (p, e) j))) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Finset.mem_filter] at hj
        exact absurd hj.2 (not_lt_of_ge (Fin.le_last j))
      rw [hlast_one, mul_one]
      have hinner : ∀ i : Fin (m + 1),
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i.castSucc < j),
            (y (decompLast (p, e) i.castSucc) - u * y (decompLast (p, e) j)) /
            (y (decompLast (p, e) i.castSucc) - y (decompLast (p, e) j))) =
          ((y ((Equiv.swap 0 p) (e i).succ) - u * y p) /
            (y ((Equiv.swap 0 p) (e i).succ) - y p)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
              (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
              (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
        intro i
        have hf_ins : Finset.univ.filter (fun j : Fin (m + 2) => i.castSucc < j) =
            insert (Fin.last (m + 1))
              ((Finset.univ.filter (fun j : Fin (m + 1) => i < j)).map
                ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.castSucc_lt_last]
          · intro l
            simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff]
        have hnotmem : Fin.last (m + 1) ∉
            (Finset.univ.filter (fun j : Fin (m + 1) => i < j)).map
              ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩ := by
          simp [Fin.castSucc_ne_last]
        rw [hf_ins, Finset.prod_insert hnotmem, Finset.prod_map, hd_last, hd_cast i]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [hd_cast j]
      simp_rw [hinner, Finset.prod_mul_distrib]
      congr 1
      rw [Equiv.prod_comp e (fun k : Fin (m + 1) =>
        (y ((Equiv.swap 0 p) k.succ) - u * y p) / (y ((Equiv.swap 0 p) k.succ) - y p)),
        ← swap_zero_succ_map_eq_erase p, Finset.prod_map]
      rfl
    rw [hmon, hvratio, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  have hind : ∀ p : Fin (m + 2),
      (∑ e : Equiv.Perm (Fin (m + 1)),
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ))) =
        ∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), u ^ k := by
    intro p
    exact macdonald_poincare_sum (m + 1) (fun k : Fin (m + 1) => y ((Equiv.swap 0 p) k.succ))
      (hy.comp ((Equiv.swap 0 p).injective.comp (Fin.succ_injective (m + 1))))
      (fun k => hy0 ((Equiv.swap 0 p) k.succ)) u
  simp_rw [hind, ← Finset.sum_mul, mul_div_cancel_right₀ _ hnorm_ne]
  let yinv : Fin (m + 2) → K := fun r => (y r)⁻¹
  have hyinv : Function.Injective yinv := fun i j hij => hy (inv_injective hij)
  have hrecip : ∀ r : Fin (m + 2),
      (∏ s ∈ Finset.univ.erase r, y s) *
        (∏ s ∈ Finset.univ.erase r, (y s - u * y r) / (y s - y r)) =
      (∏ q : Fin (m + 2), y q) *
        (yinv r * ∏ s ∈ Finset.univ.erase r, (yinv r - u * yinv s) / (yinv r - yinv s)) := by
    intro r
    have hprod_erase : (∏ q : Fin (m + 2), y q) * yinv r = ∏ s ∈ Finset.univ.erase r, y s := by
      rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ r)]
      dsimp only [yinv]
      calc
        (y r * ∏ s ∈ Finset.univ.erase r, y s) * (y r)⁻¹
          = (y r * (y r)⁻¹) * ∏ s ∈ Finset.univ.erase r, y s := by ring
        _ = ∏ s ∈ Finset.univ.erase r, y s := by rw [mul_inv_cancel₀ (hy0 r), one_mul]
    have hratios : (∏ s ∈ Finset.univ.erase r, (y s - u * y r) / (y s - y r)) =
        ∏ s ∈ Finset.univ.erase r, (yinv r - u * yinv s) / (yinv r - yinv s) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsr : y s - y r ≠ 0 :=
        sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hs).1 (hy heq)
      have hr0 := hy0 r
      have hs0 := hy0 s
      dsimp only [yinv]
      field_simp [hr0, hs0, hsr]
    rw [← mul_assoc, hprod_erase, hratios]
  simp_rw [hrecip, ← Finset.mul_sum, lagrange_sum_mul_prod_sub_div yinv hyinv u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ r)]
  dsimp only [yinv]
  calc
    (y r * ∏ s ∈ Finset.univ.erase r, y s) * (y r)⁻¹
      = (y r * (y r)⁻¹) * ∏ s ∈ Finset.univ.erase r, y s := by ring
    _ = ∏ s ∈ Finset.univ.erase r, y s := by rw [mul_inv_cancel₀ (hy0 r), one_mul]

/-! ### Section 3: Unconditional single-column theorem (`∀ d, (lambda 0).val ≤ 1`), unconditional `d ≤ 2` theorem, weight lower bounds, and `main` -/

/-- Unconditional proof of Conjecture 1.2 for ALL single-column partitions (`(lambda 0).val ≤ 1`
for every weight `d : ℕ`, including `d = 0` and `d = 1`). -/
theorem main_of_first_le_one (d : ℕ) :
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    ∀ lambda ∈ parts, (lambda 0).val ≤ 1 →
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
        let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
        let hlP : (Fin (d + 1) → Fin (d + 1)) → F → F := fun p u =>
          let x : Fin (d + 1) → F := fun i =>
            algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
          let normalization := ∏ a : Fin (d + 1),
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
          (∑ sigma : Equiv.Perm (Fin (d + 1)),
            (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization
        hlP lambda t =
          ∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1) := by
  intro parts lambda hlambda hle1
  refine ⟨fun mu => if mu = lambda then 1 else 0, ?_, ?_⟩
  · intro mu _ k
    dsimp only
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> norm_num
    · simp
  · intro F t hlP
    have hsum_ind :
        (∑ mu ∈ parts,
          (if mu = lambda then (1 : Polynomial ℤ) else 0).eval₂ (Int.castRingHom F) t *
            hlP mu (t + 1)) = hlP lambda (t + 1) := by
      rw [Finset.sum_eq_single lambda]
      · simp
      · intro mu _ hne
        simp [hne]
      · intro hnotmem
        exact absurd hlambda hnotmem
    rw [hsum_ind]
    cases d with
    | zero =>
      have hl0 : lambda = fun _ => 0 := by
        ext i
        have hi := (lambda i).isLt
        simp only [Fin.val_zero]
        omega
      subst hl0
      have hhl0 : ∀ u : F, hlP (fun _ => 0) u = 1 := by
        intro u
        let x0 : Fin 1 → F := fun i =>
          algebraMap (MvPolynomial (Option (Fin 1)) ℚ) F (MvPolynomial.X (some i))
        have hx0_inj : Function.Injective x0 := varAt_some_injective 1
        have hx0_ne : ∀ i, x0 i ≠ 0 := varAt_some_ne_zero
        have hpoinc := macdonald_poincare_sum 1 x0 hx0_inj hx0_ne u
        simp only [Finset.range_one, Finset.prod_singleton, zero_add] at hpoinc
        have hnum_eq :
            (∑ sigma : Equiv.Perm (Fin 1),
              (∏ i : Fin 1, x0 (sigma i) ^ ((0 : Fin 1).val)) *
                ∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
                  (x0 (sigma i) - u * x0 (sigma j)) / (x0 (sigma i) - x0 (sigma j))) = 1 := by
          simpa using hpoinc
        have hden_eq :
            (∏ a : Fin 1,
              ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin 1 => (0 : Fin 1) = a).card,
                ∑ k ∈ Finset.range (j + 1), u ^ k) = 1 := by
          have hc1 : (Finset.univ.filter fun _i : Fin 1 => (0 : Fin 1) = 0).card = 1 := by decide
          rw [Fin.prod_univ_one, hc1]
          simp
        change (∑ sigma : Equiv.Perm (Fin 1),
            (∏ i : Fin 1, x0 (sigma i) ^ ((0 : Fin 1).val)) *
              ∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
                (x0 (sigma i) - u * x0 (sigma j)) / (x0 (sigma i) - x0 (sigma j))) /
          (∏ a : Fin 1,
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin 1 => (0 : Fin 1) = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k) = 1
        rw [hnum_eq, hden_eq, div_one]
      rw [hhl0 t, hhl0 (t + 1)]
    | succ m =>
      have hmem := (Finset.mem_filter.mp hlambda).2
      obtain ⟨hlast, hcast⟩ := single_col_shape_of_first_le_one hmem.1 hmem.2 hle1
      let xF : Fin (m + 2) → F := fun i =>
        algebraMap (MvPolynomial (Option (Fin (m + 2))) ℚ) F (MvPolynomial.X (some i))
      have hx_inj : Function.Injective xF := varAt_some_injective (m + 2)
      have hx_ne : ∀ i, xF i ≠ 0 := varAt_some_ne_zero
      have hnorm_t : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), t ^ k) ≠ 0 := by
        have hpos : 0 < MvPolynomial.eval (fun _ : Option (Fin (m + 2)) => (1 : ℚ))
            (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
              (MvPolynomial.X none : MvPolynomial (Option (Fin (m + 2))) ℚ) ^ k) := by
          rw [map_prod]
          refine Finset.prod_pos fun j _ => ?_
          rw [map_sum]
          refine Finset.sum_pos (fun k _ => by simp) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
        have hne : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
            (MvPolynomial.X none : MvPolynomial (Option (Fin (m + 2))) ℚ) ^ k) ≠ 0 := by
          intro hz; rw [hz, map_zero] at hpos; exact lt_irrefl 0 hpos
        have hmap : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), t ^ k) =
            algebraMap (MvPolynomial (Option (Fin (m + 2))) ℚ) F
              (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), MvPolynomial.X none ^ k) := by
          simp [t, map_prod, map_sum, map_pow]
        rw [hmap]
        intro hz
        rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (m + 2))) ℚ) F)] at hz
        exact hne (IsFractionRing.injective (MvPolynomial (Option (Fin (m + 2))) ℚ) F hz)
      have hnorm_t1 : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), (t + 1) ^ k) ≠ 0 := by
        have hpos : 0 < MvPolynomial.eval (fun _ : Option (Fin (m + 2)) => (1 : ℚ))
            (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
              ((MvPolynomial.X none + 1 : MvPolynomial (Option (Fin (m + 2))) ℚ)) ^ k) := by
          rw [map_prod]
          refine Finset.prod_pos fun j _ => ?_
          rw [map_sum]
          refine Finset.sum_pos (fun k _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
          rw [map_pow]
          exact pow_pos (by norm_num) k
        have hne : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
            ((MvPolynomial.X none + 1 : MvPolynomial (Option (Fin (m + 2))) ℚ)) ^ k) ≠ 0 := by
          intro hz; rw [hz, map_zero] at hpos; exact lt_irrefl 0 hpos
        have hmap : (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), (t + 1) ^ k) =
            algebraMap (MvPolynomial (Option (Fin (m + 2))) ℚ) F
              (∏ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
                (MvPolynomial.X none + 1) ^ k) := by
          simp [t, map_prod, map_sum, map_pow]
        rw [hmap]
        intro hz
        rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (m + 2))) ℚ) F)] at hz
        exact hne (IsFractionRing.injective (MvPolynomial (Option (Fin (m + 2))) ℚ) F hz)
      have ht_eq := single_col_closed_form xF hx_inj hx_ne lambda hlast hcast t hnorm_t
      have ht1_eq := single_col_closed_form xF hx_inj hx_ne lambda hlast hcast (t + 1) hnorm_t1
      exact ht_eq.trans ht1_eq.symm

lemma row2_transition_identity {K : Type*} [Field K] (a b c t : K)
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) :
    a ^ 2 * ((a - t * b) / (a - b) * ((a - t * c) / (a - c))) +
      b ^ 2 * ((b - t * a) / (b - a) * ((b - t * c) / (b - c))) +
      c ^ 2 * ((c - t * a) / (c - a) * ((c - t * b) / (c - b))) =
    (a ^ 2 * ((a - (t + 1) * b) / (a - b) * ((a - (t + 1) * c) / (a - c))) +
      b ^ 2 * ((b - (t + 1) * a) / (b - a) * ((b - (t + 1) * c) / (b - c))) +
      c ^ 2 * ((c - (t + 1) * a) / (c - a) * ((c - (t + 1) * b) / (c - b)))) +
    (b * c + a * c + a * b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hab))
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hac))
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hbc))
  field_simp [hab, hac, hbc, hba, hca, hcb]
  ring

/-- Unconditional proof of Conjecture 1.2 for all partitions of weight `d = 2`
(`P_{(2)}(t) = P_{(2)}(t + 1) + P_{(1,1)}(t + 1)` and `P_{(1,1)}(t) = P_{(1,1)}(t + 1)`). -/
theorem main_d_eq_two :
    let parts : Finset (Fin 3 → Fin 3) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = 2
    ∀ lambda ∈ parts,
      ∃ b : (Fin 3 → Fin 3) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let F := FractionRing (MvPolynomial (Option (Fin 3)) ℚ)
        let t : F := algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F (MvPolynomial.X none)
        let hlP : (Fin 3 → Fin 3) → F → F := fun p u =>
          let x : Fin 3 → F := fun i =>
            algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F (MvPolynomial.X (some i))
          let normalization := ∏ a : Fin 3,
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin 3 => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
          (∑ sigma : Equiv.Perm (Fin 3),
            (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin 3, ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j),
                (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization
        hlP lambda t =
          ∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1) := by
  intro parts lambda hlambda
  by_cases hle1 : (lambda 0).val ≤ 1
  · exact main_of_first_le_one 2 lambda hlambda hle1
  · let row2 : Fin 3 → Fin 3 := fun i => if i = 0 then 2 else 0
    let col2 : Fin 3 → Fin 3 := fun i => if i = 2 then 0 else 1
    have hmem := (Finset.mem_filter.mp hlambda).2
    have hl_eq : lambda = row2 := by
      have hsum := hmem.2
      rw [Fin.sum_univ_three] at hsum
      have h0_lt : (lambda 0).val < 3 := (lambda 0).isLt
      have h0_eq : (lambda 0).val = 2 := by omega
      have h1_eq : (lambda 1).val = 0 := by omega
      have h2_eq : (lambda 2).val = 0 := by omega
      ext i
      fin_cases i
      · simp [row2, h0_eq]
      · simp [row2, h1_eq]
      · simp [row2, h2_eq]
    subst hl_eq
    have hrow_mem : row2 ∈ parts := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [row2] at hij ⊢
      · simp [Fin.sum_univ_three, row2]
    have hcol_mem : col2 ∈ parts := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [col2] at hij ⊢
      · simp [Fin.sum_univ_three, col2]
    have hparts_eq : parts = {row2, col2} := by
      ext mu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hmu
        have hm := (Finset.mem_filter.mp hmu).2
        by_cases hm0 : (mu 0).val ≤ 1
        · right
          obtain ⟨hlast, hcast⟩ := single_col_shape_of_first_le_one hm.1 hm.2 hm0
          ext i
          fin_cases i
          · simpa [col2] using hcast 0
          · simpa [col2] using hcast 1
          · simpa [col2, Fin.last] using congrArg Fin.val hlast
        · left
          have hs := hm.2
          rw [Fin.sum_univ_three] at hs
          have hlt3 : (mu 0).val < 3 := (mu 0).isLt
          ext i
          fin_cases i <;> simp [row2] <;> omega
      · rintro (rfl | rfl)
        · exact hrow_mem
        · exact hcol_mem
    have hne_rc : row2 ≠ col2 := by
      intro h
      have h0 := congrFun h 0
      simp [row2, col2] at h0
    refine ⟨fun _ => 1, fun _ _ k => by rw [Polynomial.coeff_one]; split_ifs <;> norm_num, ?_⟩
    intro F t hlP
    rw [hparts_eq, Finset.sum_pair hne_rc]
    simp only [Polynomial.eval₂_one, one_mul]
    let x : Fin 3 → F := fun i =>
      algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F (MvPolynomial.X (some i))
    have hx_inj : Function.Injective x := varAt_some_injective 3
    have hx_ne : ∀ i, x i ≠ 0 := varAt_some_ne_zero
    have hnorm2_t : (∏ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1), t ^ k) ≠ 0 := by
      have h1t : (1 : F) + t ≠ 0 := by
        have ht : (1 : F) + t = algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F
            (1 + MvPolynomial.X none) := by simp [t]
        rw [ht]
        intro hz
        rw [← map_zero (algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F)] at hz
        have hp := IsFractionRing.injective (MvPolynomial (Option (Fin 3)) ℚ) F hz
        have hev := congrArg (MvPolynomial.eval (fun _ : Option (Fin 3) => (1 : ℚ))) hp
        norm_num at hev
      simp [Finset.prod_range_succ, Finset.sum_range_succ, h1t]
    have hnorm2_t1 : (∏ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1), (t + 1) ^ k) ≠ 0 := by
      have h2t : (1 : F) + (t + 1) ≠ 0 := by
        have ht : (1 : F) + (t + 1) = algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F
            (1 + (MvPolynomial.X none + 1)) := by simp [t]
        rw [ht]
        intro hz
        rw [← map_zero (algebraMap (MvPolynomial (Option (Fin 3)) ℚ) F)] at hz
        have hp := IsFractionRing.injective (MvPolynomial (Option (Fin 3)) ℚ) F hz
        have hev := congrArg (MvPolynomial.eval (fun _ : Option (Fin 3) => (1 : ℚ))) hp
        norm_num at hev
      simp [Finset.prod_range_succ, Finset.sum_range_succ, h2t]
    have hrow_t : hlP row2 t =
        ∑ r : Fin 3, x r ^ 2 * ∏ s ∈ Finset.univ.erase r, (x r - t * x s) / (x r - x s) :=
      single_row_closed_form (by decide : 1 ≤ 2) x hx_inj hx_ne row2
        (by simp [row2]) (fun i hi => by fin_cases i <;> simp [row2] at hi ⊢) t hnorm2_t
    have hrow_t1 : hlP row2 (t + 1) =
        ∑ r : Fin 3, x r ^ 2 * ∏ s ∈ Finset.univ.erase r, (x r - (t + 1) * x s) / (x r - x s) :=
      single_row_closed_form (by decide : 1 ≤ 2) x hx_inj hx_ne row2
        (by simp [row2]) (fun i hi => by fin_cases i <;> simp [row2] at hi ⊢) (t + 1) hnorm2_t1
    have hcol_t1 : hlP col2 (t + 1) = ∑ r : Fin 3, ∏ s ∈ Finset.univ.erase r, x s :=
      single_col_closed_form (m := 1) x hx_inj hx_ne col2
        (by simp [col2, Fin.last]) (fun k => by fin_cases k <;> simp [col2]) (t + 1) hnorm2_t1
    rw [hrow_t, hrow_t1, hcol_t1]
    have herase0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have herase1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have herase2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    simp only [Fin.sum_univ_three, herase0, herase1, herase2]
    rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr fun h => (by decide : (0 : Fin 3) ≠ 1) (hx_inj h)
    have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr fun h => (by decide : (0 : Fin 3) ≠ 2) (hx_inj h)
    have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr fun h => (by decide : (1 : Fin 3) ≠ 2) (hx_inj h)
    exact row2_transition_identity (x 0) (x 1) (x 2) t h01 h02 h12

/-- Unconditional proof of Conjecture 1.2 for all weights `d ≤ 2`. -/
theorem main_le_two {d : ℕ} (hd : d ≤ 2) :
    let parts : Finset (Fin (d + 1) → Fin (d + 1)) :=
      Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = d
    ∀ lambda ∈ parts,
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ parts, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
        let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
        let hlP : (Fin (d + 1) → Fin (d + 1)) → F → F := fun p u =>
          let x : Fin (d + 1) → F := fun i =>
            algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
          let normalization := ∏ a : Fin (d + 1),
            ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
              ∑ k ∈ Finset.range (j + 1), u ^ k
          (∑ sigma : Equiv.Perm (Fin (d + 1)),
            (∏ i, x (sigma i) ^ (p i).val) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization
        hlP lambda t =
          ∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlP mu (t + 1) := by
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · intro parts lambda hlambda
    exact main_of_first_le_one 0 lambda hlambda (by omega)
  · intro parts lambda hlambda
    exact main_of_first_le_one 1 lambda hlambda (Nat.lt_succ_iff.mp (lambda 0).isLt)
  · exact main_d_eq_two

lemma sum_first_two_le_weight {d : ℕ} (hd : 1 ≤ d)
    {lambda : Fin (d + 1) → Fin (d + 1)}
    (hsum : (∑ i : Fin (d + 1), (lambda i).val) = d) :
    (lambda 0).val + (lambda 1).val ≤ d := by
  have h01_ne : (0 : Fin (d + 1)) ≠ (1 : Fin (d + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hv
  have hsub : ({0, 1} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (d + 1) => (lambda i).val) hsub
  rw [Finset.sum_pair h01_ne, hsum] at hle
  exact hle

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_41155.main := by
  intro h1 h2 h3
  have hgoal :
      ∀ d : ℕ,
        ∀ lambda ∈ (Finset.univ.filter fun part : Fin (d + 1) → Fin (d + 1) =>
            Antitone part ∧ (∑ i, (part i).val) = d),
          ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
            (∀ mu ∈ (Finset.univ.filter fun part : Fin (d + 1) → Fin (d + 1) =>
                Antitone part ∧ (∑ i, (part i).val) = d),
              ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
            let t : FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ) :=
              algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ)
                (FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)) (MvPolynomial.X none)
            let hlP : (Fin (d + 1) → Fin (d + 1)) →
                FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ) →
                FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ) := fun part u =>
              let x : Fin (d + 1) → FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ) := fun i =>
                algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ)
                  (FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)) (MvPolynomial.X (some i))
              let normalization := ∏ a : Fin (d + 1),
                let multiplicity := (Finset.univ.filter fun i : Fin (d + 1) => part i = a).card
                ∏ j ∈ Finset.range multiplicity, ∑ k ∈ Finset.range (j + 1), u ^ k
              (∑ sigma : Equiv.Perm (Fin (d + 1)),
                (∏ i, x (sigma i) ^ (part i).val) *
                ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                  (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization
            hlP lambda t =
              ∑ mu ∈ (Finset.univ.filter fun part : Fin (d + 1) → Fin (d + 1) =>
                  Antitone part ∧ (∑ i, (part i).val) = d),
                (b mu).eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ))) t *
                  hlP mu (t + 1) := by
    intro d lambda hlambda
    by_cases hd2 : d ≤ 2
    · exact main_le_two hd2 lambda hlambda
    · have hd3 : 3 ≤ d := by omega
      by_cases hl0 : (lambda 0).val ≤ 1
      · exact main_of_first_le_one d lambda hlambda hl0
      · have hl0_ge2 : 2 ≤ (lambda 0).val := by omega
        by_cases hl1 : (lambda 1).val ≤ 1
        · obtain ⟨b, hb_nonneg, hb_poly⟩ := h1 d hd3 lambda hlambda hl0_ge2 hl1
          exact ⟨b, hb_nonneg, (expansion_iff_int_mvPolynomial d lambda b).mpr hb_poly⟩
        · have hl1_ge2 : 2 ≤ (lambda 1).val := by omega
          have hsum_d : (∑ i : Fin (d + 1), (lambda i).val) = d :=
            (Finset.mem_filter.mp hlambda).2.2
          have h01_le : (lambda 0).val + (lambda 1).val ≤ d :=
            sum_first_two_le_weight (by omega) hsum_d
          by_cases hl0_eq2 : (lambda 0).val = 2
          · have hd4 : 4 ≤ d := by omega
            obtain ⟨b, hb_nonneg, hb_poly⟩ := h2 d hd4 lambda hlambda hl0_eq2 hl1_ge2
            exact ⟨b, hb_nonneg, (expansion_iff_int_mvPolynomial d lambda b).mpr hb_poly⟩
          · have hl0_ge3 : 3 ≤ (lambda 0).val := by omega
            have hd5 : 5 ≤ d := by omega
            obtain ⟨b, hb_nonneg, hb_poly⟩ := h3 d hd5 lambda hlambda hl0_ge3 hl1_ge2
            exact ⟨b, hb_nonneg, (expansion_iff_int_mvPolynomial d lambda b).mpr hb_poly⟩
  exact hgoal

end OMA.R_arxiv_2610_41155_R1
