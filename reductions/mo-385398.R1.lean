import OMAStatements.S_mo_385398

/-!
# MO 385398: one integer evaluation decides the question in each dimension

The alternating sum of a monomial of degree at most (0+1+…+(n-1))
is a power determinant. If two exponents agree it vanishes, and otherwise
its exponents are a permutation of (0,1,…,n-1). This proves that the
whole alternating sum is a constant multiple of the Vandermonde determinant.
Evaluating at (1,2,…,n) therefore detects nonvanishing exactly.

Source: https://mathoverflow.net/questions/385398/a-vandermonde-type-of-determinants-summed-over-permutations
Credit: Fan Ge (question), Max Alekseyev and Fedor Petrov (alternation and coefficient observations).
-/

namespace OMA.R_mo_385398_R1

open Finset MvPolynomial
open OMA.S_mo_385398 (D)

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

private noncomputable def base (n : ℕ) : Poly n :=
  (Matrix.vandermonde (OMA.S_mo_385398.diffs n 1)).det

private noncomputable def vand (n : ℕ) : Poly n :=
  (Matrix.vandermonde (fun i : Fin n => (X i : Poly n))).det

private noncomputable def alt {n : ℕ} (p : Poly n) : Poly n :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : Poly n) * rename σ p

private theorem rename_base {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename (R := ℚ) σ (base n) = (Matrix.vandermonde (OMA.S_mo_385398.diffs n σ)).det := by
  classical
  unfold base
  change (rename (R := ℚ) σ).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, map_pow]
  congr 1
  simp only [OMA.S_mo_385398.diffs, map_sub, Equiv.Perm.one_apply]
  split <;> simp

private theorem D_eq_alt (n : ℕ) : D n = alt (base n) := by
  unfold D alt
  simp_rw [rename_base]

private theorem base_degree (n : ℕ) :
    (base n).totalDegree ≤ ∑ i : Fin n, (i : ℕ) := by
  classical
  rw [base, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) : Poly n) =
      C (R := ℚ) ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.vandermonde_apply]
  have hd (j : Fin n) : (OMA.S_mo_385398.diffs n 1 j).totalDegree ≤ 1 := by
    unfold OMA.S_mo_385398.diffs
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    split <;> simp [totalDegree_X]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (i : ℕ) (hd (σ i)))

private theorem exponents_are_perm {n : ℕ} (s : Fin n → ℕ)
    (hinj : Function.Injective s)
    (hsum : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s i = (σ i : ℕ) := by
  classical
  let values : Finset ℕ := Finset.univ.image s
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hinj]
  let sorted := values.orderEmbOfFin hcard
  have lower : ∀ k (hk : k < n), k ≤ sorted ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hs : sorted ⟨k, hkn⟩ < sorted ⟨k+1, hk⟩ :=
        sorted.strictMono (by exact Nat.lt_succ_self k)
      have hi := ih hkn
      omega
  have hsorted_sum : (∑ i : Fin n, sorted i) = ∑ i : Fin n, s i := by
    have h₁ : (∑ i : Fin n, sorted i) = ∑ v ∈ values, v := by
      have hi := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin n)))
        (g := (sorted : Fin n → ℕ)) sorted.injective.injOn
      rw [Finset.image_orderEmbOfFin_univ] at hi
      exact hi.symm
    exact h₁.trans (Finset.sum_image hinj.injOn)
  have hsorted (i : Fin n) : sorted i = (i : ℕ) := by
    by_contra hne
    have hlt : (∑ j : Fin n, (j : ℕ)) < ∑ j : Fin n, sorted j :=
      Finset.sum_lt_sum (fun j _ => lower j j.isLt)
        ⟨i, Finset.mem_univ _, by
          have hi := lower i i.isLt
          change (i : ℕ) ≤ sorted i at hi
          omega⟩
    rw [hsorted_sum] at hlt
    omega
  have hbound (i : Fin n) : s i < n := by
    have hm : s i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let j := (values.orderIsoOfFin hcard).symm ⟨s i, hm⟩
    have hj : sorted j = s i := by
      change ((values.orderIsoOfFin hcard) j : ℕ) = s i
      exact congrArg Subtype.val ((values.orderIsoOfFin hcard).apply_symm_apply ⟨s i, hm⟩)
    rw [← hj, hsorted]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨s i, hbound i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem alt_monomial {n : ℕ} (s : Fin n →₀ ℕ) (a : ℚ) :
    alt (monomial s a : Poly n) =
    C a * (Matrix.of fun (i j : Fin n) => (X i : Poly n) ^ s j).det := by
  classical
  rw [alt, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul, rename_C, map_prod, map_pow, rename_X, Matrix.of_apply]
  ring

private theorem alt_monomial_factor {n : ℕ} (s : Fin n →₀ ℕ) (a : ℚ)
    (h : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ c : ℚ, alt (monomial s a : Poly n) = C c * vand n := by
  classical
  rw [alt_monomial]
  by_cases hs : Function.Injective s
  · obtain ⟨σ, hσ⟩ := exponents_are_perm s hs h
    have hm : (Matrix.of fun (i j : Fin n) => (X i : Poly n) ^ s j) =
        (Matrix.vandermonde (fun i : Fin n => (X i : Poly n))).submatrix id σ := by
      ext i j
      simp [Matrix.vandermonde_apply, hσ]
    refine ⟨a * ((Equiv.Perm.sign σ : ℤ) : ℚ), ?_⟩
    rw [hm, Matrix.det_permute', map_mul, mul_assoc, vand]
    simp
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n, s i = s j ∧ i ≠ j := by
      by_contra! h
      exact hs h
    have hz : (Matrix.of fun (k l : Fin n) => (X k : Poly n) ^ s l).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro k
      simp [hij]
    exact ⟨0, by simp [hz]⟩

private theorem alt_sum {n : ℕ} {ι : Type} (t : Finset ι) (p : ι → Poly n) :
    alt (∑ i ∈ t, p i) = ∑ i ∈ t, alt (p i) := by
  unfold alt
  simp_rw [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem D_factor (n : ℕ) : ∃ c : ℚ, D n = C c * vand n := by
  classical
  have ha (s : (base n).support) :
      ∃ c : ℚ, alt (monomial s.1 (coeff s.1 (base n))) = C c * vand n := by
    have h := (le_totalDegree s.2).trans (base_degree n)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact alt_monomial_factor _ _ h
  choose c hc using ha
  refine ⟨∑ s : (base n).support, c s, ?_⟩
  rw [D_eq_alt, map_sum, Finset.sum_mul]
  have hbase : base n =
      ∑ s : (base n).support, monomial s.1 (coeff s.1 (base n)) := by
    exact (MvPolynomial.as_sum (base n)).trans
      (Finset.sum_coe_sort (base n).support
        (fun s => monomial s (coeff s (base n)))).symm
  conv_lhs => arg 1; rw [hbase]
  rw [alt_sum]
  exact Finset.sum_congr rfl fun s _ => hc s

private def intDiff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : ℤ :=
  ((σ k : ℕ) : ℤ) + 1 -
    if h : (k : ℕ) = 0 then 0 else ((σ ⟨k - 1, by omega⟩ : ℕ) : ℤ) + 1

/-- The signed Vandermonde sum at the consecutive integers 1 through n. -/
private def integerSum (n : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
    ∏ i : Fin n, ∏ j ∈ Ioi i, (intDiff σ j - intDiff σ i)

private theorem eval_D (n : ℕ) :
    eval (fun i : Fin n => ((i : ℕ) : ℚ) + 1) (D n) = (integerSum n : ℚ) := by
  let x : Fin n → ℚ := fun i => ((i : ℕ) : ℚ) + 1
  classical
  have hd (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      eval x (OMA.S_mo_385398.diffs n σ i) = (intDiff σ i : ℚ) := by
    unfold OMA.S_mo_385398.diffs intDiff
    rw [map_sub, eval_X, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    congr 1
    split <;> simp [x, *]
  change eval x (D n) = _
  rw [D, integerSum]
  push_cast
  simp only [map_sum, map_mul, map_intCast, Matrix.det_vandermonde, map_prod, map_sub, hd]

/-- Nonvanishing is equivalent to nonvanishing of the single integer above. -/
theorem nonzero_iff (n : ℕ) : D n ≠ 0 ↔ integerSum n ≠ 0 := by
  let x : Fin n → ℚ := fun i => ((i : ℕ) : ℚ) + 1
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    have hx' : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := by dsimp [x] at h; linarith
    exact_mod_cast hx'
  have hv : eval x (vand n) ≠ 0 := by
    rw [vand, RingHom.map_det]
    have he : (eval x).mapMatrix (Matrix.vandermonde fun i => (X i : Poly n)) =
        Matrix.vandermonde x := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [he]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have he : eval x (D n) = (integerSum n : ℚ) := eval_D n
  constructor
  · intro hn hz
    obtain ⟨c, hc⟩ := D_factor n
    have hz' : c * eval x (vand n) = 0 := by
      rw [hz, Int.cast_zero, hc, map_mul, eval_C] at he
      exact he
    have hc0 := (mul_eq_zero.mp hz').resolve_right hv
    exact hn (by simp [hc, hc0])
  · intro hn hz
    rw [hz, map_zero] at he
    exact hn (by exact_mod_cast he.symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
private theorem sum_dim_1 : integerSum 1 = 1 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
private theorem sum_dim_2 : integerSum 2 = 3 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
private theorem sum_dim_3 : integerSum 3 = 12 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
private theorem sum_dim_4 : integerSum 4 = 120 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
private theorem sum_dim_5 : integerSum 5 = -362880 := by decide

/-- Nonvanishing of the signed integer sum in even dimensions from six onward. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → integerSum (2 * k) ≠ 0

/-- Nonvanishing of the signed integer sum in odd dimensions from seven onward. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → integerSum (2 * k + 1) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_385398.main := by
  intro he ho n hn
  apply (nonzero_iff n).mpr
  by_cases small : n ≤ 5
  · interval_cases n <;>
      norm_num only [sum_dim_1, sum_dim_2, sum_dim_3, sum_dim_4, sum_dim_5, ne_eq]
  · have hk : 3 ≤ n / 2 := by omega
    have h : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases h with h | h
    · exact h ▸ he (n / 2) hk
    · exact h ▸ ho (n / 2) hk

end OMA.R_mo_385398_R1
