import OMAStatements.S_arxiv_2402_00648

/-!
# Generic critical count for Möbius alignment

Complete proof of the registered form of Conjecture 7.6(1) of
Duff and Rydell, Metric Multiview Geometry—a Catalogue in Low Dimensions.
Source: https://arxiv.org/html/2402.00648v2

We eliminate the intercept and amplitude, count the simple roots of a
polynomial of degree 3*n-8, and exclude the affine chart by a separate
nonzero real polynomial. Two polynomial pencils provide witnesses for
the genericity conditions used to build the exceptional polynomial.
-/


/-! Component: generic/CompiledGeneric.lean -/

namespace MobiusAlignment

open Polynomial Finset
open scoped Polynomial BigOperators

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def nodePoly (x : Fin n → R) : R[X] := Lagrange.nodal univ x

def omitPoly (x : Fin n → R) (i : Fin n) : R[X] := Lagrange.nodal (univ.erase i) x

def centeredNumer (x y : Fin n → R) : R[X] :=
  ∑ i, C ((n : R) * y i - ∑ j, y j) * omitPoly x i

def gram (x : Fin n → R) : R[X] :=
  C (n : R) * (∑ i, (omitPoly x i)^2) - (∑ i, omitPoly x i)^2

def criticalPoly (x y : Fin n → R) : R[X] :=
  C (2 : R) * (centeredNumer x y).derivative * gram x -
    centeredNumer x y * (gram x).derivative

theorem nodePoly_factor (x : Fin n → R) (i : Fin n) :
    nodePoly x = (X - C (x i)) * omitPoly x i :=
  Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)

theorem nodePoly_derivative (x : Fin n → R) :
    (nodePoly x).derivative = ∑ i, omitPoly x i :=
  Lagrange.derivative_nodal

theorem omitPoly_eval_self (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) :=
  Lagrange.eval_nodal

theorem omitPoly_eval_other (x : Fin n → R) {i j : Fin n} (h : j ≠ i) :
    (omitPoly x i).eval (x j) = 0 :=
  Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨h, mem_univ j⟩)

theorem node_mul_omit_derivative (x : Fin n → R) (i : Fin n) :
    nodePoly x * (omitPoly x i).derivative =
      (nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2 := by
  rw [nodePoly_factor x i, derivative_mul, derivative_X_sub_C]
  ring

theorem node_mul_second_derivative (x : Fin n → R) :
    nodePoly x * (nodePoly x).derivative.derivative =
      (nodePoly x).derivative^2 - ∑ i, (omitPoly x i)^2 := by
  calc
    _ = ∑ i, nodePoly x * (omitPoly x i).derivative := by
      rw [nodePoly_derivative, map_sum, mul_sum]
    _ = ∑ i, ((nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2) := by
      exact sum_congr rfl fun i _ => node_mul_omit_derivative x i
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← nodePoly_derivative, pow_two]

theorem gram_identity (x : Fin n → R) :
    gram x = (C (n : R) - 1) * (nodePoly x).derivative^2 -
      C (n : R) * nodePoly x * (nodePoly x).derivative.derivative := by
  rw [gram, ← nodePoly_derivative, mul_assoc, node_mul_second_derivative]
  ring

variable {K : Type*} [Field K] [CharZero K]

theorem exists_centeredNumer_eq (hn : 2 ≤ n) (x : Fin n → K) (hx : Function.Injective x)
    (f : K[X]) (hf : f.natDegree ≤ n - 2) : ∃ y : Fin n → K, centeredNumer x y = f := by
  classical
  let w : Fin n → K := fun i => f.eval (x i) / (omitPoly x i).eval (x i)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : f.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show f.natDegree < n by omega))
  have hcoeff := Lagrange.coeff_eq_sum hx.injOn hd
  have hzero : ∑ i, w i = 0 := by
    simpa [w, omitPoly_eval_self, coeff_eq_zero_of_natDegree_lt (show f.natDegree < n - 1 by omega)] using hcoeff.symm
  refine ⟨fun i => w i / n, ?_⟩
  have hsum : ∑ j, w j / (n : K) = 0 := by simp only [div_eq_mul_inv, ← Finset.sum_mul, hzero, zero_mul]
  calc
    centeredNumer x (fun i => w i / n) = ∑ i, C (w i) * omitPoly x i := by
      simp [centeredNumer, hsum, mul_div_cancel₀ _ hnK]
    _ = Lagrange.interpolate univ x (fun i => f.eval (x i)) := by
      rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
      refine sum_congr rfl fun i _ => ?_
      rw [← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
      simp only [w, omitPoly, div_eq_mul_inv, map_mul]
      ring
    _ = f := (Lagrange.eq_interpolate hx.injOn hd).symm

theorem omit_monic_degree [Nontrivial R] (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).IsMonicOfDegree (n-1) :=
  ⟨by simp [omitPoly, card_erase_of_mem], Lagrange.nodal_monic⟩

theorem shifted_omit_degree [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) (i : Fin n) :
    (omitPoly x i - X ^ (n-1)).natDegree ≤ n-2 := by
  have h := (omit_monic_degree x i).natDegree_sub_X_pow (by omega : n-1 ≠ 0)
  omega

theorem centeredNumer_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x y : Fin n → R) :
    (centeredNumer x y).natDegree ≤ n-2 := by
  let w := fun i => (n : R) * y i - ∑ j, y j
  have hw : ∑ i, w i = 0 := by simp [w, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  have hx : centeredNumer x y = ∑ i, C (w i) * (omitPoly x i - X ^ (n-1)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum, hw, map_zero, zero_mul, sub_zero]
    rfl
  rw [hx]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le ..).trans (shifted_omit_degree hn x i)

theorem variance_translation {S : Type*} [CommRing S] (a : Fin n → S) (b : S) :
    (n : S) * (∑ i, (a i - b)^2) - (∑ i, (a i - b))^2 =
      (n : S) * (∑ i, (a i)^2) - (∑ i, a i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem gram_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) :
    (gram x).natDegree ≤ 2 * (n-2) := by
  let u := fun i => omitPoly x i - X ^ (n-1)
  have du : ∀ i, (u i).natDegree ≤ n-2 := shifted_omit_degree hn x
  have hx : gram x = (n : R[X]) * (∑ i, (u i)^2) - (∑ i, u i)^2 := by
    simpa only [gram, map_natCast, u] using (variance_translation (omitPoly x) (X^(n-1))).symm
  have ds : (∑ i, u i).natDegree ≤ n-2 := natDegree_sum_le_of_forall_le _ _ fun i _ => du i
  have ds2 : (∑ i, (u i)^2).natDegree ≤ 2*(n-2) :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_pow_le).trans (by nlinarith [du i])
  rw [hx]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · have h := natDegree_C_mul_le (n : R) (∑ i, (u i)^2)
    rw [map_natCast] at h
    exact h.trans ds2
  · exact (natDegree_pow_le).trans (by nlinarith)

theorem weighted_derivative_natDegree_le (L Q : R[X]) (d : ℕ) (hd : 1 ≤ d)
    (hL : L.natDegree ≤ d) (hQ : Q.natDegree ≤ 2*d) :
    (C 2 * L.derivative * Q - L * Q.derivative).natDegree ≤ 3*d-2 := by
  have da : L.derivative.natDegree ≤ d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hL _)
  have db : Q.derivative.natDegree ≤ 2*d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hQ _)
  have A := (natDegree_C_mul_le (2:R) L.derivative).trans da
  have B₁ := natDegree_mul_le.trans (Nat.add_le_add A hQ)
  have B₂ := natDegree_mul_le.trans (Nat.add_le_add hL db)
  have B := (natDegree_sub_le (C (2:R) * L.derivative * Q) (L * Q.derivative)).trans
    (max_le (le_trans B₁ (by omega : d-1+2*d ≤ 3*d-1))
      (le_trans B₂ (by omega : d+(2*d-1) ≤ 3*d-1)))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases eq_or_lt_of_le (show 3*d-1 ≤ k by omega) with rfl | hl
  · rw [coeff_sub]
    rw [show 3*d-1 = (d-1)+(2*d) by omega, coeff_mul_add_eq_of_natDegree_le A hQ,
      show d-1+2*d = d+(2*d-1) by omega, coeff_mul_add_eq_of_natDegree_le hL db,
      coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [show d-1+1 = d by omega, show 2*d-1+1 = 2*d by omega, Nat.cast_sub hd,
      Nat.cast_sub (show 1 ≤ 2*d by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · exact coeff_eq_zero_of_natDegree_lt (B.trans_lt hl)

theorem criticalPoly_natDegree_le [Nontrivial R] (hn : 4 ≤ n) (x y : Fin n → R) :
    (criticalPoly x y).natDegree ≤ 3*n-8 := by
  have h := weighted_derivative_natDegree_le (centeredNumer x y) (gram x) (n-2)
    (by omega) (centeredNumer_natDegree_le (by omega) x y) (gram_natDegree_le (by omega) x)
  simpa only [criticalPoly, show 3*(n-2)-2 = 3*n-8 by omega] using h



theorem resultant_ne_zero_iff_coprime_of_bound {K : Type*} [Field K]
    (f g : K[X]) (N : ℕ) (hf : f ≠ 0) (hg : g.natDegree ≤ N) :
    f.resultant g f.natDegree N ≠ 0 ↔ IsCoprime f g := by
  have hpad := Polynomial.resultant_add_right_deg f g f.natDegree g.natDegree
    (N - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at hpad
  rw [hpad, Polynomial.coeff_natDegree, mul_ne_zero_iff]
  have hl : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  constructor
  · intro h
    by_contra hc
    exact h.2 (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf,hc⟩)
  · intro h
    exact ⟨pow_ne_zero _ hl, Polynomial.resultant_ne_zero f g h⟩

def goodParameterCertificate {A : Type*} [CommRing A] (F G : A[X]) (d : ℕ) : A :=
  F.coeff d * F.resultant F.derivative d F.derivative.natDegree *
    F.resultant G d G.natDegree

theorem map_goodParameterCertificate_ne_zero_iff {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (F G : A[X]) (d : ℕ)
    (hDeg : (F.map φ).natDegree ≤ d) (hd : 0 < d) :
    φ (goodParameterCertificate F G d) ≠ 0 ↔
      (F.map φ).natDegree = d ∧ (F.map φ).Separable ∧ IsCoprime (F.map φ) (G.map φ) := by
  rw [goodParameterCertificate, map_mul, map_mul, ← Polynomial.coeff_map,
    ← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map,
    ← Polynomial.derivative_map, mul_ne_zero_iff, mul_ne_zero_iff]
  have hn : (F.map φ).natDegree = d → F.map φ ≠ 0 := fun h hz => by simp [hz] at h; omega
  have hd_bound : (F.map φ).derivative.natDegree ≤ F.derivative.natDegree := by
    rw [Polynomial.derivative_map]
    exact Polynomial.natDegree_map_le
  constructor
  · rintro ⟨⟨hc,hs⟩,hg⟩
    have h := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDeg hc
    refine ⟨h, ?_, ?_⟩
    · exact (Polynomial.separable_def _).mpr
        ((resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mp (h.symm ▸ hs))
    · exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mp
        (h.symm ▸ hg)
  · rintro ⟨h,hs,hg⟩
    have hc : (F.map φ).coeff d ≠ 0 := by
      rw [← h, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hn h)
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mpr
        ((Polynomial.separable_def _).mp hs)
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mpr hg


theorem map_nodePoly {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) :
    (nodePoly x).map φ = nodePoly (φ ∘ x) := by
  simp [nodePoly, Lagrange.nodal, Polynomial.map_prod]

theorem map_omitPoly {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).map φ = omitPoly (φ ∘ x) i := by
  simp [omitPoly, Lagrange.nodal, Polynomial.map_prod]

theorem map_centeredNumer {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (centeredNumer x y).map φ = centeredNumer (φ ∘ x) (φ ∘ y) := by
  simp [centeredNumer, Polynomial.map_sum, map_omitPoly]

theorem map_gram {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) :
    (gram x).map φ = gram (φ ∘ x) := by
  simp [gram, Polynomial.map_sum, map_omitPoly]

theorem map_criticalPoly {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (criticalPoly x y).map φ = criticalPoly (φ ∘ x) (φ ∘ y) := by
  simp [criticalPoly, ← Polynomial.derivative_map, map_centeredNumer, map_gram, map_ofNat]

def forbiddenPoly (x y : Fin n → R) : R[X] := nodePoly x * centeredNumer x y * gram x

theorem map_forbiddenPoly {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (forbiddenPoly x y).map φ = forbiddenPoly (φ ∘ x) (φ ∘ y) := by
  simp [forbiddenPoly, map_nodePoly, map_centeredNumer, map_gram]

def RegularCriticalData (x y : Fin n → ℂ) : Prop :=
  ((criticalPoly x y).natDegree = 3*n-8 ∧ (criticalPoly x y).Separable ∧
      IsCoprime (criticalPoly x y) (forbiddenPoly x y)) ∧
  ((gram x).natDegree = 2*(n-2) ∧ (gram x).Separable ∧ IsCoprime (gram x) (centeredNumer x y))

abbrev ParameterRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℝ

def genericX (n : ℕ) (i : Fin n) : ParameterRing n := MvPolynomial.X (.inl i)
def genericY (n : ℕ) (i : Fin n) : ParameterRing n := MvPolynomial.X (.inr i)

def criticalCertificate (n : ℕ) : ParameterRing n :=
  goodParameterCertificate (criticalPoly (genericX n) (genericY n))
    (forbiddenPoly (genericX n) (genericY n)) (3*n-8) *
  goodParameterCertificate (gram (genericX n)) (centeredNumer (genericX n) (genericY n)) (2*(n-2))

theorem specialize_criticalCertificate (hn : 4 ≤ n) (φ : ParameterRing n →+* ℂ) :
    φ (criticalCertificate n) ≠ 0 ↔ RegularCriticalData (φ ∘ genericX n) (φ ∘ genericY n) := by
  let x := genericX n
  let y := genericY n
  have hH : ((criticalPoly x y).map φ).natDegree ≤ 3*n-8 :=
    Polynomial.natDegree_map_le.trans (criticalPoly_natDegree_le hn x y)
  have hQ : ((gram x).map φ).natDegree ≤ 2*(n-2) :=
    Polynomial.natDegree_map_le.trans (gram_natDegree_le (by omega) x)
  rw [criticalCertificate, map_mul, mul_ne_zero_iff,
    map_goodParameterCertificate_ne_zero_iff φ _ _ _ hH (by omega),
    map_goodParameterCertificate_ne_zero_iff φ _ _ _ hQ (by omega)]
  simp only [x, y, RegularCriticalData, map_criticalPoly, map_forbiddenPoly, map_gram, map_centeredNumer]

theorem exists_real_certificate_of_witness (hn : 4 ≤ n)
    (hw : ∃ x y : Fin n → ℂ, RegularCriticalData x y) :
    ∃ p : ParameterRing n, p ≠ 0 ∧ ∀ x y : Fin n → ℝ,
      p.eval (Sum.elim x y) ≠ 0 → RegularCriticalData (fun i => x i) (fun i => y i) := by
  obtain ⟨xw,yw,hw⟩ := hw
  let ψ : ParameterRing n →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Sum.elim xw yw)
  have hx : ψ ∘ genericX n = xw := by funext i; simp [ψ, genericX]
  have hy : ψ ∘ genericY n = yw := by funext i; simp [ψ, genericY]
  have hp : ψ (criticalCertificate n) ≠ 0 :=
    (specialize_criticalCertificate hn ψ).mpr (by simpa [hx,hy] using hw)
  refine ⟨criticalCertificate n, fun hz => hp (by rw [hz,map_zero]), ?_⟩
  intro x y hg
  let φ : ParameterRing n →+* ℂ := (algebraMap ℝ ℂ).comp (MvPolynomial.eval (Sum.elim x y))
  have hφ : φ (criticalCertificate n) ≠ 0 := by simpa [φ] using hg
  have hx : (φ ∘ genericX n) = fun i => (x i : ℂ) := by funext i; simp [φ, genericX]
  have hy : (φ ∘ genericY n) = fun i => (y i : ℂ) := by funext i; simp [φ, genericY]
  simpa [hx,hy] using (specialize_criticalCertificate hn φ).mp hφ

theorem exists_nodes_of_separable_monic (P : ℂ[X]) (hm : P.Monic) (hs : P.Separable)
    (hd : P.natDegree = n) : ∃ x : Fin n → ℂ, Function.Injective x ∧ nodePoly x = P := by
  classical
  let s := P.roots.toFinset
  have hcard : Fintype.card s = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin n → ℂ := fun i => (e i).val
  refine ⟨x, Subtype.val_injective.comp e.injective, ?_⟩
  calc
    nodePoly x = ∏ i : s, (X - C (i : ℂ)) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = ∏ z ∈ s, (X - C z) := Finset.prod_coe_sort s (fun z : ℂ => (X : ℂ[X])-C z)
    _ = (P.roots.map (fun z => X - C z)).prod := by
      change (s.val.map (fun z => (X : ℂ[X]) - C z)).prod = _
      rw [show s.val = P.roots by exact (Multiset.toFinset_val _).trans (Polynomial.nodup_roots hs).dedup]
    _ = P := ((IsAlgClosed.splits P).eq_prod_roots_of_monic hm).symm

theorem exists_regularCriticalData_of_polynomials (hn : 4 ≤ n) (P L Q H : ℂ[X])
    (hPm : P.Monic) (hPd : P.natDegree = n) (hPs : P.Separable)
    (hLd : L.natDegree ≤ n-2)
    (hQdef : Q = (C (n : ℂ)-1) * P.derivative^2 - C (n : ℂ)*P*P.derivative.derivative)
    (hHdef : H = C 2 * L.derivative * Q - L * Q.derivative)
    (hQd : Q.natDegree = 2*(n-2)) (hQs : Q.Separable)
    (hHd : H.natDegree = 3*n-8) (hHs : H.Separable)
    (hHP : IsCoprime H P) (hHQ : IsCoprime H Q) (hHL : IsCoprime H L) :
    ∃ x y : Fin n → ℂ, RegularCriticalData x y := by
  obtain ⟨x,hx,hP⟩ := exists_nodes_of_separable_monic P hPm hPs hPd
  obtain ⟨y,hL⟩ := exists_centeredNumer_eq (by omega) x hx L hLd
  have hQ : gram x = Q := by rw [gram_identity, hP, hQdef]
  have hH : criticalPoly x y = H := by rw [criticalPoly, hL, hQ, hHdef]
  have hQL : IsCoprime Q L := by
    obtain ⟨a,b,hab⟩ := hHQ
    refine ⟨a * C 2 * L.derivative + b, -(a * Q.derivative), ?_⟩
    rw [hHdef] at hab
    calc
      _ = a * (C 2 * L.derivative * Q - L * Q.derivative) + b * Q := by ring
      _ = 1 := hab
  refine ⟨x,y,?_⟩
  rw [RegularCriticalData, forbiddenPoly, hH, hP, hL, hQ]
  exact ⟨⟨hHd, hHs, (hHP.mul_right hHL).mul_right hHQ⟩, hQd, hQs, hQL⟩

end

end MobiusAlignment


/-! Component: pencils/PencilComponents.lean -/

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem coprime_iff_no_common_root (A B : K[X]) :
    IsCoprime A B ↔ ∀ z : K, A.eval z ≠ 0 ∨ B.eval z ≠ 0 := by
  simpa only [Polynomial.coe_aeval_eq_eval] using
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K A B

/-- The only exceptional pencil parameters occur at images of critical
points of the rational function A/B. -/
theorem finite_inseparable_pencil (A B : K[X]) (hAB : IsCoprime A B)
    (hW : wronskian A B ≠ 0) :
    {c : K | ¬ (A - C c * B).Separable}.Finite := by
  classical
  apply ((Polynomial.finite_setOfPred_isRoot hW).image
    (fun z : K => A.eval z / B.eval z)).subset
  intro c hc
  change ¬ (A - C c * B).Separable at hc
  rw [Polynomial.separable_def, coprime_iff_no_common_root] at hc
  push Not at hc
  obtain ⟨z, hz, hd⟩ := hc
  simp only [eval_sub, eval_mul, eval_C] at hz
  simp only [map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at hd
  have hB : B.eval z ≠ 0 := by
    intro hzero
    have hA : A.eval z = 0 := by simpa [hzero] using hz
    exact ((coprime_iff_no_common_root A B).mp hAB z).elim (· hA) (· hzero)
  have hz' : A.eval z = c * B.eval z := sub_eq_zero.mp hz
  have hd' : A.derivative.eval z = c * B.derivative.eval z := sub_eq_zero.mp hd
  refine ⟨z, ?_, (div_eq_iff hB).mpr hz'⟩
  change (wronskian A B).eval z = 0
  simp only [wronskian, eval_sub, eval_mul, hz', hd']
  ring

theorem finite_inseparable_pencil_of_pos_degree [CharZero K]
    (A B : K[X]) (hAB : IsCoprime A B) (hA : 0 < A.natDegree) :
    {c : K | ¬ (A - C c * B).Separable}.Finite := by
  apply finite_inseparable_pencil A B hAB
  intro h
  exact (Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hA))
    ((hAB.wronskian_eq_zero_iff.mp h).1)

/-- One can simultaneously exclude an arbitrary prescribed finite set of parameters. -/
theorem exists_separable_pencil_avoiding [CharZero K] (A B : K[X])
    (hAB : IsCoprime A B) (hA : 0 < A.natDegree)
    (bad : Set K) (hbad : bad.Finite) :
    ∃ c : K, (A - C c * B).Separable ∧ c ∉ bad := by
  classical
  obtain ⟨c, hc⟩ := ((finite_inseparable_pencil_of_pos_degree A B hAB hA).union hbad).exists_notMem
  exact ⟨c, by simpa using hc⟩

noncomputable def rootSetEquivFin (H : K[X]) (hH : H.Separable) :
    H.rootSet K ≃ Fin H.natDegree :=
  Fintype.equivFinOfCardEq <|
    Polynomial.card_rootSet_eq_natDegree hH (IsAlgClosed.splits _)

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem finite_noncoprime_pencil (A B R : K[X]) (hAB : IsCoprime A B) (hR : R ≠ 0) :
    {c : K | ¬ IsCoprime (A - C c * B) R}.Finite := by
  classical
  apply ((Polynomial.finite_setOfPred_isRoot hR).image
    (fun z : K => A.eval z / B.eval z)).subset
  intro c hc
  change ¬ IsCoprime (A - C c * B) R at hc
  rw [coprime_iff_no_common_root] at hc
  push Not at hc
  obtain ⟨z, hz, hr⟩ := hc
  simp only [eval_sub, eval_mul, eval_C] at hz
  have hB : B.eval z ≠ 0 := by
    intro hzero
    have hA : A.eval z = 0 := by simpa [hzero] using hz
    exact ((coprime_iff_no_common_root A B).mp hAB z).elim (· hA) (· hzero)
  exact ⟨z, hr, (div_eq_iff hB).mpr (sub_eq_zero.mp hz)⟩

end MobiusAlignment

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def evalZeroEquivFin {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H.Separable) : {z : K // H.eval z = 0} ≃ Fin H.natDegree :=
  (Equiv.subtypeEquivRight (fun z : K => by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.mem_rootSet_of_ne hH.ne_zero (S := K) (a := z)).symm)).trans
    (rootSetEquivFin H hH)

end MobiusAlignment

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def gramOfPolynomial (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ) - 1) * P.derivative ^ 2 - C (n : ℂ) * P * P.derivative.derivative

noncomputable def sparseBase (k : ℕ) : ℂ[X] := X ^ (k + 4) + X ^ (k + 2)

theorem natDegree_sparseBase (k : ℕ) : (sparseBase k).natDegree = k + 4 := by
  unfold sparseBase
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simp only [natDegree_X_pow]
  omega

theorem monic_sparseBase (k : ℕ) : (sparseBase k).Monic := by
  unfold sparseBase
  apply Polynomial.Monic.add_of_left (monic_X_pow _)
  simp only [degree_X_pow]
  exact_mod_cast (by omega : k + 2 < k + 4)

set_option maxHeartbeats 1400000 in
theorem gram_sparseBase (k : ℕ) :
    gramOfPolynomial (k + 4) (sparseBase k) =
      C (-2 * ((k : ℂ) + 4)) * X ^ (2*k+4) +
      C (2 * ((k : ℂ) + 2)) * X ^ (2*k+2) := by
  have hd : (sparseBase k).derivative =
      C ((k+4 : ℕ) : ℂ) * X^(k+3) + C ((k+2 : ℕ) : ℂ) * X^(k+1) := by
    simp only [sparseBase, map_add, derivative_X_pow,
      show k+4-1 = k+3 by omega, show k+2-1 = k+1 by omega]
  have hdd : (sparseBase k).derivative.derivative =
      C (((k+4 : ℕ) : ℂ) * (k+3 : ℕ)) * X^(k+2) +
      C (((k+2 : ℕ) : ℂ) * (k+1 : ℕ)) * X^k := by
    rw [hd, map_add, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
    simp only [show k+3-1 = k+2 by omega, show k+1-1 = k by omega]
  rw [gramOfPolynomial, hdd, hd, sparseBase]
  simp only [show 2*k = k+k by omega, pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    map_sub, map_mul, map_add, map_neg, map_natCast, map_ofNat, map_one, pow_one]
  ring

theorem natDegree_gram_sparseBase (k : ℕ) :
    (gramOfPolynomial (k + 4) (sparseBase k)).natDegree = 2*k + 4 := by
  rw [gram_sparseBase]
  have ha : -2 * ((k : ℂ) + 4) ≠ 0 := by
    norm_num
    exact_mod_cast (by omega : k + 4 ≠ 0)
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X_pow]
  rw [natDegree_C_mul ha, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_mul_le ..)
  simp only [natDegree_C, natDegree_X_pow, zero_add]
  omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem sparse_perturb_degree (k : ℕ) (a c : ℂ) :
    (sparseBase k + C a * X + C c : ℂ[X]).natDegree = k + 4 := by
  have h₁ : (C a * X : ℂ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le (p := C a) (q := (X : ℂ[X])))
  have h₂ : (sparseBase k + C a * X).natDegree = k + 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_sparseBase]
    rw [natDegree_sparseBase]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt, h₂]
  simp [h₂]

theorem sparse_perturb_monic (k : ℕ) (a c : ℂ) :
    (sparseBase k + C a * X + C c : ℂ[X]).Monic := by
  rw [Monic, Polynomial.leadingCoeff,
    sparse_perturb_degree, coeff_add, coeff_add]
  have h₁ : (C a * X : ℂ[X]).coeff (k+4) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    simp
  have h₂ : (C c : ℂ[X]).coeff (k+4) = 0 := by simp
  rw [h₁, h₂, add_zero, add_zero, ← natDegree_sparseBase, coeff_natDegree]
  exact monic_sparseBase _

/-- Perturbing the linear and constant coefficients only affects terms below
the leading term of the Gram polynomial. -/
theorem gram_sparse_perturb_degree (k : ℕ) (a c : ℂ) :
    (gramOfPolynomial (k+4) (sparseBase k + C a * X + C c)).natDegree = 2*k+4 := by
  let B := sparseBase k
  let E : ℂ[X] := C a * X + C c
  let m : ℂ := (k : ℂ) + 4
  have hE : E.natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · simpa using (natDegree_mul_le (p := C a) (q := (X : ℂ[X])))
    · simp
  have hd : E.derivative = C a := by simp [E]
  have hsplit : gramOfPolynomial (k+4) (B+E) = gramOfPolynomial (k+4) B +
      (C (m-1) * (2 * C a * B.derivative + C a ^ 2) -
        C m * E * B.derivative.derivative) := by
    simp only [gramOfPolynomial, map_add, hd, derivative_C, add_zero]
    simp only [m, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hdB : B.derivative.natDegree = k+3 := by
    simp [B, natDegree_sparseBase, natDegree_derivative]
  have hdB₂ : B.derivative.derivative.natDegree = k+2 := by
    rw [natDegree_derivative, hdB]
    omega
  have hC (z : ℂ) (g : ℂ[X]) : (C z * g).natDegree ≤ g.natDegree := by
    simpa using natDegree_mul_le (p := C z) (q := g)
  have hpart₁ : (2 * C a * B.derivative : ℂ[X]).natDegree ≤ k+3 := by
    change (C 2 * C a * B.derivative : ℂ[X]).natDegree ≤ _
    rw [← map_mul]
    simpa only [hdB] using hC (2*a) B.derivative
  have hpart₂ : ((C a : ℂ[X])^2).natDegree ≤ k+3 := by
    rw [← map_pow]
    simp
  have hpart₃ : (C m * E * B.derivative.derivative).natDegree ≤ k+3 := by
    apply (natDegree_mul_le ..).trans
    have h := (hC m E).trans hE
    omega
  have hsmall : (C (m-1) * (2 * C a * B.derivative + C a ^ 2) -
        C m * E * B.derivative.derivative).natDegree ≤ k+3 := by
    refine (natDegree_sub_le ..).trans (max_le ?_ hpart₃)
    exact (hC _ _).trans ((natDegree_add_le ..).trans (max_le hpart₁ hpart₂))
  change (gramOfPolynomial (k+4) (B + C a * X + C c)).natDegree = _
  rw [add_assoc, show C a * X + C c = E by rfl, hsplit, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_gram_sparseBase k
  · change _ < (gramOfPolynomial (k+4) (sparseBase k)).natDegree
    rw [natDegree_gram_sparseBase]
    omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_separable_gram (n : ℕ) (hn : 4 ≤ n) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ P.Separable ∧
      (gramOfPolynomial n P).Separable ∧
      (gramOfPolynomial n P).natDegree = 2*n-4 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  let B := sparseBase k
  have degB : B.natDegree = k+4 := natDegree_sparseBase k
  have degB₂ : B.derivative.derivative.natDegree = k+2 := by
    rw [natDegree_derivative, natDegree_derivative, degB]
    omega
  have neB₂ : B.derivative.derivative ≠ 0 := by
    intro h
    simp [h] at degB₂
  obtain ⟨a, ha⟩ := (finite_noncoprime_pencil B.derivative 1 B.derivative.derivative
    isCoprime_one_right neB₂).exists_notMem
  have hB : IsCoprime (B.derivative - C a) B.derivative.derivative := by
    simpa only [Set.mem_ofPred_eq, mul_one, not_not] using ha
  let A := B + C (-a) * X
  have hAdeg : A.natDegree = k+4 := by
    simpa [A, B] using sparse_perturb_degree k (-a) 0
  have dA : A.derivative = B.derivative - C a := by simp [A, derivative_C_mul_X, sub_eq_add_neg]
  have ddA : A.derivative.derivative = B.derivative.derivative := by simp [dA]
  have hAd : IsCoprime A.derivative A.derivative.derivative := by rwa [ddA, dA]
  let G := gramOfPolynomial (k+4) A
  let N : ℂ := k+4
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (by omega : k+4 ≠ 0)
  have hN' : N-1 ≠ 0 := by
    dsimp [N]
    have h : (k:ℂ)+4-1 = ((k+3:ℕ):ℂ) := by push_cast; ring
    rw [h]
    exact_mod_cast (by omega : k+3 ≠ 0)
  have hGdeg : G.natDegree = 2*k+4 := by
    simpa [G, A, B] using gram_sparse_perturb_degree k (-a) 0
  have hcop : IsCoprime G (-(C N * A.derivative.derivative)) := by
    apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : A.derivative.derivative.eval z = 0
    · left
      have hp := ((coprime_iff_no_common_root ..).mp hAd z).resolve_right (not_not.mpr hz)
      simpa [G, gramOfPolynomial, N, hz, hN', hp] using
        (mul_ne_zero hN' (pow_ne_zero 2 hp))
    · right
      simpa only [eval_neg, eval_mul, eval_C, neg_ne_zero] using mul_ne_zero hN hz
  have hbad := finite_inseparable_pencil_of_pos_degree A 1 isCoprime_one_right (by omega)
  obtain ⟨c, hG, hc⟩ := exists_separable_pencil_avoiding G _ hcop (by omega) _ hbad
  have hPsep : (A - C c).Separable := by
    simpa only [Set.mem_ofPred_eq, not_not, mul_one] using hc
  have hP (c : ℂ) : A - C c = sparseBase k + C (-a) * X + C (-c) := by
    simp [A, B, sub_eq_add_neg]
  refine ⟨A-C c, ?_, ?_, hPsep, ?_, ?_⟩
  · rw [hP]; exact sparse_perturb_monic .. 
  · rw [hP]; exact sparse_perturb_degree ..
  · have hh : gramOfPolynomial (k+4) (A - C c) = G - C c * (-(C N * A.derivative.derivative)) := by
      simp only [G, gramOfPolynomial, map_sub, derivative_C, sub_zero, Nat.cast_add,
        Nat.cast_ofNat, N]
      ring
    exact hh.symm ▸ hG
  · rw [hP, gram_sparse_perturb_degree]
    omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def pencilCritical (L Q : ℂ[X]) : ℂ[X] :=
  C 2 * L.derivative * Q - L * Q.derivative

private theorem natDegree_euler_remainder (Q : ℂ[X]) (m : ℕ) (hm : Q.natDegree = m+1) :
    (C ((m+1:ℕ):ℂ) * Q - X*Q.derivative).natDegree ≤ m := by
  let E := C ((m+1:ℕ):ℂ) * Q - X*Q.derivative
  have hzero : E.coeff (m+1) = 0 := by
    simp only [E, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring
  have U : E.natDegree ≤ m+1 := by
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · simpa only [natDegree_C, zero_add, hm] using (natDegree_mul_le (p := C ((m+1:ℕ):ℂ)) (q := Q))
    · simpa [natDegree_derivative, hm, Nat.add_comm] using
        (natDegree_mul_le (p := (X : ℂ[X])) (q := Q.derivative))
  change E.natDegree ≤ m
  by_contra! h
  have he : E.natDegree = m+1 := by omega
  have hn : E ≠ 0 := by intro hz; simp [hz] at he
  exact (leadingCoeff_ne_zero.mpr hn) (by simpa only [← coeff_natDegree, he] using hzero)

private theorem exists_shift_full_degree (Q : ℂ[X]) (D : ℕ) (hD : 2 ≤ D)
    (hQ : Q.natDegree = 2*D) :
    ∃ s : ℂ, Q.derivative.eval s ≠ 0 ∧
      (C ((2*D:ℕ):ℂ) * Q - (X-C s) * Q.derivative).natDegree = 2*D-1 := by
  let j := 2*D-1
  have hj : j+1 = 2*D := by dsimp [j]; omega
  have dq : Q.derivative.natDegree = j := by rw [natDegree_derivative, hQ]
  have hq : Q.derivative ≠ 0 := by
    exact derivative_ne_zero.mpr (by omega)
  have hz : Q.derivative.coeff j ≠ 0 := by rw [← dq, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq
  let E : ℂ[X] := C ((2*D:ℕ):ℂ) * Q - X * Q.derivative
  have hE : E.natDegree ≤ j := by
    dsimp [E]
    rw [← hj]
    exact natDegree_euler_remainder Q j (hQ.trans hj.symm)
  let forbidden := -E.coeff j / Q.derivative.coeff j
  obtain ⟨s, hs⟩ := ((finite_setOfPred_isRoot hq).union (Set.finite_singleton forbidden)).exists_notMem
  have hs₁ : Q.derivative.eval s ≠ 0 := fun hx => hs (Or.inl hx)
  have hs₂ : s ≠ forbidden := fun hx => hs (Or.inr hx)
  refine ⟨s, hs₁, ?_⟩
  have hep : C ((2*D:ℕ):ℂ) * Q - (X-C s) * Q.derivative = E + C s * Q.derivative := by
    dsimp [E]; ring
  rw [hep]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_add_le ..).trans (max_le hE ?_)
    simpa only [natDegree_C, zero_add, dq] using natDegree_mul_le (p := C s) (q := Q.derivative)
  · rw [coeff_add, coeff_C_mul]
    intro h
    apply hs₂
    exact (eq_div_iff hz).mpr (by linear_combination h)

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_separable_critical (Q P : ℂ[X]) (D : ℕ) (hD : 2 ≤ D)
    (hQ : Q.natDegree = 2*D) (hSep : Q.Separable) (hP : P ≠ 0) :
    ∃ L : ℂ[X], L.natDegree = D ∧
      (pencilCritical L Q).natDegree = 3*D-2 ∧
      (pencilCritical L Q).Separable ∧ IsCoprime (pencilCritical L Q) P ∧
      IsCoprime (pencilCritical L Q) Q ∧ IsCoprime (pencilCritical L Q) L := by
  classical
  obtain ⟨s, hs, hsdeg⟩ := exists_shift_full_degree Q D hD hQ
  let T : ℂ[X] := X-C s
  let M := T^D
  let H := pencilCritical M Q
  have hTdeg : T.natDegree = 1 := by simp [T]
  have degM : M.natDegree = D := by simp [M, natDegree_pow, hTdeg]
  have dM : M.derivative = C (D:ℂ) * T^(D-1) := by
    simp [M, T, derivative_pow, mul_comm, mul_left_comm]
  have factor : H = T^(D-1) * (C ((2*D:ℕ):ℂ)*Q - T*Q.derivative) := by
    have hM : M = T^(D-1) * T := by
      change T^D = _
      rw [← pow_succ, show D-1+1 = D by omega]
    dsimp only [H, pencilCritical]
    rw [dM, hM]
    simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul]
    ring
  have degH : H.natDegree = 3*D-2 := by
    rw [factor, natDegree_mul]
    · rw [natDegree_pow, hTdeg, hsdeg]
      omega
    · apply pow_ne_zero
      exact X_sub_C_ne_zero s
    · intro hzero
      change (_ - T * _).natDegree = _ at hsdeg
      rw [hzero, natDegree_zero] at hsdeg
      omega
  have hHQ : IsCoprime H (-Q.derivative) := by
    apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : Q.derivative.eval z = 0
    · left
      have hqz : Q.eval z ≠ 0 :=
        ((coprime_iff_no_common_root ..).mp hSep z).resolve_right (not_not.mpr hz)
      have htz : z-s ≠ 0 := fun h => hs ((sub_eq_zero.mp h) ▸ hz)
      have hDn : (D:ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      simp [H, pencilCritical, hz, dM, T, hDn, htz, hqz]
    · right; simpa using hz
  let badP := {b : ℂ | ¬ IsCoprime (H - C b * (-Q.derivative)) P}
  let badQ := {b : ℂ | ¬ IsCoprime (M - C b * 1) Q}
  let badL := {b : ℂ | ¬(M - C b * 1).Separable}
  have hfP : badP.Finite := finite_noncoprime_pencil _ _ _ hHQ hP
  have hfQ : badQ.Finite := finite_noncoprime_pencil _ _ _ isCoprime_one_right hSep.ne_zero
  have hfL : badL.Finite := finite_inseparable_pencil_of_pos_degree _ _ isCoprime_one_right (by omega)
  obtain ⟨b, hHsep, hb⟩ := exists_separable_pencil_avoiding H _ hHQ (by omega)
    ((badP ∪ badQ) ∪ badL) ((hfP.union hfQ).union hfL)
  let L := M - C b
  have hconst : pencilCritical L Q = H - C b * (-Q.derivative) := by
    simp only [L, H, pencilCritical, map_sub, derivative_C, sub_zero]
    ring
  have copP : IsCoprime (pencilCritical L Q) P := by
    rw [hconst]
    by_contra h
    exact hb (Or.inl (Or.inl h))
  have copQ : IsCoprime L Q := by
    by_contra h
    exact hb (Or.inl (Or.inr (by simpa [badQ, L] using h)))
  have sepL : L.Separable := by
    by_contra h
    exact hb (Or.inr (by simpa [badL, L] using h))
  refine ⟨L, ?_, ?_, hconst.symm ▸ hHsep, copP, ?_, ?_⟩
  · change (M - C b).natDegree = D
    rw [natDegree_sub_eq_left_of_natDegree_lt, degM]
    simp [degM]; omega
  · rw [hconst, natDegree_sub_eq_left_of_natDegree_lt, degH]
    have hb₁ := natDegree_mul_le (p := C b) (q := -Q.derivative)
    simp only [natDegree_C, zero_add, natDegree_neg, natDegree_derivative, hQ] at hb₁
    omega
  · apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : Q.eval z = 0
    · left
      have hx := ((coprime_iff_no_common_root ..).mp copQ z).resolve_right (not_not.mpr hz)
      have hy := ((coprime_iff_no_common_root ..).mp hSep z).resolve_left (not_not.mpr hz)
      simp [pencilCritical, hz, hx, hy]
    · exact Or.inr hz
  · apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : L.eval z = 0
    · left
      have hx := ((coprime_iff_no_common_root ..).mp copQ z).resolve_left (not_not.mpr hz)
      have hy := ((coprime_iff_no_common_root ..).mp sepL z).resolve_left (not_not.mpr hz)
      simp [pencilCritical, hz, hx, hy]
    · exact Or.inr hz

end MobiusAlignment


/-! Component: generic/PencilBridge.lean -/

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_regularCriticalData (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → ℂ, RegularCriticalData x y := by
  obtain ⟨P,hPm,hPd,hPs,hQs,hQd⟩ := exists_separable_gram n hn
  let Q := gramOfPolynomial n P
  have hQdeg : Q.natDegree = 2*(n-2) := hQd.trans (by omega)
  obtain ⟨L,hLd,hHd,hHs,hHP,hHQ,hHL⟩ :=
    exists_separable_critical Q P (n-2) (by omega) hQdeg hQs hPm.ne_zero
  apply exists_regularCriticalData_of_polynomials hn P L Q (pencilCritical L Q)
    hPm hPd hPs hLd.le _ rfl hQdeg hQs (hHd.trans (by omega)) hHs hHP hHQ hHL
  simp only [Q, gramOfPolynomial, map_sub, map_one]

end MobiusAlignment


/-! Component: assembly/NormalEquations.lean -/

namespace MobiusAlignment

open scoped BigOperators

section Field

variable {K : Type*} [Field K]

/-- Elimination of the intercept and amplitude in the three moment equations. -/
theorem three_moments_iff
    (N S T V Y Z R a b : K)
    (hN : N ≠ 0) (hG : N * T - S ^ 2 ≠ 0) :
    (N * a + b * S = Y ∧ a * S + b * T = Z ∧ a * T + b * V = R) ↔
      a = (Y - ((N * Z - Y * S) / (N * T - S ^ 2)) * S) / N ∧
      b = (N * Z - Y * S) / (N * T - S ^ 2) ∧
      (N * R - Y * T) * (N * T - S ^ 2) =
        (N * Z - Y * S) * (N * V - S * T) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hbG : b * (N * T - S ^ 2) = N * Z - Y * S := by
      linear_combination N * h1 - S * h0
    have hbD : b * (N * V - S * T) = N * R - Y * T := by
      linear_combination N * h2 - T * h0
    have hb : b = (N * Z - Y * S) / (N * T - S ^ 2) :=
      (eq_div_iff hG).2 hbG
    refine ⟨?_, hb, ?_⟩
    · rw [← hb]
      apply (eq_div_iff hN).2
      linear_combination h0
    · linear_combination (N * V - S * T) * hbG - (N * T - S ^ 2) * hbD
  · rintro ⟨ha, hb, hH⟩
    have hbG : b * (N * T - S ^ 2) = N * Z - Y * S :=
      (eq_div_iff hG).1 hb
    have haN : a * N = Y - b * S := by
      rw [hb]
      exact (eq_div_iff hN).1 ha
    have h0 : N * a + b * S = Y := by linear_combination haN
    have hbD : b * (N * V - S * T) = N * R - Y * T := by
      apply mul_right_cancel₀ hG
      calc
        b * (N * V - S * T) * (N * T - S ^ 2) =
            (b * (N * T - S ^ 2)) * (N * V - S * T) := by ring
        _ = (N * Z - Y * S) * (N * V - S * T) := by rw [hbG]
        _ = (N * R - Y * T) * (N * T - S ^ 2) := hH.symm
    refine ⟨h0, ?_, ?_⟩
    · apply mul_left_cancel₀ hN
      linear_combination S * h0 + hbG
    · apply mul_left_cancel₀ hN
      linear_combination T * h0 + hbD

variable {ι : Type*} [Fintype ι]

theorem residual_sum (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i)) =
      (Fintype.card ι : K) * a + b * (∑ i, u i) - ∑ i, y i := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem residual_first_moment (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i) * u i) =
      a * (∑ i, u i) + b * (∑ i, u i ^ 2) - ∑ i, y i * u i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem residual_second_moment (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i) * u i ^ 2) =
      a * (∑ i, u i ^ 2) + b * (∑ i, u i ^ 3) - ∑ i, y i * u i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem residual_moments_iff (u y : ι → K) (a b : K) :
    ((∑ i, (a + b * u i - y i)) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i ^ 2) = 0) ↔
    ((Fintype.card ι : K) * a + b * (∑ i, u i) = ∑ i, y i) ∧
      (a * (∑ i, u i) + b * (∑ i, u i ^ 2) = ∑ i, y i * u i) ∧
      (a * (∑ i, u i ^ 2) + b * (∑ i, u i ^ 3) = ∑ i, y i * u i ^ 2) := by
  rw [residual_sum, residual_first_moment, residual_second_moment]
  simp only [sub_eq_zero]

theorem residual_moments_iff_eliminated (u y : ι → K) (a b : K)
    (hN : (Fintype.card ι : K) ≠ 0)
    (hG : (Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2 ≠ 0) :
    ((∑ i, (a + b * u i - y i)) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i ^ 2) = 0) ↔
      a = ((∑ i, y i) -
        (((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) /
          ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2)) * (∑ i, u i)) /
          (Fintype.card ι : K) ∧
      b = ((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) /
        ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2) ∧
      ((Fintype.card ι : K) * (∑ i, y i * u i ^ 2) - (∑ i, y i) * (∑ i, u i ^ 2)) *
          ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2) =
        ((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) *
          ((Fintype.card ι : K) * (∑ i, u i ^ 3) - (∑ i, u i) * (∑ i, u i ^ 2)) := by
  rw [residual_moments_iff]
  exact three_moments_iff _ _ _ _ _ _ _ _ _ hN hG

end Field

end MobiusAlignment


/-! Component: coordinates/Coordinates.lean -/

namespace OMA.S_arxiv_2402_00648

noncomputable section CoordImplementation

open scoped BigOperators

def coordNormalized (m : Fin 4 → ℂ) : Prop :=
  ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

def coordDirectional {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  ∀ v : Fin 4 → ℂ,
    ∑ i, ((m 0 * (X i : ℂ) + m 1) / (m 2 * (X i : ℂ) + m 3) - y i) *
      (((v 0 * (X i : ℂ) + v 1) * (m 2 * (X i : ℂ) + m 3) -
        (m 0 * (X i : ℂ) + m 1) * (v 2 * (X i : ℂ) + v 3)) /
        (m 2 * (X i : ℂ) + m 3) ^ 2) = 0

def coordRegular {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  m 0 * m 3 ≠ m 1 * m 2 ∧ (∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0) ∧ coordDirectional X y m

theorem coord_critical_iff {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) :
    IsCritical X y m ↔ coordNormalized m ∧ coordRegular X y m := Iff.rfl

def coordScale (k : ℂ) (m : Fin 4 → ℂ) (i : Fin 4) := k * m i

theorem coord_direction_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (hmen : ∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0)
    (h : coordDirectional X y m) : coordDirectional X y (coordScale k m) := by
  intro v
  convert h (coordScale k⁻¹ v) using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coordScale
  have hden : k * m 2 * (X i : ℂ) + k * m 3 ≠ 0 := by
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hmen i)
  field_simp [hk, hden, hmen i]

theorem coord_regular_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (h : coordRegular X y m) : coordRegular X y (coordScale k m) := by
  obtain ⟨hd, hm, hv⟩ := h
  refine ⟨?_, ?_, coord_direction_scale hk hm hv⟩
  · unfold coordScale
    intro he
    apply hd
    apply mul_left_cancel₀ (mul_ne_zero hk hk)
    linear_combination he
  · intro i
    unfold coordScale
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hm i)

def coordNormalize (m : Fin 4 → ℂ) : Fin 4 → ℂ :=
  coordScale (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) m

theorem coord_normalize_factor_ne {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) ≠ 0 := by
  split <;> rename_i hz
  · apply inv_ne_zero
    intro hz'
    simp [hz, hz'] at h
  · exact inv_ne_zero hz

theorem coord_normalize_normalized {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    coordNormalized (coordNormalize m) := by
  by_cases h0 : m 0 = 0
  · have h1 : m 1 ≠ 0 := by intro he; simp [h0, he] at h
    refine ⟨1, by simp [coordNormalize, coordScale, h0, h1], ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    simp [hi0, coordNormalize, coordScale, h0]
  · exact ⟨0, by simp [coordNormalize, coordScale, h0], by intro i hi; omega⟩

theorem coord_normalize_critical {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ}
    (h : coordRegular X y m) : IsCritical X y (coordNormalize m) :=
  ⟨coord_normalize_normalized h.1, coord_regular_scale (coord_normalize_factor_ne h.1) h⟩

theorem coord_normalize_scale {m : Fin 4 → ℂ} {k : ℂ} (hk : k ≠ 0) :
    coordNormalize (coordScale k m) = coordNormalize m := by
  funext i
  by_cases h0 : m 0 = 0
  · simp only [coordNormalize, coordScale, h0, mul_zero, ite_true]
    by_cases h1 : m 1 = 0
    · simp [h1]
    · field_simp [hk, h1]
  · simp only [coordNormalize, coordScale, h0, mul_ne_zero hk h0, ite_false]
    field_simp [hk, h0]

theorem coord_normalize_fixed {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2)
    (hn : coordNormalized m) : coordNormalize m = m := by
  obtain ⟨j, hj, he⟩ := hn
  have hj' : j = 0 ∨ j = 1 := by
    by_contra! hp
    have z := he 0 (by omega)
    have o := he 1 (by omega)
    simp [z, o] at hd
  rcases hj' with rfl | rfl
  · funext i
    simp [coordNormalize, coordScale, hj]
  · have h0 := he 0 (by decide)
    funext i
    simp [coordNormalize, coordScale, h0, hj]

theorem coord_moments {n : ℕ} (r u w : Fin n → ℂ) :
    (∀ A B C : ℂ, ∑ i, r i * (A + B * u i + C * w i) = 0) ↔
      (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * w i = 0) := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 0, by simpa using h 0 1 0, by simpa using h 0 0 1⟩
  · rintro ⟨hr, hu, hw⟩ A B C
    calc
      _ = ∑ i, (A * r i + B * (r i * u i) + C * (r i * w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hu, hw]

def coordFiniteMatrix (t a b : ℂ) : Fin 4 → ℂ := ![a, b - a * t, 1, -t]
def coordAffineMatrix (a b : ℂ) : Fin 4 → ℂ := ![b, a, 0, 1]

def coordFiniteEquations {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) : Prop :=
  let u := fun i => ((X i : ℂ) - t)⁻¹
  let r := fun i => a + b * u i - (y i : ℂ)
  b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧
    (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * u i ^ 2 = 0)

def coordAffineEquations {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) : Prop :=
  let r := fun i => a + b * (X i : ℂ) - (y i : ℂ)
  b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧ (∑ i, r i * (X i : ℂ)^2 = 0)

private theorem coord_finite_value (x t a b : ℂ) (h : x ≠ t) :
    (a*x + (b-a*t)) / (x-t) = a+b*(x-t)⁻¹ := by
  field_simp [sub_ne_zero.mpr h]
  ring

private theorem coord_finite_variation (x t a b : ℂ) (v : Fin 4 → ℂ) (h : x ≠ t) :
    ((v 0*x+v 1)*(x-t)-(a*x+(b-a*t))*(v 2*x+v 3))/(x-t)^2 =
      (v 0-a*v 2) +
      (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*(x-t)⁻¹ +
      (-b*(v 2*t+v 3))*((x-t)⁻¹)^2 := by
  field_simp [sub_ne_zero.mpr h]
  ring

theorem coord_finite_regular_iff {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) :
    coordRegular X y (coordFiniteMatrix t a b) ↔ coordFiniteEquations X y t a b := by
  let u : Fin n → ℂ := fun i => ((X i : ℂ)-t)⁻¹
  let r : Fin n → ℂ := fun i => a+b*u i-(y i : ℂ)
  have hreg : coordRegular X y (coordFiniteMatrix t a b) ↔
      b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧ coordDirectional X y (coordFiniteMatrix t a b) := by
    unfold coordRegular
    simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
    have hdet : a * -t ≠ b - a * t ↔ b ≠ 0 := by
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    rw [hdet]
    simp only [← sub_eq_add_neg, sub_ne_zero]
  rw [hreg]
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ (∑ i, r i = 0) ∧ (∑ i, r i*u i = 0) ∧
    ∑ i, r i*(u i)^2 = 0
  rw [← coord_moments r u (fun i => (u i)^2)]
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro hp
  have equ (v : Fin 4 → ℂ) :
      (∑ i, ((a*(X i : ℂ)+(b-a*t))/((X i : ℂ)-t)-(y i : ℂ)) *
        (((v 0*(X i : ℂ)+v 1)*((X i : ℂ)-t) -
          (a*(X i : ℂ)+(b-a*t))*(v 2*(X i : ℂ)+v 3)) / ((X i : ℂ)-t)^2)) =
      ∑ i, r i * ((v 0-a*v 2) +
        (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*u i +
        (-b*(v 2*t+v 3))*(u i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_finite_value _ _ _ _ (hp i), coord_finite_variation _ _ _ _ v (hp i)]
  unfold coordDirectional
  simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, ← sub_eq_add_neg]
  constructor
  · intro h A B C
    specialize h ![A, B-A*t-a*C/b, 0, -C/b]
    rw [equ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    ring
  · intro h v
    rw [equ]
    apply h

private theorem coord_affine_variation (x a b : ℂ) (v : Fin 4 → ℂ) :
    v 0*x+v 1-(b*x+a)*(v 2*x+v 3) =
      (v 1-a*v 3)+(v 0-b*v 3-a*v 2)*x+(-b*v 2)*x^2 := by ring

theorem coord_affine_regular_iff {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) :
    coordRegular X y (coordAffineMatrix a b) ↔ coordAffineEquations X y a b := by
  let r : Fin n → ℂ := fun i => a+b*(X i : ℂ)-(y i : ℂ)
  change _ ↔ b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧
    ∑ i, r i * (X i : ℂ)^2 = 0
  rw [← coord_moments r (fun i => (X i : ℂ)) (fun i => (X i : ℂ)^2)]
  unfold coordRegular coordDirectional
  simp only [coordAffineMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, mul_zero, mul_one,
    one_pow, div_one]
  apply and_congr_right
  intro hb
  have he (v : Fin 4 → ℂ) :
      (∑ i, (b*(X i : ℂ)+a-y i) * (v 0*(X i : ℂ)+v 1 -
        (b*(X i : ℂ)+a)*(v 2*(X i : ℂ)+v 3))) =
      ∑ i, r i * ((v 1-a*v 3)+(v 0-b*v 3-a*v 2)*(X i : ℂ)+(-b*v 2)*(X i : ℂ)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_affine_variation, add_comm (b * _) a]
  constructor
  · rintro ⟨_,h⟩ A B C
    specialize h ![B-a*C/b,A,-C/b,0]
    rw [he] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    ring
  · intro h
    refine ⟨fun _ => one_ne_zero, ?_⟩
    intro v
    rw [he]
    apply h

abbrev CoordParam := (ℂ × ℂ × ℂ) ⊕ (ℂ × ℂ)

def coordEncode : CoordParam → (Fin 4 → ℂ)
  | .inl (t,a,b) => coordFiniteMatrix t a b
  | .inr (a,b) => coordAffineMatrix a b

noncomputable def coordDecode (m : Fin 4 → ℂ) : CoordParam :=
  if m 2 = 0 then .inr (m 1 / m 3, m 0 / m 3)
  else
    let t := -m 3 / m 2
    let a := m 0 / m 2
    .inl (t,a,m 1 / m 2 + a*t)

@[simp] theorem coord_decode_encode (p : CoordParam) :
    coordDecode (coordEncode p) = p := by
  rcases p with ⟨t,a,b⟩ | ⟨a,b⟩
  · simp [coordDecode, coordEncode, coordFiniteMatrix]
  · simp [coordDecode, coordEncode, coordAffineMatrix]

private theorem coord_div_scale (x y c : ℂ) (hc : c ≠ 0) :
    (c*x)/(c*y) = x/y := by
  rw [mul_div_mul_left _ _ hc]

theorem coord_decode_scale (m : Fin 4 → ℂ) {k : ℂ} (hk : k ≠ 0) :
    coordDecode (coordScale k m) = coordDecode m := by
  by_cases h2 : m 2 = 0 <;>
    simp [coordDecode, coordScale, h2, hk, ← mul_neg, coord_div_scale _ _ _ hk]

theorem coord_decode_normalize {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2) :
    coordDecode (coordNormalize m) = coordDecode m :=
  coord_decode_scale m (coord_normalize_factor_ne hd)

theorem coord_encode_decode {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2) :
    ∃ k : ℂ, k ≠ 0 ∧ coordEncode (coordDecode m) = coordScale k m := by
  by_cases h2 : m 2 = 0
  · have h3 : m 3 ≠ 0 := by
      intro he
      simp [h2,he] at hd
    refine ⟨(m 3)⁻¹, inv_ne_zero h3, ?_⟩
    funext i
    fin_cases i <;> simp [coordEncode, coordDecode, coordScale, coordAffineMatrix,
      h2, h3, div_eq_inv_mul]
  · refine ⟨(m 2)⁻¹, inv_ne_zero h2, ?_⟩
    funext i
    fin_cases i <;> simp [coordEncode, coordDecode, coordScale, coordFiniteMatrix,
      h2, div_eq_inv_mul]

abbrev CoordSolutions {n : ℕ} (X y : Fin n → ℝ) :=
  {p : ℂ × ℂ × ℂ // coordFiniteEquations X y p.1 p.2.1 p.2.2} ⊕
  {p : ℂ × ℂ // coordAffineEquations X y p.1 p.2}

def coordForget {n : ℕ} {X y : Fin n → ℝ} : CoordSolutions X y → CoordParam
  | .inl p => .inl p.val
  | .inr p => .inr p.val

theorem coord_forget_injective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Injective (coordForget (X := X) (y := y)) := by
  intro p q h
  cases p <;> cases q <;> simp_all [coordForget, Subtype.ext_iff]

theorem coord_encode_regular {n : ℕ} {X y : Fin n → ℝ} (p : CoordSolutions X y) :
    coordRegular X y (coordEncode (coordForget p)) := by
  rcases p with ⟨⟨t,a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩
  · exact (coord_finite_regular_iff X y t a b).2 h
  · exact (coord_affine_regular_iff X y a b).2 h

noncomputable def coordToCritical {n : ℕ} {X y : Fin n → ℝ} (p : CoordSolutions X y) :
    {m : Fin 4 → ℂ // IsCritical X y m} :=
  ⟨coordNormalize (coordEncode (coordForget p)), coord_normalize_critical (coord_encode_regular p)⟩

theorem coord_toCritical_injective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Injective (coordToCritical (X := X) (y := y)) := by
  intro p q h
  have hev := congrArg (fun v : {m : Fin 4 → ℂ // IsCritical X y m} => coordDecode v.val) h
  change coordDecode (coordNormalize (coordEncode (coordForget p))) =
    coordDecode (coordNormalize (coordEncode (coordForget q))) at hev
  rw [coord_decode_normalize (coord_encode_regular p).1,
    coord_decode_normalize (coord_encode_regular q).1, coord_decode_encode,
    coord_decode_encode] at hev
  exact coord_forget_injective hev

theorem coord_toCritical_surjective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Surjective (coordToCritical (X := X) (y := y)) := by
  rintro ⟨m,hm⟩
  obtain ⟨hn,hr⟩ := (coord_critical_iff X y m).1 hm
  obtain ⟨k,hk,he⟩ := coord_encode_decode hr.1
  have hp : coordRegular X y (coordEncode (coordDecode m)) := by
    rw [he]
    exact coord_regular_scale hk hr
  have hm' : coordNormalize (coordEncode (coordDecode m)) = m := by
    rw [he, coord_normalize_scale hk, coord_normalize_fixed hr.1 hn]
  cases h : coordDecode m with
  | inl p =>
    rcases p with ⟨t,a,b⟩
    rw [h] at hp hm'
    have heq := (coord_finite_regular_iff X y t a b).1 hp
    exact ⟨.inl ⟨(t,a,b),heq⟩, Subtype.ext hm'⟩
  | inr p =>
    rcases p with ⟨a,b⟩
    rw [h] at hp hm'
    have heq := (coord_affine_regular_iff X y a b).1 hp
    exact ⟨.inr ⟨(a,b),heq⟩, Subtype.ext hm'⟩

noncomputable def coordCriticalEquiv {n : ℕ} (X y : Fin n → ℝ) :
    {m : Fin 4 → ℂ // IsCritical X y m} ≃ CoordSolutions X y :=
  (Equiv.ofBijective coordToCritical ⟨coord_toCritical_injective, coord_toCritical_surjective⟩).symm

end CoordImplementation

end OMA.S_arxiv_2402_00648


/-! Component: coordinates/AffineFactor.lean -/

namespace MobiusAlignment

noncomputable section

open scoped BigOperators

def affineObstruction {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R :=
  ((n : R) * (∑ i, y i * x i) - (∑ i, y i) * (∑ i, x i)) *
    ((n : R) * (∑ i, x i ^ 3) - (∑ i, x i) * (∑ i, x i ^ 2)) -
  ((n : R) * (∑ i, y i * x i ^ 2) - (∑ i, y i) * (∑ i, x i ^ 2)) *
    ((n : R) * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2)

theorem map_affineObstruction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (x y : Fin n → R) :
    f (affineObstruction x y) =
      affineObstruction (fun i => f (x i)) (fun i => f (y i)) := by
  simp [affineObstruction, map_sum]

def affineFactor (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  affineObstruction (fun i : Fin n => MvPolynomial.X (Sum.inl i))
    (fun i : Fin n => MvPolynomial.X (Sum.inr i))

@[simp] theorem eval_affineFactor {n : ℕ} (x y : Fin n → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (affineFactor n) = affineObstruction x y := by
  simp [affineFactor, map_affineObstruction]

theorem affineFactor_ne_zero {n : ℕ} (hn : 4 ≤ n) : affineFactor n ≠ 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have h : n = k + 4 := by omega
  clear hk
  subst n
  let x : Fin (k+4) → ℝ := Fin.cons 1 (Fin.cons (-1) (fun _ => 0))
  let y : Fin (k+4) → ℝ := Fin.cons 1 (Fin.cons 1 (fun _ => 0))
  intro hz
  have he := eval_affineFactor x y
  rw [hz, map_zero] at he
  simp [affineObstruction, x, y, Fin.sum_univ_succ] at he
  rcases he with he | he <;> linarith [Nat.cast_nonneg (α := ℝ) k]

end
end MobiusAlignment


/-! Component: coordinates/AffineExclusion.lean -/

namespace MobiusAlignment

open scoped BigOperators

theorem affineObstruction_eq_zero_of_moments {K : Type*} [Field K] {n : ℕ}
    (x y : Fin n → K) (a b : K)
    (h : ((∑ i, (a+b*x i-y i)) = 0 ∧ (∑ i, (a+b*x i-y i)*x i) = 0 ∧
      (∑ i, (a+b*x i-y i)*x i^2) = 0)) : affineObstruction x y = 0 := by
  obtain ⟨h0,h1,h2⟩ := (residual_moments_iff x y a b).1 h
  simp only [Fintype.card_fin] at h0
  have hfirst : (n : K) * (∑ i, y i * x i) - (∑ i, y i) * (∑ i, x i) =
      b * ((n : K) * (∑ i, x i^2) - (∑ i, x i)^2) := by
    linear_combination (∑ i, x i) * h0 - (n : K) * h1
  have hsecond : (n : K) * (∑ i, y i * x i^2) - (∑ i, y i) * (∑ i, x i^2) =
      b * ((n : K) * (∑ i, x i^3) - (∑ i, x i) * (∑ i, x i^2)) := by
    linear_combination (∑ i, x i^2) * h0 - (n : K) * h2
  unfold affineObstruction
  rw [hfirst,hsecond]
  ring

theorem noAffine_of_affineFactor_eval_ne_zero {n : ℕ} {x y : Fin n → ℝ}
    (hF : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) (a b : ℂ) :
    ¬ OMA.S_arxiv_2402_00648.coordAffineEquations x y a b := by
  rintro ⟨_, h0, h1, h2⟩
  have he := affineObstruction_eq_zero_of_moments
    (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) a b ⟨h0,h1,h2⟩
  have hmap := map_affineObstruction Complex.ofRealHom x y
  simp only [Complex.ofRealHom_eq_coe] at hmap
  rw [← hmap] at he
  apply hF
  rw [eval_affineFactor]
  exact Complex.ofReal_eq_zero.mp he

end MobiusAlignment


/-! Component: coordinates/FinitePoleEvaluation.lean -/

namespace MobiusAlignment

open Polynomial Finset
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

def poleU (x : Fin n → K) (t : K) (i : Fin n) : K := (x i-t)⁻¹

def poleA (u y : Fin n → K) : K :=
  (n : K)*(∑ i, y i*u i) - (∑ i, y i)*(∑ i, u i)

def poleC (u : Fin n → K) : K :=
  (n : K)*(∑ i, u i^2) - (∑ i, u i)^2

def poleE (u y : Fin n → K) : K :=
  (n : K)*(∑ i, y i*u i^2) - (∑ i, y i)*(∑ i, u i^2)

def poleD (u : Fin n → K) : K :=
  (n : K)*(∑ i, u i^3) - (∑ i, u i)*(∑ i, u i^2)

theorem nodePoly_eval_ne_zero_of_ne (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (nodePoly x).eval t ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun i _ => (ht i).symm

theorem eval_omitPoly_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) (i : Fin n) :
    (omitPoly x i).eval t = -(nodePoly x).eval t * poleU x t i := by
  have h := congrArg (Polynomial.eval t) (nodePoly_factor x i)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  unfold poleU
  field_simp [sub_ne_zero.mpr (ht i)]
  linear_combination h

theorem eval_nodePoly_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (nodePoly x).derivative.eval t = -(nodePoly x).eval t * ∑ i, poleU x t i := by
  simp only [nodePoly_derivative, eval_finsetSum, eval_omitPoly_at_pole x t ht, mul_sum]

theorem eval_omitPoly_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t)
    (i : Fin n) :
    (omitPoly x i).derivative.eval t =
      (nodePoly x).eval t * poleU x t i * ((∑ j, poleU x t j) - poleU x t i) := by
  have he := congrArg (Polynomial.eval t) (node_mul_omit_derivative x i)
  simp only [eval_mul, eval_sub, eval_pow, eval_nodePoly_derivative_at_pole x t ht,
    eval_omitPoly_at_pole x t ht] at he
  apply mul_left_cancel₀ (nodePoly_eval_ne_zero_of_ne x t ht)
  rw [he]
  ring

private theorem pole_sum_difference (f g v : Fin n → K) (a b : K)
    (h : ∀ i, v i = a * f i - b * g i) :
    ∑ i, v i = a * (∑ i, f i) - b * (∑ i, g i) := by
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => h i)

private theorem pole_sum_scale (f v : Fin n → K) (a : K) (h : ∀ i, v i = a * f i) :
    ∑ i, v i = a * ∑ i, f i := by
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => h i)

private theorem pole_centered_moment (v y : Fin n → K) :
    (∑ i, ((n : K)*y i-∑ j, y j)*v i) =
     (n : K)*(∑ i, y i*v i)-(∑ i, y i)*(∑ i, v i) :=
  pole_sum_difference _ _ _ _ _ (fun _ => by ring)

theorem eval_centeredNumer_at_pole (x y : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (centeredNumer x y).eval t = -(nodePoly x).eval t * poleA (poleU x t) y := by
  simp only [centeredNumer, eval_finsetSum, eval_mul, eval_C, eval_omitPoly_at_pole x t ht]
  rw [poleA, ← pole_centered_moment]
  apply pole_sum_scale
  intro _
  ring

theorem eval_gram_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (gram x).eval t = ((nodePoly x).eval t)^2 * poleC (poleU x t) := by
  let p := (nodePoly x).eval t
  let u := poleU x t
  have he : ∑ i, (-p*u i)^2 = p^2 * ∑ i, u i^2 :=
    pole_sum_scale _ _ _ (fun _ => by ring)
  simp only [gram, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_omitPoly_at_pole x t ht]
  change (n : K) * (∑ i, (-p*u i)^2) - (∑ i, -p*u i)^2 = p^2*poleC u
  rw [he, ← mul_sum]
  unfold poleC
  ring

theorem eval_centeredNumer_derivative_at_pole (x y : Fin n → K) (t : K)
    (ht : ∀ i, x i ≠ t) :
    (centeredNumer x y).derivative.eval t = (nodePoly x).eval t *
      ((∑ i, poleU x t i)*poleA (poleU x t) y - poleE (poleU x t) y) := by
  let u := poleU x t
  let p := (nodePoly x).eval t
  let s := ∑ i, u i
  let w := fun i => (n : K)*y i-∑ j, y j
  simp only [centeredNumer, map_sum, derivative_C_mul, eval_finsetSum, eval_mul,
    eval_C, eval_omitPoly_derivative_at_pole x t ht]
  change ∑ i, w i * (p * u i * (s-u i)) = p*(s*poleA u y-poleE u y)
  have h1 : (∑ i, w i*u i) = poleA u y := pole_centered_moment u y
  have h2 : (∑ i, w i*u i^2) = poleE u y := pole_centered_moment (fun i => u i^2) y
  calc
    _ = (p*s)*(∑ i, w i*u i) - p*(∑ i, w i*u i^2) :=
      pole_sum_difference _ _ _ _ _ (fun _ => by ring)
    _ = _ := by rw [h1,h2]; ring

theorem eval_gram_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (gram x).derivative.eval t = 2 * ((nodePoly x).eval t)^2 *
      (poleD (poleU x t) - (∑ i, poleU x t i)*poleC (poleU x t)) := by
  let u := poleU x t
  let p := (nodePoly x).eval t
  let s := ∑ i, u i
  let sq := ∑ i, u i^2
  let cu := ∑ i, u i^3
  have hs : ∑ i, p*u i*(s-u i) = (p*s)*s-p*sq :=
    pole_sum_difference (fun i => u i) (fun i => u i^2) _ _ _ (fun _ => by ring)
  have hp : ∑ i, 2*(-p*u i)*(p*u i*(s-u i)) = (2*p^2)*cu-(2*p^2*s)*sq :=
    pole_sum_difference (fun i => u i^3) (fun i => u i^2) _ _ _ (fun _ => by ring)
  have hsum : ∑ i, -p*u i = -p*s := by rw [←mul_sum]
  simp only [gram, map_sub, derivative_C_mul, map_sum, derivative_sq,
    eval_sub, eval_mul, eval_finsetSum, eval_C, eval_omitPoly_at_pole x t ht,
    eval_omitPoly_derivative_at_pole x t ht]
  change (n : K) * (∑ i, 2*(-p*u i)*(p*u i*(s-u i))) -
    (2*(∑ i, -p*u i))*(∑ i, p*u i*(s-u i)) = 2*p^2*(poleD u - s*poleC u)
  rw [hs,hp,hsum]
  change _ = 2*p^2*((n*cu-s*sq)-s*(n*sq-s^2))
  ring

theorem eval_criticalPoly_at_pole (x y : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (criticalPoly x y).eval t = 2 * ((nodePoly x).eval t)^3 *
      (poleA (poleU x t) y * poleD (poleU x t) - poleE (poleU x t) y * poleC (poleU x t)) := by
  simp only [criticalPoly, eval_sub, eval_mul, eval_C, eval_centeredNumer_at_pole x y t ht,
    eval_gram_at_pole x t ht, eval_centeredNumer_derivative_at_pole x y t ht,
    eval_gram_derivative_at_pole x t ht]
  ring

end
end MobiusAlignment


/-! Component: assembly/FiniteEquivalence.lean -/

namespace MobiusAlignment

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2402_00648

noncomputable section

variable {n : ℕ}

def poleAmplitude (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  poleA (poleU x t) y / poleC (poleU x t)

def poleIntercept (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  ((∑ i, y i) - poleAmplitude x y t * (∑ i, poleU x t i)) / (n : ℂ)

theorem regular_root_avoids {x y : Fin n → ℂ} (hr : RegularCriticalData x y)
    {t : ℂ} (ht : (criticalPoly x y).eval t = 0) :
    (nodePoly x).eval t ≠ 0 ∧ (centeredNumer x y).eval t ≠ 0 ∧ (gram x).eval t ≠ 0 := by
  have hf : (forbiddenPoly x y).eval t ≠ 0 := by
    intro hf
    obtain ⟨a, b, hab⟩ := hr.1.2.2
    have he := congrArg (fun p : ℂ[X] => p.eval t) hab
    simp only [eval_add, eval_mul, ht, hf, mul_zero, add_zero, eval_one] at he
    exact zero_ne_one he
  simpa only [forbiddenPoly, eval_mul, mul_ne_zero_iff, and_assoc] using hf

theorem node_ne_implies_input_ne {x : Fin n → ℂ} {t : ℂ}
    (hp : (nodePoly x).eval t ≠ 0) : ∀ i, x i ≠ t := by
  intro i hi
  apply hp
  rw [nodePoly_factor x i]
  simp [hi]

theorem finite_critical_is_root (X Y : Fin n → ℝ) (t a b : ℂ)
    (h : coordFiniteEquations X Y t a b) :
    (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0 := by
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have he := affineObstruction_eq_zero_of_moments
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b ⟨h0, h1, h2⟩
  rw [eval_criticalPoly_at_pole _ _ _ ht]
  have he' : poleA (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleD (poleU (fun i => (X i : ℂ)) t) -
      poleE (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleC (poleU (fun i => (X i : ℂ)) t) = 0 := by
    exact he
  rw [he', mul_zero]

theorem finite_parameters_unique (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t a b : ℂ) (h : coordFiniteEquations X Y t a b) :
    a = poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t ∧
      b = poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t := by
  have hroot := finite_critical_is_root X Y t a b h
  have hav := regular_root_avoids hr hroot
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : poleC (poleU (fun i => (X i : ℂ)) t) ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht, hC, mul_zero]
  have he := (residual_moments_iff_eliminated
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b
      (by simpa using hnC) (by simpa only [Fintype.card_fin, poleC] using hC)).mp ⟨h0, h1, h2⟩
  simpa only [poleIntercept, poleAmplitude, poleA, poleC, Fintype.card_fin] using
    And.intro he.1 he.2.1

theorem finite_of_root (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t : ℂ) (hroot : (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0) :
    coordFiniteEquations X Y t
      (poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t)
      (poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t) := by
  let x : Fin n → ℂ := fun i => X i
  let y : Fin n → ℂ := fun i => Y i
  let u := poleU x t
  have hav := regular_root_avoids hr hroot
  have ht : ∀ i, x i ≠ t := node_ne_implies_input_ne hav.1
  have hC : poleC u ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht]
    change (nodePoly x).eval t ^ 2 * poleC u = 0
    rw [hC, mul_zero]
  have hA : poleA u y ≠ 0 := by
    intro hA
    apply hav.2.1
    rw [eval_centeredNumer_at_pole _ _ _ ht]
    change -(nodePoly x).eval t * poleA u y = 0
    rw [hA, mul_zero]
  have hscalar : poleA u y * poleD u - poleE u y * poleC u = 0 := by
    have hh := hroot
    rw [eval_criticalPoly_at_pole _ _ _ ht] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hav.1)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨div_ne_zero hA hC, ht, ?_⟩
  apply (residual_moments_iff_eliminated u y _ _ (by simpa using hnC)
    (by simpa only [Fintype.card_fin, poleC] using hC)).mpr
  simp only [Fintype.card_fin]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [poleA, poleC, poleD, poleE, Fintype.card_fin] using
    (sub_eq_zero.mp hscalar).symm

noncomputable def finiteCriticalEquivRoots (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))) :
    {p : ℂ × ℂ × ℂ // coordFiniteEquations X Y p.1 p.2.1 p.2.2} ≃
      {t : ℂ // (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0} where
  toFun p := ⟨p.1.1, finite_critical_is_root X Y p.1.1 p.1.2.1 p.1.2.2 p.2⟩
  invFun t := ⟨(t.1,
    poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1,
    poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1),
      finite_of_root hn X Y hr t.1 t.2⟩
  left_inv := by
    rintro ⟨⟨t, a, b⟩, h⟩
    apply Subtype.ext
    obtain ⟨ha, hb⟩ := finite_parameters_unique hn X Y hr t a b h
    change (t, poleIntercept _ _ t, poleAmplitude _ _ t) = (t, a, b)
    rw [← ha, ← hb]
  right_inv := by intro t; exact Subtype.ext rfl

end

end MobiusAlignment


/-! Component: assembly/Main.lean -/

namespace MobiusAlignment

open OMA.S_arxiv_2402_00648

noncomputable def discardEmptyRight (α β : Type*) [IsEmpty β] : (α ⊕ β) ≃ α where
  toFun := Sum.elim id isEmptyElim
  invFun := Sum.inl
  left_inv := by intro z; cases z with | inl a => rfl | inr b => exact isEmptyElim b
  right_inv := by intro a; rfl

noncomputable def criticalEquivFin {n : ℕ} (hn : 4 ≤ n) (x y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (x i : ℂ)) (fun i => (y i : ℂ)))
    (ha : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) :
    {m : Fin 4 → ℂ // IsCritical x y m} ≃ Fin (3 * n - 8) := by
  letI : IsEmpty {p : ℂ × ℂ // coordAffineEquations x y p.1 p.2} :=
    ⟨fun p => noAffine_of_affineFactor_eval_ne_zero ha p.1.1 p.1.2 p.2⟩
  exact (coordCriticalEquiv x y).trans <|
    (discardEmptyRight _ _).trans <|
      (finiteCriticalEquivRoots hn x y hr).trans <|
        (evalZeroEquivFin _ hr.1.2.1).trans (finCongr hr.1.1)

end MobiusAlignment

open MobiusAlignment

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨p, hp, hgood⟩ := exists_real_certificate_of_witness hn
    (exists_regularCriticalData n hn)
  refine ⟨p * affineFactor n, mul_ne_zero hp (affineFactor_ne_zero hn), ?_⟩
  intro x y hxy _hx
  have hprod : MvPolynomial.eval (Sum.elim x y) p ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hxy
  exact ⟨criticalEquivFin hn x y (hgood x y hprod.1) hprod.2⟩
