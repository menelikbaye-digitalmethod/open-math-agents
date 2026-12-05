import OMAStatements.S_mo_198304
/-!
Lampert's two comments (2015-02-26) suggest other candidates. The polynomial
and argument here use different coefficients.
-/
open MvPolynomial Set
open OMA.S_mo_198304

namespace AvoidIdeals

abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def subAt {n : ℕ} (a : Fin n → ℂ) (r : ℕ) : R n →ₐ[ℂ] R n :=
  aeval (fun i => if i.val < r then C (a i) else X i)

theorem sub_comp {n : ℕ} (a : Fin n → ℂ) {r s : ℕ} (h : r ≤ s) :
    (subAt a s).comp (subAt a r) = subAt a s := by
  apply algHom_ext
  intro i
  by_cases hi : i.val < r
  · simp [subAt,hi,hi.trans_le h]
  · simp [subAt,hi]

theorem evalHeight {n : ℕ} (a : Fin n → ℂ) (p : Ideal (R n)) [p.IsPrime]
    (ha : ∀ i, Ideal.Quotient.mk p (X i) = algebraMap ℂ (R n ⧸ p) (a i)) :
    (n : ℕ∞) ≤ p.height := by
  let J (r : ℕ) := RingHom.ker (subAt a r).toRingHom
  have pp (r : ℕ) : (J r).IsPrime := RingHom.ker_isPrime _
  have hle (r : ℕ) : J r ≤ J (r+1) := by
    intro f hf
    change subAt a (r+1) f = 0
    rw [← sub_comp a (Nat.le_succ r)]
    change subAt a (r+1) (subAt a r f) = 0
    rw [show subAt a r f = 0 from hf,map_zero]
  have hlt (r : ℕ) (hr : r < n) : J r < J (r+1) := by
    let i : Fin n := ⟨r,hr⟩
    apply lt_of_le_of_ne (hle r)
    intro eq
    have mem : X i - C (a i) ∈ J (r+1) := by
      change subAt a (r+1) _ = 0
      simp [subAt,i]
    rw [← eq] at mem
    change subAt a r (X i - C (a i)) = 0 at mem
    simp [subAt,i] at mem
    have := congrArg totalDegree (sub_eq_zero.mp mem)
    simp at this
  have heights (r : ℕ) (hr : r ≤ n) : (r : ℕ∞) ≤ (J r).height := by
    induction r with
    | zero => simp
    | succ r ih =>
      have := pp r
      have := pp (r+1)
      exact (add_le_add_left (ih (Nat.le_of_succ_le hr)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (hlt r hr))
  have e : (Ideal.Quotient.mkₐ ℂ p).comp (subAt a n) = Ideal.Quotient.mkₐ ℂ p := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,subAt,aeval_X,if_pos i.isLt]
    exact (ha i).symm
  apply (heights n le_rfl).trans (Ideal.height_mono ?_)
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ p f = 0
  rw [← e]
  change Ideal.Quotient.mkₐ ℂ p (subAt a n f) = 0
  rw [show subAt a n f = 0 from hf,map_zero]

theorem rankBound {n m : ℕ} (f : Fin m → R n) (I : Ideal (R n))
    (hI : I = Ideal.span (range f)) (proper : I ≠ ⊤) (p : Ideal (R n)) (hp : p ∈ I.minimalPrimes) :
    p.height ≤ (∑ i, (f i).totalDegree : ℕ) := by
  classical
  let s := Finset.univ.filter (fun i => f i ≠ 0)
  have gen : I = Ideal.span (s.image f : Finset _) := by
    rw [hI]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : f i = 0
      · simp [h]
      · apply Ideal.subset_span
        exact Finset.mem_image.mpr ⟨i,by simpa [s] using h,rfl⟩
    · apply Ideal.span_mono
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact mem_range_self i
  have use (i : Fin m) (hi : i ∈ s) : 1 ≤ (f i).totalDegree := by
    by_contra! h
    have he := (totalDegree_eq_zero_iff_eq_C (p := f i)).mp (by omega)
    have hne : f i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hn : (f i).coeff 0 ≠ 0 := fun hh => hne (by simpa [hh] using he)
    apply proper
    have hu : IsUnit (f i) := he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C
    exact Ideal.eq_top_of_isUnit_mem I (by rw [hI]; exact Ideal.subset_span (mem_range_self i)) hu
  obtain h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (gen ▸ hp)
  apply h.trans
  exact_mod_cast calc
    (s.image f).card ≤ s.card := Finset.card_image_le
    _ = ∑ _i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, (f i).totalDegree := Finset.sum_le_sum use
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem exists_coordinate {n m : ℕ} (hn : 0 < n) (f : Fin m → R n)
    (hd : ∑ i, (f i).totalDegree = n-1) (I : Ideal (R n)) (hI : I = Ideal.span (range f))
    (proper : I ≠ ⊤) :
    ∃ j : Fin n, Transcendental ℂ (Ideal.Quotient.mk I (X j)) := by
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes proper
  have : p.IsPrime := hp.isPrime
  have ht := rankBound f I hI proper p hp
  rw [hd] at ht
  by_contra! h
  have lift (j : Fin n) : IsAlgebraic ℂ (Ideal.Quotient.mk p (X j)) := by
    have hj : IsAlgebraic ℂ (Ideal.Quotient.mk I (X j)) := not_not.mp (h j)
    exact hj.algHom (Ideal.Quotient.factorₐ ℂ hp.le)
  let F := FractionRing (R n ⧸ p)
  let inc : (R n ⧸ p) →ₐ[ℂ] F := IsScalarTower.toAlgHom ℂ _ _
  have br (j : Fin n) : ∃ c : ℂ, algebraMap ℂ (R n ⧸ p) c = Ideal.Quotient.mk p (X j) := by
    obtain ⟨c,hc⟩ := ((lift j).algHom inc).isIntegral.mem_range_algebraMap_of_minpoly_splits (K := ℂ)
      (IsAlgClosed.splits _)
    refine ⟨c, (IsFractionRing.injective (R n ⧸ p) F) ?_⟩
    exact (inc.commutes c).trans hc
  choose a ha using br
  have H := (evalHeight a p (fun i => (ha i).symm)).trans ht
  exact (show ¬ n ≤ n-1 by omega) (by exact_mod_cast H)
noncomputable def coefMap {n : ℕ} (l : ℂ →+ ℂ) : R n →+ R n where
  toFun := AddMonoidAlgebra.map l
  map_zero' := AddMonoidAlgebra.map_zero l
  map_add' := AddMonoidAlgebra.map_add l

theorem coefMap_coeff {n : ℕ} (l : ℂ →+ ℂ) (f : R n) (d : Fin n →₀ ℕ) :
    coeff d (coefMap l f) = l (coeff d f) := rfl

theorem coefMap_term {n : ℕ} (l : ℂ →+ ℂ) (c : ℂ) (j : Fin n) (k : ℕ) :
    coefMap l (C c * X j ^ k) = C (l c) * X j ^ k := by
  rw [C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
  exact AddMonoidAlgebra.map_single _ _ _

theorem coefMap_in_span {n m : ℕ} (f : Fin m → R n) (L : IntermediateField ℚ ℂ)
    (hL : ∀ i d, coeff d (f i) ∈ L) (l : ℂ →ₗ[L] ℂ) {v : R n}
    (h : v ∈ Ideal.span (range f)) : coefMap l.toAddMonoidHom v ∈ Ideal.span (range f) := by
  classical
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨fun i => coefMap l.toAddMonoidHom (g i),?_⟩
  rw [← hg,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change coefMap _ (g i) * f i = coefMap _ (g i * f i)
  ext d
  rw [coefMap_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [coefMap_coeff]
  let c : L := ⟨coeff ij.2 (f i),hL i _⟩
  simpa [c,Algebra.smul_def,mul_comm] using (l.map_smul c (coeff ij.1 (g i))).symm

theorem descend {n m D : ℕ} (a : Fin n → Fin D → ℂ) (f : Fin m → R n)
    (L : IntermediateField ℚ ℂ) (hL : ∀ i d, coeff d (f i) ∈ L)
    (j : Fin n) (hj : Transcendental ℂ (Ideal.Quotient.mk (Ideal.span (range f)) (X j)))
    (hrest : ∀ i, i ≠ j → ∀ k, a i k ∈ L)
    (h : (∑ i, ∑ k : Fin D, C (a i k) * X i ^ (k.val+1)) ∈ Ideal.span (range f)) :
    ∀ i k, a i k ∈ L := by
  classical
  let inc : L →ₗ[L] ℂ := Algebra.linearMap L ℂ
  obtain ⟨r,hr⟩ := inc.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  let l : ℂ →ₗ[L] ℂ := LinearMap.id - inc.comp r
  have lz (x : ℂ) : l x = 0 ↔ x ∈ L := by
    change x - ↑(r x) = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h; exact h ▸ (r x).property
    · intro hx
      have e : r x = (⟨x,hx⟩ : L) := DFunLike.congr_fun hr (⟨x,hx⟩ : L)
      rw [e]
  have hm := coefMap_in_span f L hL l h
  simp only [map_sum,coefMap_term,LinearMap.toAddMonoidHom_coe] at hm
  rw [Finset.sum_eq_single j] at hm
  · let I := Ideal.span (range f)
    let q : Polynomial ℂ := ∑ k : Fin D, Polynomial.C (l (a j k)) * Polynomial.X ^ (k.val+1)
    have hq : q = 0 := (transcendental_iff.mp hj) q (by
      have hv := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      simp only [q,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
      simpa only [map_sum,map_mul,map_pow] using! hv)
    intro i k
    by_cases hij : i = j
    · subst i
      apply (lz _).mp
      have e := congrArg (fun p : Polynomial ℂ => p.coeff (k.val+1)) hq
      simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using e
    · exact hrest i hij k
  · intro i _ hne
    apply Finset.sum_eq_zero
    intro k _
    simp [(lz _).mpr (hrest i hne k)]
  · simp

open scoped IntermediateField.algebraAdjoinAdjoin

theorem generator_count {ι : Type} [Fintype ι] (x : ι → ℂ) (ind : AlgebraicIndependent ℚ x)
    (S : Finset ℂ) (hx : ∀ i, x i ∈ IntermediateField.adjoin ℚ (S : Set ℂ)) :
    Fintype.card ι ≤ S.card := by
  classical
  let M := AlgebraicIndependent.matroid ℚ ℂ
  have hi : M.Indep (range x) := AlgebraicIndependent.matroid_indep_iff.mpr ind.to_subtype_range
  have contain : range x ⊆ M.closure S := by
    rintro _ ⟨i,rfl⟩
    rw [show M.closure S = _ from AlgebraicIndependent.matroid_closure_eq (R := ℚ)]
    change IsAlgebraic (Algebra.adjoin ℚ (S : Set ℂ)) (x i)
    let y : IntermediateField.adjoin ℚ (S : Set ℂ) := ⟨x i,hx i⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ℚ (S : Set ℂ)) y).algHom
      (IsScalarTower.toAlgHom (Algebra.adjoin ℚ (S : Set ℂ)) _ ℂ)
  have h := hi.encard_le_eRk_of_subset contain
  rw [M.eRk_closure_eq] at h
  have bnd := h.trans (M.eRk_le_encard _)
  simpa using ind.injective.encard_range.trans bnd
theorem avoid {n D m : ℕ} (hn : 0 < n) (hD : n*(n+1)^n < D)
    (a : Fin n → Fin D → ℂ) (ind : AlgebraicIndependent ℚ (fun q : Fin n × Fin D => a q.1 q.2))
    (f : Fin m → R n) (hd : ∑ i, (f i).totalDegree = n-1) (proper : Ideal.span (range f) ≠ ⊤) :
    (∑ j, ∑ k : Fin D, C (a j k)*X j^(k.val+1)) ∉ Ideal.span (range f) := by
  classical
  intro h
  obtain ⟨j,hj⟩ := exists_coordinate hn f hd _ rfl proper
  let s := Finset.univ.filter (fun i => 0 < (f i).totalDegree)
  have cs : s.card ≤ n := by
    calc
      _ = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, (f i).totalDegree := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, (f i).totalDegree := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ n := hd ▸ Nat.sub_le _ _
  let enc (d : Fin n → Fin (n+1)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => (d x).val)
  let P := (s ×ˢ (Finset.univ : Finset (Fin n → Fin (n+1)))).image
    (fun p => coeff (enc p.2) (f p.1))
  let Q := ((Finset.univ.erase j) ×ˢ (Finset.univ : Finset (Fin D))).image (fun p => a p.1 p.2)
  let S := P ∪ Q
  let L := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hL (i : Fin m) (d : Fin n →₀ ℕ) : coeff d (f i) ∈ L := by
    by_cases hz : coeff d (f i) = 0
    · simp [hz]
    have hd0 : 0 < (f i).totalDegree := by
      by_contra! hh
      have e := (totalDegree_eq_zero_iff_eq_C (p := f i)).mp (by omega)
      have hnz : (f i).coeff 0 ≠ 0 := by
        intro hh
        have e0 : f i = 0 := by simpa [hh] using e
        exact hz (by simp [e0])
      have hu : IsUnit (f i) := e.symm ▸ (isUnit_iff_ne_zero.mpr hnz).map C
      exact proper (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (mem_range_self i)) hu)
    have bd (k : Fin n) : d k ≤ n := calc
      _ ≤ (f i).degreeOf k := monomial_le_degreeOf k ((mem_support_iff).mpr hz)
      _ ≤ _ := degreeOf_le_totalDegree _ _
      _ ≤ ∑ i, (f i).totalDegree := Finset.single_le_sum (f := fun j => (f j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ n := hd ▸ Nat.sub_le _ _
    apply IntermediateField.subset_adjoin
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨(i,fun k => ⟨d k,Nat.lt_succ_of_le (bd k)⟩), by simp [s,hd0],?_⟩
    apply congrArg (fun d => coeff d (f i))
    ext k
    simp [enc]
  have rest (i : Fin n) (hi : i ≠ j) (k : Fin D) : a i k ∈ L := by
    apply IntermediateField.subset_adjoin
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i,k),by simp [hi],rfl⟩
  have allin := descend a f L hL j hj rest h
  have bnd := generator_count _ ind S (fun q => allin q.1 q.2)
  simp only [Fintype.card_prod,Fintype.card_fin] at bnd
  have u : S.card ≤ n*(n+1)^n + (n-1)*D := by
    apply (Finset.card_union_le _ _).trans
    apply add_le_add
    · apply Finset.card_image_le.trans
      simp only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ cs
    · apply Finset.card_image_le.trans
      simp
  obtain ⟨n',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one,Nat.succ_mul] at u bnd hD
  omega

end AvoidIdeals
open Filter Set MvPolynomial
open scoped Topology
namespace AvoidBeta
open OMA.S_mo_198304

def expo (k i : ℕ) := radix k ^ (i+1)

theorem rad_two (k : ℕ) : 2 ≤ radix k := by
  unfold radix
  exact Nat.le_pow (Nat.factorial_pos _)

theorem rad_step (k : ℕ) : radix (k+1) = radix k ^ (k+2) := by
  simp only [radix,← pow_mul,Nat.factorial_succ (k+1)]
  congr 1
  ring

theorem rad_mono : StrictMono radix := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [rad_step]
  nth_rw 1 [← pow_one (radix k)]
  apply pow_lt_pow_right₀ (rad_two k)
  omega

theorem expo_mono (i : ℕ) : StrictMono (fun k => expo k i) :=
  fun _ _ h => Nat.pow_lt_pow_left (rad_mono h) (by omega)

theorem exp_gap (i k l : ℕ) : expo k i + l ≤ expo (k+l) i := by
  induction l with
  | zero => simp
  | succ l ih => exact Nat.succ_le_of_lt (ih.trans_lt (expo_mono i (Nat.lt_succ_self (k+l))))

noncomputable def trunc (k i : ℕ) : ℝ := ∑ l ∈ Finset.range (k+1), (1/2:ℝ)^expo l i

theorem summ (i : ℕ) : Summable fun k => (1/2:ℝ)^expo k i := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      ((expo_mono i).id_le k)) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem tail_err (k i : ℕ) :
    0 ≤ beta i - trunc k i ∧ beta i - trunc k i ≤ 2 * (1/2:ℝ)^radix (k+1) := by
  have eq : beta i - trunc k i = ∑' l : ℕ, (1/2:ℝ)^expo (l+(k+1)) i := by
    have h := (summ i).sum_add_tsum_nat_add (k+1)
    dsimp [beta,trunc,expo] at *
    linarith only [h]
  rw [eq]
  constructor
  · exact tsum_nonneg (fun _ => by positivity)
  · have geom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    calc
      _ ≤ ∑' l : ℕ, (1/2:ℝ)^radix (k+1) * (1/2:ℝ)^l := by
        apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr (summ i)) (geom.mul_left _)
        intro l
        rw [← pow_add]
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        rw [add_comm l]
        apply (Nat.add_le_add_right _ l).trans (exp_gap i (k+1) l)
        exact Nat.le_pow (by omega)
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem beta_bounds (i : ℕ) : 0 < beta i ∧ beta i ≤ 2 := by
  constructor
  · exact (summ i).tsum_pos (fun _ => by positivity) 0 (by positivity)
  · have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    calc
      _ ≤ ∑' k : ℕ, (1/2:ℝ)^k := (summ i).tsum_le_tsum (fun k =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ((expo_mono i).id_le k)) geo
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

def num (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => num i k * 2^(expo (k+1) i - expo k i) + 1

theorem num_odd (i k : ℕ) : Odd (num i k) := by
  cases k with
  | zero => exact odd_one
  | succ k =>
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt ((expo_mono i) k.lt_succ_self))
    exact ⟨num i k * 2^e,by simp only [num,he,pow_succ]; ring⟩

theorem trunc_dyad (k i : ℕ) : trunc k i = (num i k : ℝ) / 2^expo k i := by
  induction k with
  | zero => simp [trunc,num,one_div,inv_pow]
  | succ k ih =>
    have h : 2^expo (k+1) i = (2:ℝ)^expo k i * 2^(expo (k+1) i - expo k i) := by
      rw [← pow_add,Nat.add_sub_of_le ((expo_mono i).monotone k.le_succ)]
    rw [trunc,Finset.sum_range_succ]
    change trunc k i + _ = _
    rw [ih,num,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,one_div,inv_pow,h]
    field_simp

def weight {m : ℕ} (b : ℕ) (d : Fin m → ℕ) := ∑ i, d i * b^i.val

theorem wt_inj {m b : ℕ} (hb : 1 < b) (d e : Fin m → ℕ) (hd : ∀ i, d i < b)
    (he : ∀ i, e i < b) (eq : weight b d = weight b e) : d = e := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have form (v : Fin (m+1) → ℕ) : weight b v = v 0 + b * weight b (fun i => v i.succ) := by
      unfold weight
      rw [Fin.sum_univ_succ,Finset.mul_sum]
      simp [pow_succ,mul_comm,mul_left_comm]
    rw [form,form] at eq
    have h0 := congrArg (fun k => k % b) eq
    simp [Nat.mod_eq_of_lt (hd 0),Nat.mod_eq_of_lt (he 0)] at h0
    have hs : weight b (fun i => d i.succ) = weight b (fun i => e i.succ) := by
      rw [h0] at eq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel eq)
    have same := ih _ _ (fun i => hd i.succ) (fun i => he i.succ) hs
    funext i
    exact Fin.cases h0 (congrFun same) i
theorem dyad_lower {m : ℕ} (p : MvPolynomial (Fin m) ℤ) (hp : p ≠ 0) (k : ℕ)
    (hdeg : p.totalDegree < radix k) (hc : ∀ d ∈ p.support, (coeff d p).natAbs < radix k) :
    ∃ w : ℕ, w ≤ m*p.totalDegree*(radix k)^m ∧
      1 ≤ (2:ℝ)^w * |aeval (fun i : Fin m => trunc k i) p| := by
  classical
  let b := radix k
  have hb : 1 < b := rad_two k
  let wt (d : Fin m →₀ ℕ) := weight b d
  let W (d : Fin m →₀ ℕ) := b*wt d
  have form (d : Fin m →₀ ℕ) : W d = ∑ i, expo k i.val * d i := by
    simp [W,wt,weight,expo,b,Finset.mul_sum,pow_succ,mul_assoc,mul_comm]
  have cd (d : Fin m →₀ ℕ) (hd : d ∈ p.support) (i : Fin m) : d i ≤ p.totalDegree :=
    (monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)
  obtain ⟨a,ha,hmax⟩ := p.support.exists_max_image wt (support_nonempty.mpr hp)
  have leW (d : Fin m →₀ ℕ) (hd : d ∈ p.support) : W d ≤ W a :=
    Nat.mul_le_mul_left _ (hmax _ hd)
  have gap (d : Fin m →₀ ℕ) (hd : d ∈ p.support) (hne : d ≠ a) : b ≤ W a - W d := by
    have hlt := lt_of_le_of_ne (hmax _ hd) (fun eq => hne (DFunLike.coe_injective
      (wt_inj hb d a (fun i => (cd d hd i).trans_lt hdeg) (fun i => (cd a ha i).trans_lt hdeg) eq)))
    change b ≤ b*wt a-b*wt d
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hlt)
  let N (d : Fin m →₀ ℕ) := ∏ i, (num i.val k)^(d i)
  let Z (d : Fin m →₀ ℕ) : ℤ := coeff d p * (N d : ℤ) * (2:ℤ)^(W a - W d)
  let A := ∑ d ∈ p.support, Z d
  have neq : A ≠ 0 := by
    intro hh
    have rest : (2:ℤ)^b ∣ ∑ d ∈ p.support.erase a, Z d := by
      apply Finset.dvd_sum
      intro d hd
      apply dvd_mul_of_dvd_right _ _
      exact pow_dvd_pow _ (gap d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1)
    have all : (2:ℤ)^b ∣ ∑ d ∈ p.support, Z d := by change (2:ℤ)^b ∣ A; rw [hh]; exact dvd_zero _
    rw [← Finset.sum_erase_add _ _ ha] at all
    have term := (dvd_add_right rest).mp all
    simp [Z] at term
    have natdvd : 2^b ∣ (coeff a p).natAbs * N a := by
      simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr term)
    have cop : Nat.Coprime (2^b) (N a) := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.prod_right (fun i _ => (num_odd i.val k).coprime_two_left.pow_right _)
    have small := Nat.le_of_dvd (Int.natAbs_pos.mpr (mem_support_iff.mp ha)) (cop.dvd_of_dvd_mul_right natdvd)
    exact (not_lt_of_ge small) ((hc a ha).trans (Nat.lt_two_pow_self))
  have mulform (d : Fin m →₀ ℕ) (hd : d ∈ p.support) :
      (2:ℝ)^W a * (((p.coeff d : ℤ) : ℝ) * ∏ i : Fin m, (trunc k i.val)^(d i)) = (Z d : ℝ) := by
    have den : (∏ i : Fin m, ((2:ℝ)^expo k i.val)^(d i)) = 2^W d := by
      simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,form]
    have split : (2:ℝ)^W a = 2^W d * 2^(W a-W d) := by rw [← pow_add,Nat.add_sub_of_le (leW d hd)]
    simp only [trunc_dyad,div_pow,Finset.prod_div_distrib,den,split,Z,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,N,Nat.cast_prod,Nat.cast_pow]
    push_cast
    field_simp
  have eq : (2:ℝ)^W a * aeval (fun i : Fin m => trunc k i) p = A := by
    rw [aeval_def,eval₂_eq',Finset.mul_sum]
    push_cast [A]
    exact Finset.sum_congr rfl mulform
  refine ⟨W a,?_,?_⟩
  · rw [form]
    calc
      _ ≤ ∑ _i : Fin m, b^m * p.totalDegree := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < b) i.isLt) (cd a ha i)
      _ = _ := by simp [b]; ring
  · have bd : (1:ℝ) ≤ |(A:ℝ)| := by exact_mod_cast (Int.one_le_abs neq)
    rwa [← eq,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^W a)] at bd
theorem beta_ind (m : ℕ) : AlgebraicIndependent ℤ (fun i : Fin m => beta i) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p root
  by_contra hp
  let box := Metric.closedBall (0 : Fin m → ℝ) 2
  let ev (x : Fin m → ℝ) := aeval x p
  have cd : ContDiff ℝ 1 ev := by
    change ContDiff ℝ 1 (fun x : Fin m → ℝ => aeval x p)
    clear root hp ev
    induction p using induction_on with
    | C c => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin m → ℝ => (c:ℝ)))
    | add f g hf hg => simpa using hf.add hg
    | mul_X f j hf => simpa using hf.mul (contDiff_apply ℝ ℝ j)
  obtain ⟨K,lip⟩ := cd.contDiffOn.exists_lipschitzOnWith (s := box) one_ne_zero
    (convex_closedBall ..) (isCompact_closedBall ..)
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt ((K:ℝ)*2) (show 1 < (2:ℝ) by norm_num)
  let H := p.support.sup (fun d => (coeff d p).natAbs)
  let k := m + p.totalDegree + H + m*p.totalDegree + q + 2
  let b := radix k
  have hbk : k ≤ b := rad_mono.id_le k
  obtain ⟨w,hw,hlo⟩ := dyad_lower p hp k (by dsimp [k,b] at *; omega) (by
    intro d hd
    have h : (coeff d p).natAbs ≤ H := Finset.le_sup (f := fun d => (coeff d p).natAbs) hd
    exact h.trans_lt (lt_of_lt_of_le (show H < k by dsimp only [k]; omega) hbk))
  have gap : w+q ≤ radix (k+1) := by
    rw [rad_step]
    change w+q ≤ b^(k+2)
    have hb : 1 ≤ b := (rad_two k).trans' (by decide)
    have hbq : m*p.totalDegree+q ≤ b := by dsimp [k] at hbk; omega
    calc
      _ ≤ m*p.totalDegree*b^m + q*b^m := Nat.add_le_add hw (Nat.le_mul_of_pos_right _ (by positivity))
      _ = (m*p.totalDegree+q)*b^m := (Nat.add_mul ..).symm
      _ ≤ b*b^m := Nat.mul_le_mul_right _ hbq
      _ = b^(m+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
  let x : Fin m → ℝ := fun i => trunc k i
  let y : Fin m → ℝ := fun i => beta i
  have absx (i : Fin m) : |x i| = x i := abs_of_nonneg (by dsimp [x,trunc]; positivity)
  have xb : x ∈ box := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs,absx]
    have h := (tail_err k i).1
    dsimp [x]
    linarith [(beta_bounds i).2]
  have yb : y ∈ box := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (beta_bounds i).1]
    exact (beta_bounds i).2
  have distxy : dist x y ≤ 2*(1/2:ℝ)^radix (k+1) := by
    rw [dist_comm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h := tail_err k i
    change |beta i - trunc k i| ≤ _
    rw [abs_of_nonneg h.1]
    exact h.2
  have hi := (lip.dist_le_mul _ xb _ yb).trans (mul_le_mul_of_nonneg_left distxy K.coe_nonneg)
  change dist (aeval x p) (aeval y p) ≤ _ at hi
  rw [show aeval y p = 0 from root,dist_zero_right,Real.norm_eq_abs] at hi
  have est := hlo.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)^w))
  have dp : (2:ℝ)^(w+q) ≤ 2^radix (k+1) := pow_le_pow_right₀ (by norm_num) gap
  rw [pow_add] at dp
  rw [one_div,inv_pow] at est
  have e : (2:ℝ)^radix (k+1) ≤ 2^w*((K:ℝ)*2) := by
    have ee : 1 ≤ 2^w*((K:ℝ)*2) / (2:ℝ)^radix (k+1) := by
      simpa only [div_eq_mul_inv,mul_assoc] using est
    simpa using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^radix (k+1))).mp ee
  exact (not_lt_of_ge (dp.trans e)) (mul_lt_mul_of_pos_left hq (by positivity))

end AvoidBeta
open OMA.S_mo_198304

theorem OMA.solution : type_of% @OMA.S_mo_198304.main := by
  classical
  intro n hn
  let D := degreeBound n
  let a (j : Fin n) (k : Fin D) : ℂ := beta (j.val * D + k.val)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have indR : AlgebraicIndependent ℚ (fun i : Fin (n*D) => beta i) :=
    (AvoidBeta.beta_ind _).extendScalars _
  have indC := indR.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraMap ℝ ℂ).injective
  have ind : AlgebraicIndependent ℚ (fun p : Fin n × Fin D => a p.1 p.2) := by
    simpa [a,finProdFinEquiv,Function.comp_def,Nat.add_comm,Nat.mul_comm] using
      indC.comp finProdFinEquiv finProdFinEquiv.injective
  constructor
  · intro c hc
    have h0 := congrArg (fun p : AvoidIdeals.R n => eval (fun _ => (0:ℂ)) p) hc
    have h1 := congrArg (fun p : AvoidIdeals.R n => eval (fun _ => (1:ℂ)) p) hc
    simp [examplePolynomial] at h0 h1
    have hsum := congrArg Complex.re h1
    simp [← h0,Complex.re_sum] at hsum
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have : Nonempty (Fin (degreeBound n)) := ⟨⟨0,by simp [degreeBound]⟩⟩
    have pos : 0 < ∑ i : Fin n, ∑ k : Fin (degreeBound n), beta (i.val*degreeBound n+k.val) :=
      Finset.sum_pos (fun i _ => Finset.sum_pos (fun k _ => (AvoidBeta.beta_bounds _).1)
        Finset.univ_nonempty) Finset.univ_nonempty
    linarith
  · intro m f hd proper
    exact AvoidIdeals.avoid hn (by simp [D,degreeBound]) a ind f hd proper
