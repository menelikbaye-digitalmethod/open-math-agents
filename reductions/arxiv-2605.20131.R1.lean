import OMAStatements.S_arxiv_2605_20131

-- Credit: @perturbedmuffin
-- The block factorization is Lemma 4.3 in McNulty, arXiv:2610.41555.
namespace OMA.R_arxiv_2605_20131_R1

open OMA.S_arxiv_2605_20131

/-- Construct the R and Kazhdan–Lusztig polynomial families for the given type A recursions. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ R K : PolynomialFamily n, RPolynomials R ∧ KLPolynomials R K

/-- The stable integral transition from monomial symmetric functions to the complete homogeneous basis. -/
def H2 : Prop :=
  ∀ (n : ℕ) (shape : Nat.Partition n), ∃ weights : Nat.Partition n →₀ ℤ,
    ∀ A : ℕ, MvPolynomial.msymm (Fin A) ℤ shape =
      weights.sum (fun part c => MvPolynomial.C c * MvPolynomial.hsymmPart (Fin A) ℤ part)

/-- Graded parabolic restriction: split the parts of the partition between the two blocks. -/
def H3 : Prop := by
  classical
  let model (F : (n : ℕ) → Nat.Partition n → Perm n → Polynomial ℤ) : Prop :=
    ∀ n, ∃ (R K : PolynomialFamily n) (word : Perm n → AdjacentWord n),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (word w)) ∧
      ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
        MonomialWeights shape weights ∧ ∀ w, F n shape w = monomialEvaluation K word weights w
  let block {a b : ℕ} (u : Perm a) (v : Perm b) : Perm (a+b) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr u v)
  exact ∀ F, model F → ∀ a b, 0<a → 0<b → ∀ (u : Perm a) (v : Perm b),
    ∀ shape : Nat.Partition (a+b),
      F (a+b) shape (block u v) = ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts
        then F a pair.1 u * F b pair.2 v else 0

/-- On permutations having no proper block cut, the primitive multiplicities are nonnegative.
The cone consists of sums of intervals of ones, each centered at half the inversion count. -/
def H4 : Prop :=
  let model (F : (n : ℕ) → Nat.Partition n → Perm n → Polynomial ℤ) : Prop :=
    ∀ n, ∃ (R K : PolynomialFamily n) (word : Perm n → AdjacentWord n),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (word w)) ∧
      ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
        MonomialWeights shape weights ∧ ∀ w, F n shape w = monomialEvaluation K word weights w
  let block {a b : ℕ} (u : Perm a) (v : Perm b) : Perm (a+b) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr u v)
  let splits {n : ℕ} (w : Perm n) : Prop :=
    ∃ a b : ℕ, ∃ e : a+b=n, 0<a ∧ 0<b ∧ ∃ u : Perm a, ∃ v : Perm b, e ▸ block u v = w
  let atom (D j : ℕ) : Polynomial ℤ :=
    Polynomial.X^j * ∑ t ∈ Finset.range (D-2*j+1), Polynomial.X^t
  let cone (D : ℕ) := AddSubmonoid.closure {p : Polynomial ℤ | ∃ j, 2*j ≤ D ∧ p = atom D j}
  ∀ F, model F → ∀ n (w : Perm n), ¬ splits w → ∀ shape : Nat.Partition n,
    F n shape w ∈ cone (inversionCount w)



lemma complete_eq_hsymm (A k : ℕ) : completeHomogeneous A k = MvPolynomial.hsymm (Fin A) ℤ k := by
  classical
  let pack (w : {v : Fin k → Fin A // Monotone v}) : Sym (Fin A) k :=
    ⟨(List.ofFn w.val : Multiset (Fin A)), by simp⟩
  have bij : Function.Bijective pack := by
    constructor
    · intro x y h
      have hl : (List.ofFn x.val).Perm (List.ofFn y.val) := Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
      exact Subtype.ext <| List.ofFn_injective <| hl.eq_of_pairwise' x.property.sortedLE_ofFn.pairwise y.property.sortedLE_ofFn.pairwise
    · rintro ⟨s,hs⟩
      have mk (l : List (Fin A)) (hl : l.length = k) (hp : l.SortedLE) :
          ∃ w : Fin k → Fin A, Monotone w ∧ List.ofFn w = l := by
        cases hl
        exact ⟨l.get,hp.monotone_get,l.ofFn_get⟩
      obtain ⟨w,hw,hh⟩ := mk (s.sort (· ≤ ·)) (by simpa using hs) (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))
      refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
      change (List.ofFn w : Multiset (Fin A)) = s
      rw [hh,Multiset.sort_eq]
  rw [completeHomogeneous, ← Finset.sum_filter, Finset.sum_subtype (p := fun w : Fin k → Fin A => Monotone w) _ (by simp), MvPolynomial.hsymm]
  apply Fintype.sum_bijective pack bij
  intro w
  change (∏ i : Fin k, (MvPolynomial.X (w.val i) : MvPolynomial (Fin A) ℤ)) =
    ((↑(List.ofFn w.val) : Multiset (Fin A)).map MvPolynomial.X).prod
  simp [List.map_ofFn, List.prod_ofFn, Function.comp_def]

lemma monomial_weights_iff_h_basis {n : ℕ} (shape : Nat.Partition n) (weights : Nat.Partition n →₀ ℤ) :
    MonomialWeights shape weights ↔ ∀ A : ℕ, MvPolynomial.msymm (Fin A) ℤ shape =
      weights.sum (fun part c => MvPolynomial.C c * MvPolynomial.hsymmPart (Fin A) ℤ part) := by
  unfold MonomialWeights MvPolynomial.hsymmPart
  simp_rw [funext (complete_eq_hsymm _)]



lemma countAfterDescentSwap {n : ℕ} (w : Perm n) (i j : Fin n)
    (hadj : j.val = i.val+1) (hdesc : w j < w i) :
    inversionCount (w * Equiv.swap i j) + 1 = inversionCount w := by
  classical
  let s := Equiv.swap i j
  let e := s.prodCongr s
  let A := Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 < xy.2 ∧ w xy.2 < w xy.1)
  have hlt : i < j := by omega
  have hmem : (i,j) ∈ A := by simp [A,hlt,hdesc]
  have hmap : (Finset.univ.filter (fun xy : Fin n × Fin n =>
      xy.1 < xy.2 ∧ (w*s) xy.2 < (w*s) xy.1)) = (A.erase (i,j)).map e.toEmbedding := by
    apply Finset.ext
    rintro ⟨a,b⟩
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_erase]
    dsimp only [A]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, e, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.Perm.mul_apply, s, Equiv.symm_swap]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [Equiv.swap_apply_def, Prod.mk.injEq] <;> omega
  change (Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 < xy.2 ∧ (w*s) xy.2 < (w*s) xy.1)).card+1 = A.card
  rw [hmap,Finset.card_map,Finset.card_erase_add_one hmem]

lemma existsAdjacentDescent {n : ℕ} (w : Perm n) (hw : w ≠ 1) :
    ∃ i j : Fin n, j.val = i.val+1 ∧ w j < w i := by
  classical
  cases n with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ n =>
    by_contra! h
    have hmono : StrictMono w := Fin.strictMono_iff_lt_succ.mpr fun i =>
      lt_of_le_of_ne (h i.castSucc i.succ rfl)
        (w.injective.ne (ne_of_lt (Fin.castSucc_lt_succ (i := i))))
    exact hw (Equiv.ext fun i => congrFun hmono.eq_id i)

lemma allReducedExpressions {n : ℕ} (w : Perm n) : ∃ steps, ReducedExpression w steps := by
  classical
  induction h : inversionCount w using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases hw : w = 1
    · subst w
      have hnot (x y : Fin n) : ¬ (x < y ∧ y < x) := fun h => h.1.not_gt h.2
      exact ⟨[],by simp [ReducedExpression,inversionCount,hnot]⟩
    · obtain ⟨i,j,hadj,hdesc⟩ := existsAdjacentDescent w hw
      let s := Equiv.swap i j
      have hcnt := countAfterDescentSwap w i j hadj hdesc
      have hlt : inversionCount (w*s) < d := by dsimp [s]; omega
      obtain ⟨steps,hsteps,hprod,hlen⟩ := ih _ hlt (w*s) rfl
      refine ⟨steps ++ [(i,j)],?_,?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact hsteps _ ha
        · obtain rfl := List.mem_singleton.mp ha
          exact hadj
      · simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hprod]
        simp [s,mul_assoc]
      · simp [hlen,s,hcnt]


lemma bruhatBelowOne {n : ℕ} (u : Perm n) : BruhatLE u 1 ↔ u=1 := by
  classical
  constructor
  · intro h
    have hu (i : Fin n) : u i ≤ i := by
      by_contra! hgt
      have hempty : upperPrefixCount (1 : Perm n) i (u i) = 0 := by
        unfold upperPrefixCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hki,hik⟩
        exact hgt.not_ge (hik.trans hki)
      have hpos : 0 < upperPrefixCount u i (u i) := by
        apply Finset.card_pos.mpr
        exact ⟨i,by simp⟩
      exact (not_lt_of_ge (h i (u i))) (hempty ▸ hpos)
    apply Equiv.ext
    intro i
    apply (hu i).antisymm
    by_contra! hgt
    have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun x => (u x).val) (g := fun x => x.val) (fun x _ => hu x) ⟨i,Finset.mem_univ i,hgt⟩
    exact (ne_of_lt hsum) (Equiv.sum_comp u Fin.val)
  · rintro rfl; exact fun i j => le_rfl

lemma RPolynomialsUnique {n : ℕ} {R S : PolynomialFamily n}
    (hR : RPolynomials R) (hS : RPolynomials S) : R = S := by
  classical
  have all (v : Perm n) : ∀ u, R u v = S u v := by
    induction h : inversionCount v using Nat.strong_induction_on generalizing v with
    | h d ih =>
      intro u
      by_cases hv : v = 1
      · subst v
        by_cases hu : u=1
        · subst u; rw [hR.1,hS.1]
        · have hn : ¬ BruhatLE u 1 := fun hb => hu ((bruhatBelowOne u).mp hb)
          rw [hR.2.1 _ _ hn,hS.2.1 _ _ hn]
      · obtain ⟨i,j,hadj,hdesc⟩ := existsAdjacentDescent v hv
        have hcount := countAfterDescentSwap v i j hadj hdesc
        have hlt : inversionCount (v * Equiv.swap i j) < inversionCount v := by omega
        have hrec := ih _ (hlt.trans_le h.le) (v * Equiv.swap i j) rfl
        rw [hR.2.2 u v i j hadj hlt, hS.2.2 u v i j hadj hlt,hrec,hrec u]
  exact funext fun u => funext fun v => all v u

lemma inversionCount_block {a b : ℕ} (u : Perm a) (v : Perm b) :
    inversionCount (finSumFinEquiv.permCongr (Equiv.sumCongr u v)) =
      inversionCount u + inversionCount v := by
  classical
  have formula {n : ℕ} (w : Perm n) : inversionCount w =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ w j < w i then 1 else 0 := by
    unfold inversionCount
    calc
      _ = ∑ ij : Fin n × Fin n, (if ij.1 < ij.2 ∧ w ij.2 < w ij.1 then 1 else 0 : ℕ) := by
        rw [Finset.sum_boole]
        rfl
      _ = _ := Fintype.sum_prod_type _
  let W : Perm (a+b) := finSumFinEquiv.permCongr (Equiv.sumCongr u v)
  have left (i : Fin a) : W (Fin.castAdd b i) = Fin.castAdd b (u i) := by simp [W]
  have right (i : Fin b) : W (Fin.natAdd a i) = Fin.natAdd a (v i) := by simp [W]
  have cross (i : Fin a) (j : Fin b) : ¬Fin.natAdd a j < Fin.castAdd b i := by
    change ¬a+j.val < i.val
    omega
  have left_lt (i j : Fin a) : Fin.castAdd b i < Fin.castAdd b j ↔ i < j := Iff.rfl
  change inversionCount W = _
  simp only [formula,Fin.sum_univ_add,left,right,Fin.natAdd_lt_natAdd_iff,left_lt,
    cross,and_false,false_and,if_false,Finset.sum_const_zero,add_zero,zero_add]



lemma stringsUnimodal :
  let atom (D j : ℕ) : Polynomial ℤ :=
    Polynomial.X^j * ∑ t ∈ Finset.range (D-2*j+1), Polynomial.X^t
  let cone (D : ℕ) := AddSubmonoid.closure {p : Polynomial ℤ | ∃ j, 2*j ≤ D ∧ p = atom D j}
  ∀ D p, p ∈ cone D → PositiveUnimodalSupport p := by
  extract_lets atom cone
  intro D p hp
  have mono : (∀ i, 0 ≤ p.coeff i) ∧
      (∀ i j, i ≤ j → i+j ≤ D → p.coeff i ≤ p.coeff j) ∧
      (∀ i j, i ≤ j → D ≤ i+j → p.coeff j ≤ p.coeff i) := by
    induction hp using AddSubmonoid.closure_induction with
    | mem q hq =>
      obtain ⟨l,hl,rfl⟩ := hq
      have coeff (i : ℕ) : (atom D l).coeff i = if l ≤ i ∧ i+l ≤ D then 1 else 0 := by
        simp only [atom, Polynomial.coeff_X_pow_mul', Polynomial.finsetSum_coeff,
          Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
        split_ifs <;> omega
      refine ⟨fun i => ?_, fun i j hij hsum => ?_, fun i j hij hsum => ?_⟩
      · rw [coeff]; split_ifs <;> norm_num
      · rw [coeff i, coeff j]; split_ifs <;> omega
      · rw [coeff i, coeff j]; split_ifs <;> omega
    | zero => simp
    | add q q' _ _ hq hq' =>
      simp only [Polynomial.coeff_add]
      exact ⟨fun i => add_nonneg (hq.1 i) (hq'.1 i),
        fun i j hij hsum => add_le_add (hq.2.1 i j hij hsum) (hq'.2.1 i j hij hsum),
        fun i j hij hsum => add_le_add (hq.2.2 i j hij hsum) (hq'.2.2 i j hij hsum)⟩
  refine ⟨mono.1, ?_⟩
  intro i j k hij hjk _ _ _
  by_cases h : i+j ≤ D
  · exact (min_le_left _ _).trans (mono.2.1 i j hij.le h)
  · exact (min_le_right _ _).trans (mono.2.2 j k hjk.le (by omega))

open Polynomial

lemma haiman_centered_atom_mul {D E i j : ℕ} (hi : 2*i ≤ D) (hj : 2*j ≤ E) :
    ((X : Polynomial ℤ)^i * (∑ t ∈ Finset.range (D-2*i+1), X^t)) *
      (X^j * (∑ t ∈ Finset.range (E-2*j+1), X^t)) =
      ∑ k ∈ Finset.range (min (D-2*i) (E-2*j) + 1),
        X^(i+j+k) * (∑ t ∈ Finset.range (D+E-2*(i+j+k)+1), X^t) := by
  let haimanString (a : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range (a+1), Polynomial.X^j

  have haimanString_zero : haimanString 0 = 1 := by simp [haimanString]

  have haimanString_last (a : ℕ) : haimanString (a+1) = haimanString a + X^(a+1) :=
    Finset.sum_range_succ _ _

  have haimanString_first (a : ℕ) : haimanString (a+1) = X * haimanString a + 1 := by
    unfold haimanString
    rw [Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero, pow_succ']

  have haimanString_append (a b : ℕ) :
      haimanString (a+b+1) = haimanString a + X^(a+1) * haimanString b := by
    unfold haimanString
    rw [show a+b+1+1 = (a+1)+(b+1) by omega, Finset.sum_range_add, Finset.mul_sum]
    simp only [pow_add]

  have haimanString_product (a b : ℕ) :
      haimanString a * haimanString b =
        ∑ j ∈ Finset.range (min a b+1), X^j * haimanString (a+b-2*j) := by
    induction a generalizing b with
    | zero => simp [haimanString_zero]
    | succ a ih =>
      cases b with
      | zero => simp [haimanString_zero]
      | succ b =>
        have h : haimanString (a+1) * haimanString (b+1) =
            X * (haimanString a * haimanString b) + haimanString (a+1+(b+1)) := by
          rw [show a+1+(b+1) = (b+1)+a+1 by omega, haimanString_append,
            haimanString_first a, haimanString_last b]
          ring
        rw [h,ih,Finset.mul_sum,show min (a+1) (b+1)+1 = (min a b+1)+1 by omega,
          Finset.sum_range_succ' (fun j => X^j * haimanString (a+1+(b+1)-2*j)) (min a b+1)]
        simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, add_left_inj]
        apply Finset.sum_congr rfl
        intro j _
        rw [show a+1+(b+1)-2*(j+1) = a+b-2*j by omega, pow_succ']
        ring

  have haimanString_shifted_product {D E i j : ℕ} (hi : 2*i ≤ D) (hj : 2*j ≤ E) :
      (X^i * haimanString (D-2*i)) * (X^j * haimanString (E-2*j)) =
        ∑ k ∈ Finset.range (min (D-2*i) (E-2*j) + 1),
          X^(i+j+k) * haimanString (D+E-2*(i+j+k)) := by
    calc
      _ = X^(i+j) * (haimanString (D-2*i) * haimanString (E-2*j)) := by rw [pow_add]; ring
      _ = _ := by
        rw [haimanString_product,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add, show D-2*i+(E-2*j)-2*k = D+E-2*(i+j+k) by omega]
        ring

  exact haimanString_shifted_product hi hj

lemma stringsMul :
  let atom (D j : ℕ) : Polynomial ℤ :=
    Polynomial.X^j * ∑ t ∈ Finset.range (D-2*j+1), Polynomial.X^t
  let cone (D : ℕ) := AddSubmonoid.closure {p : Polynomial ℤ | ∃ j, 2*j ≤ D ∧ p = atom D j}
  ∀ D E (p q : Polynomial ℤ), p ∈ cone D → q ∈ cone E → p*q ∈ cone (D+E) := by
  extract_lets atom cone
  intro D E p q hp hq
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    induction hq using AddSubmonoid.closure_induction with
    | mem q hq =>
      obtain ⟨j,hj,rfl⟩ := hq
      have hprod : atom D i * atom E j =
          ∑ k ∈ Finset.range (min (D-2*i) (E-2*j)+1), atom (D+E) (i+j+k) :=
        haiman_centered_atom_mul hi hj
      rw [hprod]
      apply (cone (D+E)).sum_mem
      intro k hk
      apply AddSubmonoid.subset_closure
      have hk' := Finset.mem_range.mp hk
      exact ⟨i+j+k,by omega,rfl⟩
    | zero => simpa only [mul_zero] using (cone (D+E)).zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact (cone (D+E)).add_mem hx hy
  | zero => simpa only [zero_mul] using (cone (D+E)).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (cone (D+E)).add_mem hx hy

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2605_20131.main := by
  classical
  intro hKL hbasis hcop hprimitive
  let model (F : (n : ℕ) → Nat.Partition n → Perm n → Polynomial ℤ) : Prop :=
    ∀ n, ∃ (R K : PolynomialFamily n) (word : Perm n → AdjacentWord n),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (word w)) ∧
      ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
        MonomialWeights shape weights ∧ ∀ w, F n shape w = monomialEvaluation K word weights w
  let block {a b : ℕ} (u : Perm a) (v : Perm b) : Perm (a+b) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr u v)
  let splits {n : ℕ} (w : Perm n) : Prop :=
    ∃ a b : ℕ, ∃ e : a+b=n, 0<a ∧ 0<b ∧ ∃ u : Perm a, ∃ v : Perm b, e ▸ block u v = w
  let atom (D j : ℕ) : Polynomial ℤ :=
    Polynomial.X^j * ∑ t ∈ Finset.range (D-2*j+1), Polynomial.X^t
  let cone (D : ℕ) := AddSubmonoid.closure {p : Polynomial ℤ | ∃ j, 2*j ≤ D ∧ p = atom D j}
  obtain ⟨F, hF⟩ : ∃F, model F := by
    choose R K hR hK using hKL
    choose words hwords using fun n (w : Perm n) => allReducedExpressions w
    choose weights hweights using hbasis
    refine ⟨fun n shape w => monomialEvaluation (K n) (words n) (weights n shape) w, ?_⟩
    intro n
    refine ⟨R n,K n,words n,hR n,hK n,hwords n,?_⟩
    intro shape
    exact ⟨weights n shape, (monomial_weights_iff_h_basis _ _).mpr (hweights n shape), fun _ => rfl⟩
  have allRanks : ∀ n, ∀ (w : Perm n) (shape : Nat.Partition n),
      F n shape w ∈ cone (inversionCount w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w shape
      by_cases hw : splits w
      · obtain ⟨a,b,e,ha,hb,u,v,hw'⟩ := hw
        subst n
        change block u v = w at hw'
        subst w
        rw [hcop F hF a b ha hb u v shape]
        change _ ∈ cone (inversionCount (finSumFinEquiv.permCongr (Equiv.sumCongr u v)))
        rw [inversionCount_block u v]
        apply AddSubmonoid.sum_mem
        rintro ⟨μ,ν⟩ _
        split_ifs
        · apply stringsMul
          · exact ih a (by omega) u μ
          · exact ih b (by omega) v ν
        · exact (cone _).zero_mem
      · exact hprimitive F hF n w hw shape
  intro n
  obtain ⟨R,K,word,hR,hK,hred,hweights⟩ := hF n
  refine ⟨R,K,word,hR,hK,hred,?_⟩
  intro shape
  obtain ⟨c,hc,heval⟩ := hweights shape
  refine ⟨c,hc,fun w => ?_⟩
  rw [← heval]
  exact stringsUnimodal _ _ (allRanks n w shape)

end OMA.R_arxiv_2605_20131_R1
