import OMAStatements.S_arxiv_2211_13072

namespace OMA.S_arxiv_2211_13072

open Polynomial Finset
open scoped BigOperators ComplexConjugate

private lemma rotated_eq_X_pow_add {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ q : ℂ[X], rotated G = X ^ n + q ∧ q.degree < n := by
  classical
  unfold rotated
  let term : Equiv.Perm (Fin n) → ℂ[X] := fun s =>
    ∏ i : Fin n, if s i = i then X else if G.Adj (s i) i then C Complex.I else 0
  have h1 : term 1 = X ^ n := by
    simp [term]
  refine ⟨∑ s ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), term s, ?_, ?_⟩
  · rw [← h1, Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun s hs => ?_
    have hs1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
    have hex : ∃ i : Fin n, s i ≠ i := by
      by_contra h
      push Not at h
      exact hs1 (Equiv.ext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hdeg_le : ∀ i : Fin n,
        (if s i = i then (X : ℂ[X]) else if G.Adj (s i) i then C Complex.I else 0).degree ≤
          if i = i₀ then (0 : WithBot ℕ) else 1 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos rfl, if_neg hi₀]
        split_ifs
        · exact Polynomial.degree_C_le
        · simp
      · rw [if_neg hi]
        split_ifs
        · exact le_of_eq Polynomial.degree_X
        · exact Polynomial.degree_C_le.trans (by decide)
        · simp
    calc
      (term s).degree ≤ ∑ i : Fin n,
          (if s i = i then (X : ℂ[X]) else if G.Adj (s i) i then C Complex.I else 0).degree :=
        Polynomial.degree_prod_le _ _
      _ ≤ ∑ i : Fin n, (if i = i₀ then (0 : WithBot ℕ) else 1) :=
        Finset.sum_le_sum fun i _ => hdeg_le i
      _ < (n : WithBot ℕ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl, zero_add]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then (0 : WithBot ℕ) else 1) =
            ((Finset.univ.erase i₀).card : WithBot ℕ) := by
          have : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then (0 : WithBot ℕ) else 1) =
              ∑ _i ∈ Finset.univ.erase i₀, (1 : WithBot ℕ) :=
            Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hpos : 0 < n := Fin.pos i₀
        have hlt : n - 1 < n := by omega
        exact_mod_cast hlt

private lemma rotated_monic_natDegree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (rotated G).Monic ∧ (rotated G).natDegree = n := by
  obtain ⟨q, hq, hdeg⟩ := rotated_eq_X_pow_add G
  rw [hq]
  have hXn : (X ^ n : ℂ[X]).degree = n := Polynomial.degree_X_pow n
  have hlt : q.degree < (X ^ n : ℂ[X]).degree := by rw [hXn]; exact hdeg
  refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma permanental_eval_I_mul {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℂ) :
    (permanental G).eval (Complex.I * w) = Complex.I ^ n * (rotated G).eval w := by
  classical
  unfold permanental rotated
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hprod : Complex.I ^ n = ∏ _i : Fin n, Complex.I := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · simp
  · simp [Complex.I_mul_I]
  · simp

private lemma roots_re_zero_iff_rotated_im_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ z : ℂ, (permanental G).IsRoot z → z.re = 0) ↔
    (∀ w : ℂ, (rotated G).IsRoot w → w.im = 0) := by
  constructor
  · intro h w hw
    have hperm : (permanental G).IsRoot (Complex.I * w) := by
      rw [Polynomial.IsRoot, permanental_eval_I_mul, hw.eq_zero, mul_zero]
    have hre := h (Complex.I * w) hperm
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      neg_eq_zero] at hre
    exact hre
  · intro h z hz
    let w : ℂ := -Complex.I * z
    have hIw : Complex.I * w = z := by
      dsimp only [w]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hrot : (rotated G).IsRoot w := by
      rw [Polynomial.IsRoot]
      have h0 : Complex.I ^ n * (rotated G).eval w = 0 := by
        rw [← permanental_eval_I_mul, hIw]
        exact hz
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n Complex.I_ne_zero)
    have him := h w hrot
    simp only [w, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_add, neg_mul, one_mul, neg_eq_zero] at him
    exact him

private noncomputable def revCoeff (p : ℂ[X]) (j : ℕ) : ℂ :=
  if j ≤ p.natDegree then p.coeff (p.natDegree - j) else 0

private lemma revCoeff_X_sub_C_mul {p : ℂ[X]} (hp : p.Monic) (r : ℂ) (j : ℕ) :
    revCoeff ((X - C r) * p) (j + 1) = revCoeff p (j + 1) - r * revCoeff p j := by
  have hmon : (X - C r : ℂ[X]).Monic := Polynomial.monic_X_sub_C r
  have hdeg : ((X - C r) * p).natDegree = p.natDegree + 1 := by
    rw [hmon.natDegree_mul hp, Polynomial.natDegree_X_sub_C, add_comm]
  unfold revCoeff
  rw [hdeg]
  by_cases hj : j + 1 ≤ p.natDegree
  · have hj0 : j ≤ p.natDegree := by omega
    have hj1 : j + 1 ≤ p.natDegree + 1 := by omega
    rw [if_pos hj1, if_pos hj, if_pos hj0]
    have hsub1 : p.natDegree + 1 - (j + 1) = p.natDegree - j := by omega
    have hsub2 : p.natDegree - j = (p.natDegree - (j + 1)) + 1 := by omega
    rw [hsub1, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    conv_lhs => rw [hsub2, Polynomial.coeff_X_mul, ← hsub2]
  · by_cases hjeq : j = p.natDegree
    · subst hjeq
      rw [if_pos (le_refl _), if_neg (by omega), if_pos (le_refl _), Nat.sub_self, Nat.sub_self,
        zero_sub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, sub_zero]

private lemma revCoeff_zero_of_monic {p : ℂ[X]} (hp : p.Monic) : revCoeff p 0 = 1 := by
  unfold revCoeff
  simp [hp.coeff_natDegree]

private lemma newton_multiset (R : Multiset ℂ) :
    ∀ k : ℕ,
      (R.map (fun r => r ^ (k + 1))).sum =
        - (k + 1 : ℕ) * revCoeff (R.map (fun r => X - C r)).prod (k + 1) -
        ∑ j ∈ range k, revCoeff (R.map (fun r => X - C r)).prod (j + 1) *
          (R.map (fun r => r ^ (k - j))).sum := by
  induction R using Multiset.induction_on with
  | empty =>
    intro k
    have hrc : ∀ m, revCoeff (1 : ℂ[X]) (m + 1) = 0 := by
      intro m; unfold revCoeff; simp
    simp [hrc]
  | cons r R ih =>
    set p : ℂ[X] := (R.map (fun x => X - C x)).prod with hp_def
    have hp_mon : p.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ (by simp [Polynomial.monic_X_sub_C])
    have hp1_eq : ((r ::ₘ R).map (fun x => X - C x)).prod = (X - C r) * p := by
      simp [hp_def]
    intro k
    rw [hp1_eq]
    have hs : ∀ m, ((r ::ₘ R).map (fun x => x ^ m)).sum = r ^ m + (R.map (fun x => x ^ m)).sum := by
      intro m; simp
    rw [hs (k + 1)]
    have hsum_split :
        ∑ j ∈ range k, revCoeff ((X - C r) * p) (j + 1) * ((r ::ₘ R).map (fun x => x ^ (k - j))).sum =
          (∑ j ∈ range k, revCoeff p (j + 1) * (R.map (fun x => x ^ (k - j))).sum) -
          r * (∑ j ∈ range k, revCoeff p j * (R.map (fun x => x ^ (k - j))).sum) +
          (∑ j ∈ range k, revCoeff p (j + 1) * r ^ (k - j) -
            ∑ j ∈ range k, revCoeff p j * r ^ (k - j + 1)) := by
      simp_rw [hs, revCoeff_X_sub_C_mul hp_mon r]
      have hterm : ∀ j ∈ range k,
          (revCoeff p (j + 1) - r * revCoeff p j) * (r ^ (k - j) + (R.map (fun x => x ^ (k - j))).sum) =
            (revCoeff p (j + 1) * (R.map (fun x => x ^ (k - j))).sum -
              r * (revCoeff p j * (R.map (fun x => x ^ (k - j))).sum)) +
            (revCoeff p (j + 1) * r ^ (k - j) - revCoeff p j * r ^ (k - j + 1)) := by
        intro j _
        rw [pow_succ']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htele :
        ∑ j ∈ range k, revCoeff p (j + 1) * r ^ (k - j) -
          ∑ j ∈ range k, revCoeff p j * r ^ (k - j + 1) =
        revCoeff p k * r - r ^ (k + 1) := by
      clear hsum_split
      induction k with
      | zero => simp [revCoeff_zero_of_monic hp_mon]
      | succ k' ihk =>
        have hstep1 :
            ∑ j ∈ range (k' + 1), revCoeff p (j + 1) * r ^ (k' + 1 - j) =
              r * (∑ j ∈ range k', revCoeff p (j + 1) * r ^ (k' - j)) + revCoeff p (k' + 1) * r := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k' := Finset.mem_range.mp hj
          rw [show k' + 1 - j = (k' - j) + 1 by omega, pow_succ']
          ring
        have hstep2 :
            ∑ j ∈ range (k' + 1), revCoeff p j * r ^ (k' + 1 - j + 1) =
              r * (∑ j ∈ range k', revCoeff p j * r ^ (k' - j + 1)) + revCoeff p k' * r ^ 2 := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k' := Finset.mem_range.mp hj
          rw [show k' + 1 - j + 1 = (k' - j + 1) + 1 by omega, pow_succ']
          ring
        rw [hstep1, hstep2]
        have hlin :
            r * ∑ j ∈ range k', revCoeff p (j + 1) * r ^ (k' - j) + revCoeff p (k' + 1) * r -
              (r * ∑ j ∈ range k', revCoeff p j * r ^ (k' - j + 1) + revCoeff p k' * r ^ 2) =
            r * (∑ j ∈ range k', revCoeff p (j + 1) * r ^ (k' - j) -
              ∑ j ∈ range k', revCoeff p j * r ^ (k' - j + 1)) +
              revCoeff p (k' + 1) * r - revCoeff p k' * r ^ 2 := by
          ring
        rw [hlin, ihk, pow_succ']
        ring
    have hshift :
        ∑ j ∈ range k, revCoeff p j * (R.map (fun x => x ^ (k - j))).sum =
          -(k : ℕ) * revCoeff p k := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [Finset.sum_range_succ', revCoeff_zero_of_monic hp_mon, one_mul, Nat.sub_zero]
        have hih := ih k'
        simp only [Nat.succ_sub_succ]
        linear_combination hih
    rw [hsum_split, htele, hshift, revCoeff_X_sub_C_mul hp_mon r k]
    have hihk := ih k
    push_cast at hihk ⊢
    linear_combination hihk

private lemma moment_eq_roots_sum {p : ℂ[X]} (hp : p.Monic) (k : ℕ) :
    moment p k = (p.roots.map (fun r => r ^ k)).sum := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
  have hprod : (p.roots.map (fun r => X - C r)).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [moment, hcard]
    | succ k =>
      rw [moment]
      have hnewt := newton_multiset p.roots k
      rw [hprod] at hnewt
      rw [hnewt]
      have hterm1 :
          -(↑(k + 1) : ℂ) * p.coeff (p.natDegree - (k + 1)) * (if k + 1 ≤ p.natDegree then 1 else 0) =
            -(↑(k + 1) : ℂ) * revCoeff p (k + 1) := by
        unfold revCoeff
        split_ifs <;> ring
      rw [hterm1]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [ih (k - j) (by omega)]
      rfl

private lemma hankelForm_eq_roots_sum {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin (2 * n) → ℂ) :
    hankelForm (rotated G) v =
      ((rotated G).roots.map (fun w =>
        (∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
        (∑ j : Fin (2 * n), v j * w ^ j.val))).sum := by
  have hmon := (rotated_monic_natDegree G).1
  unfold hankelForm
  simp_rw [moment_eq_roots_sum hmon]
  have hinner : ∀ i j : Fin (2 * n),
      conj (v i) * v j * ((rotated G).roots.map (fun w => w ^ (i.val + j.val))).sum =
        ((rotated G).roots.map (fun w => conj (v i) * w ^ i.val * (v j * w ^ j.val))).sum := by
    intro i j
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun w _ => ?_
    rw [pow_add]
    ring
  simp_rw [hinner]
  have hsum_multiset : ∀ (R : Multiset ℂ),
      ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        (R.map (fun w => conj (v i) * w ^ i.val * (v j * w ^ j.val))).sum =
      (R.map (fun w =>
        (∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
        (∑ j : Fin (2 * n), v j * w ^ j.val))).sum := by
    intro R
    induction R using Multiset.induction_on with
    | empty => simp
    | cons w R ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
  exact hsum_multiset (rotated G).roots

private lemma w_main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ z : ℂ, (permanental G).IsRoot z → z.re = 0) ↔
    ∀ v : Fin (2 * n) → ℂ, NonnegativeReal (hankelForm (rotated G) v) := by
  intro n G
  rw [roots_re_zero_iff_rotated_im_zero G]
  have ⟨hmon, hdeg⟩ := rotated_monic_natDegree G
  have hne : rotated G ≠ 0 := hmon.ne_zero
  constructor
  · intro hreal v
    rw [hankelForm_eq_roots_sum G v]
    have hall : ∀ w ∈ (rotated G).roots,
        NonnegativeReal ((∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
          (∑ j : Fin (2 * n), v j * w ^ j.val)) := by
      intro w hw
      have him : w.im = 0 := hreal w ((Polynomial.mem_roots hne).mp hw)
      have hconj : conj w = w := Complex.conj_eq_iff_im.mpr him
      have h1 : ∑ i : Fin (2 * n), conj (v i) * w ^ i.val =
          conj (∑ i : Fin (2 * n), v i * w ^ i.val) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, hconj]
      rw [h1]
      set z := ∑ j : Fin (2 * n), v j * w ^ j.val
      refine ⟨?_, ?_⟩
      · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hsum_nn : ∀ (R : Multiset ℂ), (∀ w ∈ R, NonnegativeReal w) → NonnegativeReal R.sum := by
      intro R hR
      induction R using Multiset.induction_on with
      | empty => exact ⟨rfl, le_refl 0⟩
      | cons a R ih =>
        have ha := hR a (Multiset.mem_cons_self a R)
        have hR' := ih fun x hx => hR x (Multiset.mem_cons_of_mem hx)
        exact ⟨by simp [ha.1, hR'.1], by simp; linarith [ha.2, hR'.2]⟩
    exact hsum_nn _ fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact hall w hw
  · intro hpsd w₀ hw₀
    by_contra him0
    have hw₀_mem : w₀ ∈ (rotated G).roots := (Polynomial.mem_roots hne).mpr hw₀
    have hne_conj : w₀ ≠ conj w₀ := by
      intro h
      exact him0 (Complex.conj_eq_iff_im.mp h.symm)
    let Rfin : Finset ℂ := (rotated G).roots.toFinset
    let S : Finset ℂ := Rfin ∪ Rfin.image conj
    have hS_card : S.card ≤ 2 * n := by
      have hRcard : Rfin.card ≤ n := by
        have h1 : Rfin.card ≤ (rotated G).roots.card := Multiset.toFinset_card_le _
        have h2 : (rotated G).roots.card ≤ (rotated G).natDegree := Polynomial.card_roots' _
        omega
      have hU : S.card ≤ Rfin.card + (Rfin.image conj).card := Finset.card_union_le _ _
      have hI : (Rfin.image conj).card ≤ Rfin.card := Finset.card_image_le
      omega
    let f : ℂ → ℂ := fun z => if z = w₀ then 1 else if z = conj w₀ then -1 else 0
    let Q : ℂ[X] := Lagrange.interpolate S id f
    have hQ_eval : ∀ z ∈ S, Q.eval z = f z := by
      intro z hz
      exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) hz
    let v : Fin (2 * n) → ℂ := fun j => Q.coeff j.val
    have hv_eval : ∀ z : ℂ, ∑ j : Fin (2 * n), v j * z ^ j.val = Q.eval z := by
      intro z
      rw [Polynomial.eval_eq_sum_range' (n := 2 * n)]
      · rw [Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * z ^ k)]
      · by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.natDegree_zero]
          have h1 : 0 < (rotated G).roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨w₀, hw₀_mem⟩
          have h2 : (rotated G).roots.card ≤ (rotated G).natDegree := Polynomial.card_roots' _
          omega
        · have hlt : Q.degree < (S.card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt f (fun _ _ _ _ h => h)
          rw [Polynomial.degree_eq_natDegree hQ0] at hlt
          have hnat : Q.natDegree < S.card := WithBot.coe_lt_coe.mp hlt
          omega
    have hv_conj : ∀ z : ℂ, ∑ i : Fin (2 * n), conj (v i) * z ^ i.val = conj (Q.eval (conj z)) := by
      intro z
      rw [← hv_eval (conj z), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, Complex.conj_conj]
    have hval := hpsd v
    rw [hankelForm_eq_roots_sum G v] at hval
    have hterm_le : ∀ w ∈ (rotated G).roots,
        ((∑ i : Fin (2 * n), conj (v i) * w ^ i.val) * (∑ j : Fin (2 * n), v j * w ^ j.val)).re ≤
          if w = w₀ then -1 else 0 := by
      intro w hw
      rw [hv_eval, hv_conj]
      have hwS : w ∈ S := Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hw)
      have hcwS : conj w ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hw))
      rw [hQ_eval w hwS, hQ_eval (conj w) hcwS]
      by_cases h1 : w = w₀
      · rw [h1]
        have hconj_ne : conj w₀ ≠ w₀ := hne_conj.symm
        simp only [f, ↓reduceIte, hconj_ne, map_neg, map_one, mul_one, Complex.neg_re,
          Complex.one_re, le_refl]
      · by_cases h2 : w = conj w₀
        · rw [h2]
          have hconj_ne : conj w₀ ≠ w₀ := hne_conj.symm
          simp only [f, hconj_ne, ↓reduceIte, Complex.conj_conj, map_one, one_mul, Complex.neg_re,
            Complex.one_re]
          norm_num
        · simp [f, h1, h2]
    have hre_sum : ∀ (R : Multiset ℂ),
        (R.sum).re = (R.map Complex.re).sum := by
      intro R
      induction R using Multiset.induction_on with
      | empty => simp
      | cons a R ih => simp [ih]
    have hneg :
        (((rotated G).roots.map (fun w =>
          (∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
          (∑ j : Fin (2 * n), v j * w ^ j.val))).sum).re ≤ -1 := by
      rw [hre_sum, Multiset.map_map]
      have hmem : w₀ ∈ (rotated G).roots := hw₀_mem
      obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hmem
      rw [hR', Multiset.map_cons, Multiset.sum_cons]
      have hhead :
          ((∑ i : Fin (2 * n), conj (v i) * w₀ ^ i.val) * (∑ j : Fin (2 * n), v j * w₀ ^ j.val)).re ≤ -1 := by
        simpa using hterm_le w₀ hw₀_mem
      have htail :
          (R'.map (Complex.re ∘ fun w =>
            (∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
            (∑ j : Fin (2 * n), v j * w ^ j.val))).sum ≤ 0 := by
        have hle0 : ∀ x ∈ R'.map (Complex.re ∘ fun w =>
            (∑ i : Fin (2 * n), conj (v i) * w ^ i.val) *
            (∑ j : Fin (2 * n), v j * w ^ j.val)), x ≤ 0 := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
          have hw' : w ∈ (rotated G).roots := by rw [hR']; exact Multiset.mem_cons_of_mem hw
          have h := hterm_le w hw'
          dsimp only [Function.comp_apply]
          split_ifs at h <;> linarith
        have hsum_le : ∀ (M : Multiset ℝ), (∀ x ∈ M, x ≤ 0) → M.sum ≤ 0 := by
          intro M hM
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ih =>
            have ha := hM a (Multiset.mem_cons_self a M)
            have hM' := ih fun x hx => hM x (Multiset.mem_cons_of_mem hx)
            simp; linarith
        exact hsum_le _ hle0
      dsimp only [Function.comp_apply]
      linarith
    linarith [hval.2]

end OMA.S_arxiv_2211_13072

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13072.main := OMA.S_arxiv_2211_13072.w_main
