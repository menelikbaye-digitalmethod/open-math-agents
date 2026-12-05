import OMAStatements.S_oeis_a069911

namespace OMA.P_oeis_a069911

open OMA.S_oeis_a069911

private noncomputable abbrev Xq : PowerSeries ℚ := PowerSeries.X

-- Part 1: Truncated PowerSeries agreement utilities

private def AgreeUpTo (N : ℕ) (F G : PowerSeries ℚ) : Prop :=
  ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G

private lemma agree_refl {N : ℕ} (F : PowerSeries ℚ) : AgreeUpTo N F F :=
  fun _ _ => rfl

private lemma agree_symm {N : ℕ} {F G : PowerSeries ℚ} (h : AgreeUpTo N F G) :
    AgreeUpTo N G F :=
  fun k hk => (h k hk).symm

private lemma agree_trans {N : ℕ} {F G H : PowerSeries ℚ}
    (h1 : AgreeUpTo N F G) (h2 : AgreeUpTo N G H) : AgreeUpTo N F H :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agree_mono {M N : ℕ} (hMN : M ≤ N) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo M F G :=
  fun k hk => h k (hk.trans hMN)

private lemma agree_mul_left {N : ℕ} (H : PowerSeries ℚ) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo N (H * F) (H * G) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a H * PowerSeries.coeff b F),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a H * PowerSeries.coeff b G)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (k - i) (by omega)]

private lemma agree_mul_right {N : ℕ} (H : PowerSeries ℚ) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo N (F * H) (G * H) := by
  rw [mul_comm F H, mul_comm G H]
  exact agree_mul_left H h

private lemma agree_cancel_unit {N : ℕ} {U F G : PowerSeries ℚ}
    (hU : PowerSeries.coeff 0 U = 1) (h : AgreeUpTo N (U * F) (U * G)) :
    AgreeUpTo N F G := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hmul := h k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a U * PowerSeries.coeff b F),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a U * PowerSeries.coeff b G)] at hmul
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hmul
    have hrest :
        ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) U * PowerSeries.coeff (k - (x + 1)) F =
        ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) U * PowerSeries.coeff (k - (x + 1)) G := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [ih (k - (x + 1)) (by omega) (by omega)]
    rw [hrest, Nat.sub_zero, hU, one_mul, one_mul] at hmul
    exact add_left_cancel hmul

private lemma coeff_zero_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    PowerSeries.coeff 0 (1 - Xq ^ d) = 1 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have hne : (0 : ℕ) ≠ d := by omega
  simp [hne]

private lemma coeff_zero_mul (F G : PowerSeries ℚ) :
    PowerSeries.coeff 0 (F * G) = PowerSeries.coeff 0 F * PowerSeries.coeff 0 G := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

private lemma coeff_zero_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    PowerSeries.coeff 0 (∏ i ∈ s, (1 - Xq ^ f i)) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, coeff_zero_mul,
      coeff_zero_one_sub_X_pow (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), one_mul]

private lemma agree_one_sub_X_pow {N d : ℕ} (hd : N < d) :
    AgreeUpTo N (1 - Xq ^ d) 1 := by
  intro k hk
  rw [map_sub, PowerSeries.coeff_X_pow]
  have hne : k ≠ d := by omega
  simp [hne]

private lemma agree_prod_one_sub_high {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, N < f i) :
    AgreeUpTo N (∏ i ∈ s, (1 - Xq ^ f i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using agree_refl 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := agree_one_sub_X_pow (hf a (Finset.mem_insert_self a t))
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h3 := agree_mul_right (∏ i ∈ t, (1 - Xq ^ f i)) h1
    rw [one_mul] at h3
    exact agree_trans h3 h2

-- Part 2: Restricted partition generating functions

private def partCount (S : Finset ℕ) (m : ℕ) : ℕ :=
  (Nat.Partition.restricted m (· ∈ S)).card

private lemma partCount_empty (m : ℕ) :
    partCount ∅ m = if m = 0 then 1 else 0 := by
  unfold partCount Nat.Partition.restricted
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have huniv : ({x : Nat.Partition 0 | ∀ i ∈ x.parts, i ∈ (∅ : Finset ℕ)} : Finset (Nat.Partition 0)) =
        {⟨0, by simp, by simp⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        apply Nat.Partition.ext
        change x.parts = 0
        have hsum : x.parts.sum = 0 := x.parts_sum
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < a := x.parts_pos ha
        have hle : a ≤ x.parts.sum := Multiset.le_sum_of_mem ha
        omega
      · rintro rfl; simp
    rw [huniv, Finset.card_singleton]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hne : x.parts ≠ 0 := by
      intro h0
      have hsum := x.parts_sum
      rw [h0] at hsum
      simp at hsum
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Finset.notMem_empty a (hx a ha)

private lemma partCount_insert {k : ℕ} {T : Finset ℕ} (hk : 0 < k) (hkt : k ∉ T) (m : ℕ) :
    partCount (insert k T) m =
      partCount T m + if k ≤ m then partCount (insert k T) (m - k) else 0 := by
  unfold partCount
  set A := Nat.Partition.restricted m (· ∈ insert k T)
  have hsplit := (Finset.card_filter_add_card_filter_not (s := A) (p := fun x => k ∉ x.parts)).symm
  rw [hsplit]
  congr 1
  · congr 1
    ext x
    simp only [A, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨hmem, hnot⟩ i hi
      rcases hmem i hi with rfl | hiT
      · exact False.elim (hnot hi)
      · exact hiT
    · intro hT
      refine ⟨fun i hi => Or.inr (hT i hi), fun hkm => hkt (hT k hkm)⟩
  · split_ifs with hkm
    · refine Finset.card_bij
        (fun x hx =>
          { parts := x.parts.erase k
            parts_pos := fun hi => x.parts_pos (Multiset.mem_of_mem_erase hi)
            parts_sum := by
              have hkin : k ∈ x.parts := by
                simp only [Finset.mem_filter, not_not] at hx
                exact hx.2
              have hcons := congrArg Multiset.sum (Multiset.cons_erase hkin)
              rw [Multiset.sum_cons, x.parts_sum] at hcons
              omega })
        ?_ ?_ ?_
      · intro x hx
        simp only [A, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        exact hx.1 i (Multiset.mem_of_mem_erase hi)
      · intro x1 hx1 x2 hx2 heq
        have h1 : k ∈ x1.parts := by simp only [Finset.mem_filter, not_not] at hx1; exact hx1.2
        have h2 : k ∈ x2.parts := by simp only [Finset.mem_filter, not_not] at hx2; exact hx2.2
        have hparts : x1.parts.erase k = x2.parts.erase k := congrArg Nat.Partition.parts heq
        ext
        rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts]
      · intro y hy
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨{ parts := k ::ₘ y.parts
                  parts_pos := by
                    intro i hi
                    rcases Multiset.mem_cons.mp hi with rfl | hiy
                    · exact hk
                    · exact y.parts_pos hiy
                  parts_sum := by
                    rw [Multiset.sum_cons, y.parts_sum]
                    omega }, ?_, ?_⟩
        · simp only [A, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not]
          refine ⟨fun i hi => ?_, Multiset.mem_cons_self k y.parts⟩
          rcases Multiset.mem_cons.mp hi with rfl | hiy
          · exact Finset.mem_insert_self _ T
          · exact hy i hiy
        · apply Nat.Partition.ext
          exact Multiset.erase_cons_head k y.parts
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, not_not] at hx
      have hle : k ≤ x.parts.sum := Multiset.le_sum_of_mem hx.2
      rw [x.parts_sum] at hle
      omega

private lemma prod_one_sub_mul_partCount (S : Finset ℕ) (hS : ∀ i ∈ S, 0 < i) :
    (∏ i ∈ S, (1 - Xq ^ i)) *
      PowerSeries.mk (fun m => (partCount S m : ℚ)) = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    ext m
    rw [PowerSeries.coeff_mk, partCount_empty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | insert k T hkt ih =>
    have hk : 0 < k := hS k (Finset.mem_insert_self k T)
    have hT : ∀ i ∈ T, 0 < i := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hkt, mul_comm (1 - Xq ^ k), mul_assoc]
    have hstep : (1 - Xq ^ k) *
        PowerSeries.mk (fun m => (partCount (insert k T) m : ℚ)) =
        PowerSeries.mk (fun m => (partCount T m : ℚ)) := by
      ext m
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hrec := partCount_insert hk hkt m
      split_ifs with hkm
      · have hrec' : (partCount (insert k T) m : ℚ) =
            (partCount T m : ℚ) + (partCount (insert k T) (m - k) : ℚ) := by
          exact_mod_cast (by simpa [hkm] using hrec)
        linarith
      · have hrec' : (partCount (insert k T) m : ℚ) = (partCount T m : ℚ) := by
          exact_mod_cast (by simpa [hkm] using hrec)
        linarith
    rw [hstep, ih hT]

private lemma restricted_eq_partCount (P : ℕ → Prop) [DecidablePred P] (M m : ℕ) (hm : m ≤ M) :
    (Nat.Partition.restricted m P).card = partCount ((Finset.Icc 1 M).filter P) m := by
  unfold partCount Nat.Partition.restricted
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · intro hx i hi
    have hpos : 0 < i := x.parts_pos hi
    have hle : i ≤ x.parts.sum := Multiset.le_sum_of_mem hi
    rw [x.parts_sum] at hle
    exact ⟨⟨by omega, by omega⟩, hx i hi⟩
  · intro hx i hi
    exact (hx i hi).2

private lemma agree_prod_restricted (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    AgreeUpTo M
      ((∏ i ∈ (Finset.Icc 1 M).filter P, (1 - Xq ^ i)) *
        PowerSeries.mk (fun m => ((Nat.Partition.restricted m P).card : ℚ)))
      1 := by
  set S := (Finset.Icc 1 M).filter P
  have hS : ∀ i ∈ S, 0 < i := fun i hi => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    omega
  have hA : AgreeUpTo M
      (PowerSeries.mk (fun m => ((Nat.Partition.restricted m P).card : ℚ)))
      (PowerSeries.mk (fun m => (partCount S m : ℚ))) := by
    intro k hk
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, restricted_eq_partCount P M k hk]
  have hmul := agree_mul_left (∏ i ∈ S, (1 - Xq ^ i)) hA
  rw [prod_one_sub_mul_partCount S hS] at hmul
  exact hmul

-- Part 3: Finite polynomial Jacobi Triple Product

private abbrev QPoly := Polynomial ℤ
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev ZVar : Polynomial QPoly := Polynomial.X

private noncomputable def Qprod (n : ℕ) : QPoly :=
  ∏ i ∈ Finset.Icc 1 n, (1 - qVar ^ (2 * i))

private noncomputable def PmatA (M : ℕ) : Polynomial QPoly :=
  ∏ m ∈ Finset.Icc 1 M, (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))

private noncomputable def PmatB (M : ℕ) : Polynomial QPoly :=
  ∏ m ∈ Finset.Icc 1 M, (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar)

private noncomputable def Pmat (M : ℕ) : Polynomial QPoly := PmatA M * PmatB M

private lemma one_sub_qVar_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1 - qVar ^ d : QPoly) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : QPoly => p.coeff 0) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero, qVar, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at h0
  have hne : (0 : ℕ) ≠ d := by omega
  simp [hne] at h0

private lemma Qprod_ne_zero (n : ℕ) : Qprod n ≠ 0 := by
  unfold Qprod
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi1 := (Finset.mem_Icc.mp hi).1
  exact one_sub_qVar_pow_ne_zero (by omega)

private lemma Qprod_succ (n : ℕ) : Qprod (n + 1) = Qprod n * (1 - qVar ^ (2 * (n + 1))) := by
  unfold Qprod
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

private lemma Qprod_split {a b : ℕ} (hab : a ≤ b) :
    Qprod b = Qprod a * ∏ i ∈ Finset.Icc (a + 1) b, (1 - qVar ^ (2 * i)) := by
  unfold Qprod
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union hdisj]

private lemma coeff_comp_C_mul_X (f : Polynomial QPoly) (c : QPoly) (j : ℕ) :
    (f.comp (Polynomial.C c * ZVar)).coeff j = c ^ j * f.coeff j := by
  induction f using Polynomial.induction_on' generalizing j with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul,
      show ZVar ^ n = Polynomial.X ^ n from rfl, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h; simp; ring
    · have h' : n ≠ j := Ne.symm h
      simp [h, h']

private lemma PmatA_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) * (PmatA M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C qVar * ZVar) * PmatA M := by
  have hcomp : (PmatA M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      ∏ m ∈ Finset.Icc 1 M, (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    unfold PmatA
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [ZVar]
  rw [hcomp]
  have hsplit1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplitM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.prod_insert (by simp)]
  have hshift : (∏ m ∈ Finset.Icc 2 M,
      (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
      Polynomial.C (qVar ^ (2 * (M - 1))) *
        ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    have hbij : (∏ m ∈ Finset.Icc 2 M,
        (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
        ∏ m ∈ Finset.Icc 1 (M - 1),
          (Polynomial.C (qVar ^ 2) * (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) := by
      refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hexp : 2 * m - 1 = 2 + (2 * (m - 1) - 1) := by omega
        rw [hexp, pow_add, map_mul]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, ← map_pow, ← pow_mul]
    have hcard : M - 1 + 1 - 1 = M - 1 := by omega
    rw [hcard]
  rw [hshift]
  have h1 : Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * 1 - 1)) =
      Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) := by
    have : (2 * 1 - 1 : ℕ) = 1 := rfl
    rw [this, pow_one, sq, map_mul]
    ring
  rw [h1]
  have hA : PmatA M = (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
      ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    unfold PmatA
    rw [hsplitM, Finset.prod_insert (by simp; omega)]
  rw [hA]
  have hexp : Polynomial.C qVar * Polynomial.C (qVar ^ (2 * (M - 1))) =
      Polynomial.C (qVar ^ (2 * M - 1)) := by
    rw [← map_mul, ← pow_succ']
    congr 2; omega
  calc (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
        (Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) *
          (Polynomial.C (qVar ^ (2 * (M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))))
      = (Polynomial.C qVar * Polynomial.C (qVar ^ (2 * (M - 1)))) * (1 + Polynomial.C qVar * ZVar) *
          ((ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) := by ring
    _ = _ := by rw [hexp]

private lemma PmatB_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (1 + Polynomial.C qVar * ZVar) * (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * PmatB M := by
  have hcomp : (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      ∏ m ∈ Finset.Icc 2 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) := by
    unfold PmatB
    rw [Polynomial.prod_comp]
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [ZVar, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      have hexp : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [hexp, pow_add, map_mul]
      ring
  rw [hcomp]
  have hsplit1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplitM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hL : (1 + Polynomial.C qVar * ZVar) *
      ∏ m ∈ Finset.Icc 2 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) =
      ∏ m ∈ Finset.Icc 1 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) := by
    rw [hsplit1, Finset.prod_insert (by simp)]
    have : (2 * 1 - 1 : ℕ) = 1 := rfl
    rw [this, pow_one]
  rw [hL, hsplitM, Finset.prod_insert (by simp)]
  have : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [this]
  rfl

private lemma Pmat_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) * (Pmat M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * Pmat M := by
  unfold Pmat
  rw [Polynomial.mul_comp, ← mul_assoc, PmatA_func_eq hM]
  calc Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C qVar * ZVar) * PmatA M *
        (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar)
      = Polynomial.C (qVar ^ (2 * M - 1)) * PmatA M *
          ((1 + Polynomial.C qVar * ZVar) * (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar)) := by ring
    _ = Polynomial.C (qVar ^ (2 * M - 1)) * PmatA M *
          ((1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * PmatB M) := by rw [PmatB_func_eq hM]
    _ = _ := by ring

private lemma Pmat_deg_and_top (M : ℕ) :
    (Pmat M).natDegree ≤ 2 * M ∧ (Pmat M).coeff (2 * M) = qVar ^ (M ^ 2) := by
  induction M with
  | zero =>
    have h0 : Pmat 0 = 1 := by simp [Pmat, PmatA, PmatB]
    rw [h0]; simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : Pmat (M + 1) =
        Pmat M * ((ZVar + Polynomial.C (qVar ^ (2 * M + 1))) *
          (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar)) := by
      unfold Pmat PmatA PmatB
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
      rw [this]
      ring
    set f : Polynomial QPoly := (ZVar + Polynomial.C (qVar ^ (2 * M + 1))) *
      (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar)
    have hf_eq : f = Polynomial.C (qVar ^ (2 * M + 1)) * ZVar ^ 2 +
        Polynomial.C (1 + qVar ^ (2 * M + 1) * qVar ^ (2 * M + 1)) * ZVar +
        Polynomial.C (qVar ^ (2 * M + 1)) := by
      dsimp only [f]
      simp only [map_add, map_one, map_mul]
      ring
    have hf_deg : f.natDegree ≤ 2 := by
      rw [hf_eq]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
    have hf_top : f.coeff 2 = qVar ^ (2 * M + 1) := by
      rw [hf_eq, Polynomial.coeff_add, Polynomial.coeff_add,
        show ZVar = Polynomial.X from rfl, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hstep]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Pmat M).coeff i * f.coeff j)]
    have hterm : ∀ i ∈ Finset.range (2 * (M + 1) + 1),
        (Pmat M).coeff i * f.coeff (2 * (M + 1) - i) =
          if i = 2 * M then (Pmat M).coeff (2 * M) * f.coeff 2 else 0 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases heq : i = 2 * M
      · subst heq
        have hsub : 2 * (M + 1) - 2 * M = 2 := by omega
        simp [hsub]
      · rw [if_neg heq]
        by_cases hgt : 2 * M < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 hgt), zero_mul]
        · have hgt2 : 2 < 2 * (M + 1) - i := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hgt2), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (2 * M)]
    have hmem : 2 * M ∈ Finset.range (2 * (M + 1) + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hmem, ih.2, hf_top, ← pow_add]
    congr 1; ring

private lemma Pmat_coeff_rec {M j : ℕ} (hM : 1 ≤ M) (hj : j < 2 * M) :
    qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) * (Pmat M).coeff j =
      qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (j + 1))) * (Pmat M).coeff (j + 1) := by
  have h := congrArg (fun p : Polynomial QPoly => p.coeff (j + 1)) (Pmat_func_eq hM)
  have hL : ((ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
      (Pmat M).comp (Polynomial.C (qVar ^ 2) * ZVar)).coeff (j + 1) =
      qVar ^ (2 * j) * (Pmat M).coeff j +
        qVar ^ (2 * M - 1) * qVar ^ (2 * j + 2) * (Pmat M).coeff (j + 1) := by
    rw [add_mul, Polynomial.coeff_add, show ZVar = Polynomial.X from rfl,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
    have h1 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h1]
    ring
  have hR : (Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) *
      Pmat M).coeff (j + 1) =
      qVar ^ (2 * M - 1) * (Pmat M).coeff (j + 1) +
        qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1) * (Pmat M).coeff j := by
    have hrew : Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) *
        Pmat M =
        Polynomial.C (qVar ^ (2 * M - 1)) * Pmat M +
          Polynomial.C (qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1)) * (Polynomial.X * Pmat M) := by
      rw [map_mul]; simp only [ZVar]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
  rw [hL, hR] at h
  have hexp1 : qVar ^ (2 * j) * qVar ^ (2 * (2 * M - j)) =
      qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hexp2 : qVar ^ (2 * (j + 1)) = qVar ^ (2 * j + 2) := rfl
  rw [mul_sub, mul_one, sub_mul, mul_sub, mul_one, sub_mul, hexp1, hexp2]
  linear_combination h

private lemma Pmat_coeff_Qprod (M j : ℕ) (hj : j ≤ 2 * M) :
    (Pmat M).coeff j * Qprod (2 * M - j) * Qprod j =
      qVar ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2) * Qprod (2 * M) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * M - j := ⟨2 * M - j, rfl⟩
  induction d generalizing j with
  | zero =>
    have hjM : j = 2 * M := by omega
    subst hjM
    have hsub : 2 * M - 2 * M = 0 := Nat.sub_self _
    have habs : ((2 * M : ℕ) - (M : ℤ)).natAbs = M := by omega
    rw [hsub, habs, (Pmat_deg_and_top M).2]
    have hQ0 : Qprod 0 = 1 := by simp [Qprod]
    rw [hQ0, mul_one]
  | succ d ih =>
    have hM1 : 1 ≤ M := by omega
    have hjlt : j < 2 * M := by omega
    have hnext := ih (j + 1) (by omega) (by omega)
    have hrec := Pmat_coeff_rec hM1 hjlt
    have h2Mj : 2 * M - j = (2 * M - (j + 1)) + 1 := by omega
    have hq_ne : qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (one_sub_qVar_pow_ne_zero (by omega))
    apply mul_left_cancel₀ hq_ne
    have hQ1 : Qprod (2 * M - j) = Qprod (2 * M - (j + 1)) * (1 - qVar ^ (2 * (2 * M - j))) := by
      rw [h2Mj, Qprod_succ]
    have hQ2 : Qprod (j + 1) = Qprod j * (1 - qVar ^ (2 * (j + 1))) := Qprod_succ j
    have hexp : 2 * j + ((j : ℤ) - (M : ℤ)).natAbs ^ 2 =
        (2 * M - 1) + (((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2 := by
      have h2M : 1 ≤ 2 * M := by omega
      zify [h2M]
      rw [sq_abs, sq_abs]
      ring
    calc qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) *
          ((Pmat M).coeff j * Qprod (2 * M - j) * Qprod j)
        = (qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) * (Pmat M).coeff j) *
            Qprod (2 * M - j) * Qprod j := by ring
      _ = (qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (j + 1))) * (Pmat M).coeff (j + 1)) *
            (Qprod (2 * M - (j + 1)) * (1 - qVar ^ (2 * (2 * M - j)))) * Qprod j := by
          rw [hrec, hQ1]
      _ = qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (2 * M - j))) *
            ((Pmat M).coeff (j + 1) * Qprod (2 * M - (j + 1)) *
              (Qprod j * (1 - qVar ^ (2 * (j + 1))))) := by ring
      _ = qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (2 * M - j))) *
            (qVar ^ ((((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2) * Qprod (2 * M)) := by
          rw [← hQ2, hnext]
      _ = (qVar ^ (2 * M - 1) * qVar ^ ((((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2)) *
            (1 - qVar ^ (2 * (2 * M - j))) * Qprod (2 * M) := by ring
      _ = (qVar ^ (2 * j) * qVar ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2)) *
            (1 - qVar ^ (2 * (2 * M - j))) * Qprod (2 * M) := by
          rw [← pow_add, ← pow_add, hexp]
      _ = _ := by ring

private lemma Qprod_mul_Pmat_coeff (M j : ℕ) (hj : j ≤ 2 * M) :
    let r := ((j : ℤ) - (M : ℤ)).natAbs
    Qprod M * (Pmat M).coeff j =
      qVar ^ (r ^ 2) *
        (∏ i ∈ Finset.Icc (M - r + 1) M, (1 - qVar ^ (2 * i))) *
        (∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - qVar ^ (2 * i))) := by
  intro r
  have hrM : r ≤ M := by dsimp only [r]; omega
  have hpair : Qprod (2 * M - j) * Qprod j = Qprod (M - r) * Qprod (M + r) := by
    by_cases hle : j ≤ M
    · have h1 : M - r = j := by dsimp only [r]; omega
      have h2 : M + r = 2 * M - j := by dsimp only [r]; omega
      rw [h1, h2, mul_comm]
    · have h1 : M - r = 2 * M - j := by dsimp only [r]; omega
      have h2 : M + r = j := by dsimp only [r]; omega
      rw [h1, h2]
  have hbase := Pmat_coeff_Qprod M j hj
  rw [mul_assoc, hpair] at hbase
  have hne : Qprod (M - r) * Qprod (M + r) ≠ 0 :=
    mul_ne_zero (Qprod_ne_zero _) (Qprod_ne_zero _)
  apply mul_left_cancel₀ hne
  have hQM := Qprod_split (a := M - r) (b := M) (by omega)
  have hQ2M := Qprod_split (a := M + r) (b := 2 * M) (by omega)
  calc Qprod (M - r) * Qprod (M + r) * (Qprod M * (Pmat M).coeff j)
      = Qprod M * ((Pmat M).coeff j * (Qprod (M - r) * Qprod (M + r))) := by ring
    _ = Qprod M * (qVar ^ (r ^ 2) * Qprod (2 * M)) := by rw [hbase]
    _ = (Qprod (M - r) * ∏ i ∈ Finset.Icc (M - r + 1) M, (1 - qVar ^ (2 * i))) *
          (qVar ^ (r ^ 2) *
            (Qprod (M + r) * ∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - qVar ^ (2 * i)))) := by
        rw [hQM, hQ2M]
    _ = _ := by ring

-- Formal specialization of finite JTP to PowerSeries ℚ

private noncomputable def evalPow (a : ℕ) : QPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries ℚ)) (Xq ^ a)

private lemma evalPow_qVar (a : ℕ) : evalPow a qVar = Xq ^ a := by
  simp [evalPow, qVar]

private lemma evalPow_one_sub (a d : ℕ) :
    evalPow a (1 - qVar ^ d) = 1 - Xq ^ (a * d) := by
  rw [map_sub, map_one, map_pow, evalPow_qVar, ← pow_mul]

private noncomputable def jtpProd (a b M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 M,
    ((1 - Xq ^ (2 * a * m)) *
      (1 + Xq ^ (2 * a * m - a - b)) *
      (1 + Xq ^ (2 * a * m - a + b)))

private lemma jtp_coeff {a b N M d : ℕ} (hb : 0 < b) (hba : b < a)
    (hM : 2 * N + 2 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (jtpProd a b M) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if (a : ℤ) * k ^ 2 + (b : ℤ) * k = (d : ℤ) then (1 : ℚ) else 0 := by
  let φ : Polynomial QPoly →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom (evalPow a) (Xq ^ b)
  have hX : φ ZVar = Xq ^ b := Polynomial.eval₂_X _ _
  have hLHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      Xq ^ (M * b) * jtpProd a b M := by
    rw [map_mul, show φ (Polynomial.C (Qprod M)) = evalPow a (Qprod M) from Polynomial.eval₂_C _ _]
    unfold Qprod Pmat PmatA PmatB jtpProd
    rw [map_prod, map_mul, map_prod, map_prod]
    have hA : (∏ m ∈ Finset.Icc 1 M, φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
        Xq ^ (M * b) *
          ∏ m ∈ Finset.Icc 1 M, (1 + Xq ^ (2 * a * m - a - b)) := by
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) =
            Xq ^ b *
              (1 + Xq ^ (2 * a * m - a - b)) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        rw [map_add, hX,
          show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
            Polynomial.eval₂_C _ _,
          map_pow, evalPow_qVar, ← pow_mul, mul_add, mul_one, ← pow_add]
        have hexp : b + (2 * a * m - a - b) = a * (2 * m - 1) := by
          have : 2 * a * m ≥ a + b := by nlinarith
          have : a * (2 * m - 1) = 2 * a * m - a := by
            rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
          omega
        rw [hexp]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        ← pow_mul]
      have hcard : M + 1 - 1 = M := by omega
      rw [hcard, mul_comm b M]
    have hB : (∏ m ∈ Finset.Icc 1 M, φ (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar)) =
        ∏ m ∈ Finset.Icc 1 M, (1 + Xq ^ (2 * a * m - a + b)) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [map_add, map_one, map_mul, hX,
        show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
          Polynomial.eval₂_C _ _,
        map_pow, evalPow_qVar, ← pow_mul, ← pow_add]
      have hexp : a * (2 * m - 1) = 2 * a * m - a := by
        rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
      rw [hexp]
    have hQ : (∏ i ∈ Finset.Icc 1 M, evalPow a (1 - qVar ^ (2 * i))) =
        ∏ m ∈ Finset.Icc 1 M, (1 - Xq ^ (2 * a * m)) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [evalPow_one_sub]
      congr 2; ring
    rw [hA, hB, hQ]
    simp only [Finset.prod_mul_distrib]
    ring
  have hRHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        evalPow a (Qprod M * (Pmat M).coeff j) * Xq ^ (j * b) := by
    have hdeg : (Polynomial.C (Qprod M) * Pmat M).natDegree ≤ 2 * M :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (Pmat_deg_and_top M).1
    have hsum := Polynomial.as_sum_range' (Polynomial.C (Qprod M) * Pmat M) (2 * M + 1) (by omega)
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      show φ (Polynomial.C ((Polynomial.C (Qprod M) * Pmat M).coeff j)) =
        evalPow a ((Polynomial.C (Qprod M) * Pmat M).coeff j) from Polynomial.eval₂_C _ _,
      show φ Polynomial.X = Xq ^ b from hX,
      Polynomial.coeff_C_mul, ← pow_mul, mul_comm b j]
  have hcoeff := congrArg (PowerSeries.coeff (M * b + d)) (hLHS.symm.trans hRHS)
  rw [PowerSeries.coeff_X_pow_mul'] at hcoeff
  have hle0 : M * b ≤ M * b + d := by omega
  rw [if_pos hle0, Nat.add_sub_cancel_left] at hcoeff
  rw [hcoeff, map_sum]
  have hterm_val : ∀ j ∈ Finset.range (2 * M + 1),
      PowerSeries.coeff (M * b + d)
        (evalPow a (Qprod M * (Pmat M).coeff j) * Xq ^ (j * b)) =
      if (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) = (d : ℤ)
      then 1 else 0 := by
    intro j hj
    have hjle : j ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set r := ((j : ℤ) - (M : ℤ)).natAbs
    have hrM : r ≤ M := by dsimp only [r]; omega
    rw [Qprod_mul_Pmat_coeff M j hjle]
    simp only [map_mul, map_pow, evalPow_qVar, ← pow_mul, map_prod, evalPow_one_sub]
    set P1 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M - r + 1) M, (1 - Xq ^ (a * (2 * i)))
    set P2 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - Xq ^ (a * (2 * i)))
    have hrew : Xq ^ (a * r ^ 2) * P1 * P2 *
        Xq ^ (j * b) =
        Xq ^ (a * r ^ 2 + j * b) * (P1 * P2) := by
      rw [pow_add]; ring
    rw [hrew, PowerSeries.coeff_X_pow_mul']
    have hquad_eq : ((a * r ^ 2 + j * b : ℕ) : ℤ) =
        (M * b : ℕ) + ((a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ))) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      push_cast
      rw [hsq]
      ring
    have hquad_ge : (r : ℤ) ≤ (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      have habs : -((r : ℤ)) ≤ (j : ℤ) - (M : ℤ) := neg_le_of_abs_le (by simp [r])
      rw [← hsq]
      have h1 : (b : ℤ) * (-(r : ℤ)) ≤ (b : ℤ) * ((j : ℤ) - (M : ℤ)) :=
        mul_le_mul_of_nonneg_left habs (by omega)
      have hab : (b : ℤ) + 1 ≤ (a : ℤ) := by omega
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := by omega
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0] at h1 ⊢
        simp at h1 ⊢
        linarith
      · have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
        have h2 : ((b : ℤ) + 1) * (r : ℤ) ^ 2 ≤ (a : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        have h3 : (r : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
        have h4 : (b : ℤ) * (r : ℤ) ≤ (b : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hb0
        linarith
    by_cases hrN : r ≤ N
    · have hP1 : AgreeUpTo d P1 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        have ha2 : 2 ≤ a := by omega
        nlinarith
      have hP2 : AgreeUpTo d P2 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        have ha2 : 2 ≤ a := by omega
        nlinarith
      have hP12 : AgreeUpTo d (P1 * P2) 1 := by
        have h := agree_mul_right P2 hP1
        rw [one_mul] at h
        exact agree_trans h hP2
      split_ifs with hle hEq
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hz : M * b + d - (a * r ^ 2 + j * b) = 0 := by omega
        simp [hz]
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hnz : M * b + d - (a * r ^ 2 + j * b) ≠ 0 := by omega
        simp [hnz]
      · exfalso; omega
      · rfl
    · have hgt : M * b + d < a * r ^ 2 + j * b := by omega
      have hnotle : ¬ (a * r ^ 2 + j * b ≤ M * b + d) := by omega
      have hneq : (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) ≠ (d : ℤ) := by
        omega
      rw [if_neg hnotle, if_neg hneq]
  rw [Finset.sum_congr rfl hterm_val]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - (M : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ heq; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rfl

-- Part 4: Combine JTP (2,1), JTP (4,3), and mod-16 product cancellation

private def S16pred (i : ℕ) : Prop :=
  i % 16 ∈ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)

private instance : DecidablePred S16pred := fun _ => inferInstanceAs (Decidable (_ ∈ _))

private noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ)

private noncomputable def Bodd : PowerSeries ℚ :=
  PowerSeries.mk fun n => -b (4 * n + 3)

private noncomputable def Gser : PowerSeries ℚ :=
  PowerSeries.mk fun m => (a035457 m : ℚ)

private noncomputable def E2prod (L : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 L, (1 - Xq ^ (2 * m))

private noncomputable def FoddProd (L : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 L,
    ((1 + Xq ^ (4 * m - 3)) *
      (1 + Xq ^ (4 * m - 1)))

private lemma coeff_eval_neg_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, (1 + Xq ^ (2 * f i + 1))) =
      (-1 : ℚ) ^ k *
        PowerSeries.coeff k (∏ i ∈ s, (1 - Xq ^ (2 * f i + 1))) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => PowerSeries.coeff x (1 + Xq ^ (2 * f a + 1)) *
          PowerSeries.coeff y (∏ i ∈ t, (1 + Xq ^ (2 * f i + 1)))),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => PowerSeries.coeff x (1 - Xq ^ (2 * f a + 1)) *
          PowerSeries.coeff y (∏ i ∈ t, (1 - Xq ^ (2 * f i + 1)))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [ih (k - u)]
    have h1 : PowerSeries.coeff u (1 + Xq ^ (2 * f a + 1)) =
        (-1 : ℚ) ^ u *
          PowerSeries.coeff u (1 - Xq ^ (2 * f a + 1)) := by
      rw [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      by_cases h0 : u = 0
      · subst h0; simp
      · by_cases hd : u = 2 * f a + 1
        · subst hd
          have hne : 2 * f a + 1 ≠ 0 := by omega
          rw [if_neg hne, if_pos rfl, zero_add, zero_sub, pow_succ, pow_mul]
          norm_num
        · simp [h0, hd]
    have hsum : (-1 : ℚ) ^ k = (-1 : ℚ) ^ u * (-1 : ℚ) ^ (k - u) := by
      rw [← pow_add, Nat.add_sub_of_le hu']
    rw [h1, hsum]
    ring

private lemma coeff_subst_sq_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (∏ i ∈ s, (1 - Xq ^ (2 * f i))) =
      PowerSeries.coeff n (∏ i ∈ s, (1 - Xq ^ f i)) := by
  classical
  have hboth : ∀ m : ℕ,
      PowerSeries.coeff m (∏ i ∈ s, (1 - Xq ^ (2 * f i))) =
        if m % 2 = 0 then PowerSeries.coeff (m / 2) (∏ i ∈ s, (1 - Xq ^ f i))
        else 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro m
      simp only [Finset.prod_empty, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm; simp
      · by_cases hev : m % 2 = 0
        · have h2 : m / 2 ≠ 0 := by omega
          simp [hm, hev, h2]
        · simp [hm, hev]
    | insert a t ha ih =>
      intro m
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ih m]
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
        by_cases hle : 2 * f a ≤ m
        · have hle' : f a ≤ m / 2 := by omega
          have hev' : (m - 2 * f a) % 2 = 0 := by omega
          have hdiv : (m - 2 * f a) / 2 = m / 2 - f a := by omega
          rw [if_pos hle, if_pos hle', ih (m - 2 * f a), if_pos hev', hdiv]
        · have hle' : ¬ (f a ≤ m / 2) := by omega
          rw [if_neg hle, if_neg hle']
      · simp only [hev, ↓reduceIte]
        by_cases hle : 2 * f a ≤ m
        · have hev' : ¬ ((m - 2 * f a) % 2 = 0) := by omega
          rw [if_pos hle, ih (m - 2 * f a), if_neg hev', sub_zero]
        · rw [if_neg hle, sub_zero]
  simpa using hboth (2 * n)

private lemma prod_range_two_mul_eq_FoddProd (L : ℕ) :
    (∏ k ∈ Finset.range (2 * L), (1 + Xq ^ (2 * k + 1))) =
      FoddProd L := by
  unfold FoddProd
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : 2 * (L + 1) = 2 * L + 2 := by omega
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have hset : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
    have he1 : 2 * (2 * L) + 1 = 4 * (L + 1) - 3 := by omega
    have he2 : 2 * (2 * L + 1) + 1 = 4 * (L + 1) - 1 := by omega
    rw [he1, he2]
    ring

private lemma neg_b_eq_coeff_FoddProd {N L n : ℕ} (hn : n ≤ N) (hL : N + 1 ≤ L) :
    -b (4 * n + 3) = PowerSeries.coeff (2 * n + 1) (FoddProd L) := by
  have hG0 : PowerSeries.coeff 0 Gser = 1 := by
    rw [Gser, PowerSeries.coeff_mk]
    have h0 : a035457 0 = 1 := by
      unfold a035457
      rw [restricted_eq_partCount (· % 4 = 2) 0 0 le_rfl]
      have : (Finset.Icc 1 0).filter (· % 4 = 2) = ∅ := by simp
      rw [this, partCount_empty]; simp
    exact_mod_cast h0
  have hGc : PowerSeries.constantCoeff Gser = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hG0]
  have hinv_mul : Gser * Gser⁻¹ = 1 := PowerSeries.mul_inv_cancel Gser (by rw [hGc]; norm_num)
  set S4 := (Finset.Icc 1 (4 * N + 2)).filter (· % 4 = 2)
  have hGprod : AgreeUpTo (4 * N + 2)
      ((∏ i ∈ S4, (1 - Xq ^ i)) * Gser) 1 :=
    agree_prod_restricted (· % 4 = 2) (4 * N + 2)
  have hGinv_eq : AgreeUpTo (4 * N + 2) Gser⁻¹
      (∏ i ∈ S4, (1 - Xq ^ i)) := by
    apply agree_cancel_unit hG0
    rw [hinv_mul, mul_comm Gser]
    exact agree_symm hGprod
  have hS4_bij : (∏ i ∈ S4, (1 - Xq ^ i)) =
      ∏ k ∈ Finset.range (N + 1), (1 - Xq ^ (4 * k + 2)) := by
    refine Finset.prod_bij (fun i _ => i / 4) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S4, Finset.mem_filter, Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [S4, Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      refine ⟨4 * k + 2, ?_, by omega⟩
      simp only [S4, Finset.mem_filter, Finset.mem_Icc]; omega
    · intro i hi
      simp only [S4, Finset.mem_filter, Finset.mem_Icc] at hi
      congr 2; omega
  have hext : AgreeUpTo (4 * N + 2)
      (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (4 * k + 2)))
      (∏ k ∈ Finset.range (N + 1), (1 - Xq ^ (4 * k + 2))) := by
    have hsplit : Finset.range (2 * L) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (2 * L) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (2 * L)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hhigh := agree_prod_one_sub_high (N := 4 * N + 2) (Finset.Ico (N + 1) (2 * L))
      (fun k => 4 * k + 2) (fun k hk => by
        have := (Finset.mem_Ico.mp hk).1; omega)
    have hmul := agree_mul_left
      (∏ k ∈ Finset.range (N + 1), (1 - Xq ^ (4 * k + 2))) hhigh
    rwa [mul_one] at hmul
  have hb_eq : b (4 * n + 3) =
      PowerSeries.coeff (4 * n + 2)
        (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (4 * k + 2))) := by
    unfold b
    have hsub : 4 * n + 3 - 1 = 4 * n + 2 := by omega
    rw [hsub]
    exact (agree_trans hGinv_eq (by rw [hS4_bij]; exact agree_symm hext)) (4 * n + 2) (by omega)
  have hsq : PowerSeries.coeff (4 * n + 2)
      (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (4 * k + 2))) =
      PowerSeries.coeff (2 * n + 1)
        (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (2 * k + 1))) := by
    have h1 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
    have h2 : (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (4 * k + 2))) =
        ∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (2 * (2 * k + 1))) := by
      refine Finset.prod_congr rfl fun k _ => by congr 2; omega
    rw [h1, h2, coeff_subst_sq_prod]
  have hneg : PowerSeries.coeff (2 * n + 1)
      (∏ k ∈ Finset.range (2 * L), (1 + Xq ^ (2 * k + 1))) =
      -PowerSeries.coeff (2 * n + 1)
        (∏ k ∈ Finset.range (2 * L), (1 - Xq ^ (2 * k + 1))) := by
    rw [coeff_eval_neg_prod (Finset.range (2 * L)) (fun k => k) (2 * n + 1)]
    rw [pow_succ, pow_mul]
    norm_num
  rw [hb_eq, hsq, ← prod_range_two_mul_eq_FoddProd L, hneg]

private lemma coeff_E2_mul_Bodd {N K n : ℕ} (hK : N + 2 ≤ K) (hn : n ≤ N) :
    PowerSeries.coeff n (E2prod (8 * K) * Bodd) =
      PowerSeries.coeff n (jtpProd 4 3 (2 * K)) := by
  have hM1 : 2 * (2 * N + 1) + 2 ≤ 8 * K := by omega
  have hM2 : 2 * N + 2 ≤ 2 * K := by omega
  have hjtp1 := jtp_coeff (a := 2) (b := 1) (N := 2 * N + 1) (M := 8 * K) (d := 2 * n + 1)
    (by omega) (by omega) hM1 (by omega)
  have hjtp2 := jtp_coeff (a := 4) (b := 3) (N := N) (M := 2 * K) (d := n)
    (by omega) (by omega) hM2 hn
  have hprod1 : jtpProd 2 1 (8 * K) =
      (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) *
        FoddProd (8 * K) := by
    unfold jtpProd FoddProd
    simp only [Finset.prod_mul_distrib]
    have h1 : (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (2 * 2 * m))) =
        ∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m)) := by
      refine Finset.prod_congr rfl fun m _ => by congr 2
    have h2 : (∏ m ∈ Finset.Icc 1 (8 * K), (1 + Xq ^ (2 * 2 * m - 2 - 1))) =
        ∏ m ∈ Finset.Icc 1 (8 * K), (1 + Xq ^ (4 * m - 3)) := by
      refine Finset.prod_congr rfl fun m _ => by congr 2
    have h3 : (∏ m ∈ Finset.Icc 1 (8 * K), (1 + Xq ^ (2 * 2 * m - 2 + 1))) =
        ∏ m ∈ Finset.Icc 1 (8 * K), (1 + Xq ^ (4 * m - 1)) := by
      refine Finset.prod_congr rfl fun m hm => by
        have hm1 := (Finset.mem_Icc.mp hm).1; congr 2; omega
    rw [h1, h2, h3]; ring
  have hLHS_eq : PowerSeries.coeff (2 * n + 1) (jtpProd 2 1 (8 * K)) =
      PowerSeries.coeff n (E2prod (8 * K) * Bodd) := by
    rw [hprod1, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hE2_even : ∀ t : ℕ,
        PowerSeries.coeff t
          (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) =
        if t % 2 = 0 then PowerSeries.coeff (t / 2) (E2prod (8 * K)) else 0 := by
      intro t
      have h4 : (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) =
          ∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (2 * (2 * m))) := by
        refine Finset.prod_congr rfl fun m _ => by congr 2; omega
      rw [h4]
      by_cases hev : t % 2 = 0
      · rw [if_pos hev]
        have ht : t = 2 * (t / 2) := by omega
        conv_lhs => rw [ht]
        exact coeff_subst_sq_prod (Finset.Icc 1 (8 * K)) (fun m => 2 * m) (t / 2)
      · rw [if_neg hev]
        have hodd_zero : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ, ∀ u : ℕ, u % 2 = 1 →
            PowerSeries.coeff u (∏ i ∈ s, (1 - Xq ^ (2 * f i))) = 0 := by
          intro s f
          induction s using Finset.induction_on with
          | empty =>
            intro u hu
            rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (by omega)]
          | insert a t ha ih =>
            intro u hu
            rw [Finset.prod_insert ha, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
              ih u hu]
            split_ifs with hle
            · rw [ih (u - 2 * f a) (by omega), sub_zero]
            · simp
        exact hodd_zero _ _ t (by omega)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i _ * PowerSeries.coeff j (FoddProd (8 * K))),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (E2prod (8 * K)) * PowerSeries.coeff j Bodd)]
    have hsum_even :
        (∑ i ∈ Finset.range (2 * n + 2),
          PowerSeries.coeff i
            (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) *
          PowerSeries.coeff (2 * n + 1 - i) (FoddProd (8 * K))) =
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (E2prod (8 * K)) * PowerSeries.coeff (n - j) Bodd := by
      have hfilt : (∑ i ∈ Finset.range (2 * n + 2),
          PowerSeries.coeff i
            (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) *
          PowerSeries.coeff (2 * n + 1 - i) (FoddProd (8 * K))) =
          ∑ i ∈ (Finset.range (2 * n + 2)).filter (fun i => i % 2 = 0),
            PowerSeries.coeff i
              (∏ m ∈ Finset.Icc 1 (8 * K), (1 - Xq ^ (4 * m))) *
            PowerSeries.coeff (2 * n + 1 - i) (FoddProd (8 * K)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
        simp only [Finset.mem_filter] at hni
        have hodd : i % 2 ≠ 0 := fun h => hni ⟨hi, h⟩
        rw [hE2_even i, if_neg hodd, zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨2 * j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [hE2_even i, if_pos hi.2]
        congr 1
        have hidx : 2 * n + 1 - i = 2 * (n - i / 2) + 1 := by omega
        rw [hidx, Bodd, PowerSeries.coeff_mk]
        exact (neg_b_eq_coeff_FoddProd (N := N) (L := 8 * K) (by omega) (by omega)).symm
    exact hsum_even
  rw [← hLHS_eq, hjtp1, hjtp2]
  have hsum_eq :
      (∑ k ∈ Finset.Icc (-((8 * K : ℕ) : ℤ)) ((8 * K : ℕ) : ℤ),
        if (2 : ℤ) * k ^ 2 + (1 : ℤ) * k = ((2 * n + 1 : ℕ) : ℤ) then (1 : ℚ) else 0) =
      ∑ r ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
        if (4 : ℤ) * r ^ 2 + (3 : ℤ) * r = (n : ℤ) then (1 : ℚ) else 0 := by
    have hLfilt :
        (∑ k ∈ Finset.Icc (-((8 * K : ℕ) : ℤ)) ((8 * K : ℕ) : ℤ),
          if (2 : ℤ) * k ^ 2 + (1 : ℤ) * k = ((2 * n + 1 : ℕ) : ℤ) then (1 : ℚ) else 0) =
        ∑ k ∈ (Finset.Icc (-((8 * K : ℕ) : ℤ)) ((8 * K : ℕ) : ℤ)).filter
            (fun k => (2 : ℤ) * k ^ 2 + (1 : ℤ) * k = ((2 * n + 1 : ℕ) : ℤ)), (1 : ℚ) := by
      rw [Finset.sum_filter]
    have hRfilt :
        (∑ r ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          if (4 : ℤ) * r ^ 2 + (3 : ℤ) * r = (n : ℤ) then (1 : ℚ) else 0) =
        ∑ r ∈ (Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ)).filter
            (fun r => (4 : ℤ) * r ^ 2 + (3 : ℤ) * r = (n : ℤ)), (1 : ℚ) := by
      rw [Finset.sum_filter]
    rw [hLfilt, hRfilt]
    refine Finset.sum_bij (fun k _ => -(k + 1) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hodd : k % 2 = 1 := by omega
      have hkr : k = -(2 * (-(k + 1) / 2) + 1) := by omega
      set r := -(k + 1) / 2
      have hq : (4 : ℤ) * r ^ 2 + 3 * r = (n : ℤ) := by
        have h2 : (2 : ℤ) * k ^ 2 + (1 : ℤ) * k = 2 * ((4 : ℤ) * r ^ 2 + 3 * r) + 1 := by
          rw [hkr]; ring
        omega
      have hnK : (n : ℤ) ≤ ((2 * K : ℕ) : ℤ) := by omega
      have hK4 : (4 : ℤ) ≤ ((2 * K : ℕ) : ℤ) := by omega
      refine ⟨⟨by nlinarith, by nlinarith⟩, hq⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter] at hk1 hk2
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      refine ⟨-(2 * r + 1), ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      linear_combination 2 * hr.2
    · intro _ _; rfl
  exact hsum_eq

private lemma agree_PS_mul_jtp43 (N K : ℕ) (hK : N + 2 ≤ K) :
    AgreeUpTo N
      ((∏ i ∈ (Finset.Icc 1 (16 * K)).filter S16pred,
          (1 - Xq ^ i)) *
        jtpProd 4 3 (2 * K))
      (E2prod (8 * K)) := by
  set S16 := (Finset.Icc 1 (16 * K)).filter S16pred
  set A1 := (Finset.Icc 1 (2 * K)).image (fun m => 8 * m - 7)
  set A7 := (Finset.Icc 1 (2 * K)).image (fun m => 8 * m - 1)
  set AE := (Finset.Icc 1 (16 * K)).filter (fun i => i % 16 ∈ ({4, 6, 10, 12} : Finset ℕ))
  have hdisj17 : Disjoint A1 A7 := by
    rw [Finset.disjoint_left]; intro x hx1 hx7
    obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp hx7
    simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hdisj1E : Disjoint (A1 ∪ A7) AE := by
    rw [Finset.disjoint_left]; intro x hx17 hxE
    simp only [AE, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hxE
    rcases Finset.mem_union.mp hx17 with hx1 | hx7
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx1
      simp only [Finset.mem_Icc] at hm; omega
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx7
      simp only [Finset.mem_Icc] at hm; omega
  have hS16_eq : S16 = (A1 ∪ A7) ∪ AE := by
    ext x
    simp only [S16, S16pred, A1, A7, AE, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmod⟩
      rcases hmod with h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl ⟨x / 8 + 1, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · exact Or.inl (Or.inr ⟨x / 8 + 1, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl (Or.inl ⟨x / 8 + 1, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · exact Or.inl (Or.inr ⟨x / 8 + 1, ⟨by omega, by omega⟩, by omega⟩)
    · rintro ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨⟨hx1, hx2⟩, hmod⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
      · exact ⟨⟨hx1, hx2⟩, by omega⟩
  have hA1_prod : (∏ i ∈ A1, (1 - Xq ^ i)) =
      ∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 7)) := by
    rw [Finset.prod_image]
    intro m1 hm1 m2 hm2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
  have hA7_prod : (∏ i ∈ A7, (1 - Xq ^ i)) =
      ∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 1)) := by
    rw [Finset.prod_image]
    intro m1 hm1 m2 hm2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
  have hpair1 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 7))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 7))) =
      ∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 14)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hsq : (Xq ^ (8 * m - 7)) ^ 2 =
        Xq ^ (16 * m - 14) := by
      rw [← pow_mul]; congr 1; omega
    linear_combination -hsq
  have hpair7 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 1))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 1))) =
      ∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hsq : (Xq ^ (8 * m - 1)) ^ 2 =
        Xq ^ (16 * m - 2) := by
      rw [← pow_mul]; congr 1; omega
    linear_combination -hsq
  have hjtp_rew : jtpProd 4 3 (2 * K) =
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 7))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 1))) := by
    unfold jtpProd
    simp only [Finset.prod_mul_distrib]
    have h1 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (2 * 4 * m))) =
        ∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m)) := by
      refine Finset.prod_congr rfl fun m _ => by congr 2
    have h2 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (2 * 4 * m - 4 - 3))) =
        ∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 7)) := by
      refine Finset.prod_congr rfl fun m _ => by congr 2
    have h3 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (2 * 4 * m - 4 + 3))) =
        ∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 1)) := by
      refine Finset.prod_congr rfl fun m hm => by
        have hm1 := (Finset.mem_Icc.mp hm).1; congr 2; omega
    rw [h1, h2, h3]
  have hprod_eq :
      (∏ i ∈ S16, (1 - Xq ^ i)) * jtpProd 4 3 (2 * K) =
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 14))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
      (∏ i ∈ AE, (1 - Xq ^ i)) := by
    rw [hS16_eq, Finset.prod_union hdisj1E, Finset.prod_union hdisj17, hA1_prod, hA7_prod, hjtp_rew]
    calc (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 7))) *
          (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 1))) *
          (∏ i ∈ AE, (1 - Xq ^ i)) *
          ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
           (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 7))) *
           (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 1))))
        = ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 7))) *
            (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 7)))) *
          ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m - 1))) *
            (∏ m ∈ Finset.Icc 1 (2 * K), (1 + Xq ^ (8 * m - 1)))) *
          (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
          (∏ i ∈ AE, (1 - Xq ^ i)) := by ring
      _ = _ := by rw [hpair1, hpair7]
  -- Split Icc 1 (2*K) into Icc 1 K (low) and Icc (K+1) (2*K) (high, degrees > 16*K > N)
  have hsplitK : Finset.Icc 1 (2 * K) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjK : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hlow1 : AgreeUpTo N
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 14)))
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) := by
    rw [hsplitK, Finset.prod_union hdisjK]
    have hh := agree_prod_one_sub_high (N := N) (Finset.Icc (K + 1) (2 * K)) (fun m => 16 * m - 14)
      (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega)
    have hmul := agree_mul_left
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) hh
    rwa [mul_one] at hmul
  have hlow7 : AgreeUpTo N
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2)))
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 2))) := by
    rw [hsplitK, Finset.prod_union hdisjK]
    have hh := agree_prod_one_sub_high (N := N) (Finset.Icc (K + 1) (2 * K)) (fun m => 16 * m - 2)
      (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega)
    have hmul := agree_mul_left
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 2))) hh
    rwa [mul_one] at hmul
  -- Combine the four disjoint sets of even numbers in [1, 16*K]
  have hE2_eq :
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) *
      (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 2))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
      (∏ i ∈ AE, (1 - Xq ^ i)) =
      E2prod (8 * K) := by
    set B2 := (Finset.Icc 1 K).image (fun m => 16 * m - 14)
    set B14 := (Finset.Icc 1 K).image (fun m => 16 * m - 2)
    set B8 := (Finset.Icc 1 (2 * K)).image (fun m => 8 * m)
    set EV := (Finset.Icc 1 (8 * K)).image (fun m => 2 * m)
    have hB2 : (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) =
        ∏ i ∈ B2, (1 - Xq ^ i) := by
      rw [Finset.prod_image]; intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
    have hB14 : (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 2))) =
        ∏ i ∈ B14, (1 - Xq ^ i) := by
      rw [Finset.prod_image]; intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
    have hB8 : (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) =
        ∏ i ∈ B8, (1 - Xq ^ i) := by
      rw [Finset.prod_image]; intro m1 _ m2 _ heq; dsimp only at heq; omega
    have hEV : E2prod (8 * K) = ∏ i ∈ EV, (1 - Xq ^ i) := by
      unfold E2prod
      rw [Finset.prod_image]; intro m1 _ m2 _ heq; dsimp only at heq; omega
    have hd1 : Disjoint B2 B14 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp hx2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    have hd2 : Disjoint (B2 ∪ B14) B8 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hx2
      rcases Finset.mem_union.mp hx1 with h | h <;>
        (obtain ⟨m1, hm1, heq⟩ := Finset.mem_image.mp h; simp only [Finset.mem_Icc] at hm1 hm2; omega)
    have hd3 : Disjoint ((B2 ∪ B14) ∪ B8) AE := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [AE, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases Finset.mem_union.mp hx1 with h12 | h8
      · rcases Finset.mem_union.mp h12 with h | h <;>
          (obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h; simp only [Finset.mem_Icc] at hm; omega)
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h8; simp only [Finset.mem_Icc] at hm; omega
    have hunion : ((B2 ∪ B14) ∪ B8) ∪ AE = EV := by
      ext x
      simp only [B2, B14, B8, AE, EV, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨⟨hx1, hx2⟩, hmod⟩)
        · exact ⟨8 * m - 7, ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨8 * m - 1, ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨4 * m, ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        have hmod : (2 * m) % 16 ∈ ({0, 2, 4, 6, 8, 10, 12, 14} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
        rcases hmod with h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inr ⟨(2 * m) / 8, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨(2 * m) / 16 + 1, ⟨by omega, by omega⟩, by omega⟩))
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
        · exact Or.inl (Or.inr ⟨(2 * m) / 8, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
        · exact Or.inl (Or.inl (Or.inr ⟨(2 * m) / 16 + 1, ⟨by omega, by omega⟩, by omega⟩))
    rw [hB2, hB14, hB8, hEV, ← Finset.prod_union hd1, ← Finset.prod_union hd2,
      ← Finset.prod_union hd3, hunion]
  rw [hprod_eq, ← hE2_eq]
  have h1 := agree_mul_right
    ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2))) *
      (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
      (∏ i ∈ AE, (1 - Xq ^ i))) hlow1
  have h2 := agree_mul_left
    (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14)))
    (agree_mul_right
      ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
        (∏ i ∈ AE, (1 - Xq ^ i))) hlow7)
  have h1' : AgreeUpTo N
      ((∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 14))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
        (∏ i ∈ AE, (1 - Xq ^ i)))
      ((∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
        (∏ i ∈ AE, (1 - Xq ^ i))) := by
    simpa [mul_assoc] using h1
  have h2' : AgreeUpTo N
      ((∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (16 * m - 2))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
        (∏ i ∈ AE, (1 - Xq ^ i)))
      ((∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 14))) *
        (∏ m ∈ Finset.Icc 1 K, (1 - Xq ^ (16 * m - 2))) *
        (∏ m ∈ Finset.Icc 1 (2 * K), (1 - Xq ^ (8 * m))) *
        (∏ i ∈ AE, (1 - Xq ^ i))) := by
    simpa [mul_assoc] using h2
  exact agree_trans h1' h2'

lemma main_proof : ∀ n : ℕ, (a n : ℚ) = -b (4 * n + 3) := by
  intro N
  set K := N + 2
  set PS := ∏ i ∈ (Finset.Icc 1 (16 * K)).filter S16pred,
    (1 - Xq ^ i)
  have hPS_A : AgreeUpTo N (PS * Aser) 1 :=
    agree_mono (by omega : N ≤ 16 * K) (agree_prod_restricted S16pred (16 * K))
  have hE2_B : AgreeUpTo N (E2prod (8 * K) * Bodd) (jtpProd 4 3 (2 * K)) :=
    fun n hn => coeff_E2_mul_Bodd (K := K) (by omega) hn
  have hPS_R : AgreeUpTo N (PS * jtpProd 4 3 (2 * K)) (E2prod (8 * K)) :=
    agree_PS_mul_jtp43 N K (by omega)
  have hLHS : AgreeUpTo N ((PS * E2prod (8 * K)) * Aser) (E2prod (8 * K)) := by
    have h := agree_mul_left (E2prod (8 * K)) hPS_A
    rw [mul_one] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hRHS : AgreeUpTo N ((PS * E2prod (8 * K)) * Bodd) (E2prod (8 * K)) := by
    have h1 := agree_mul_left PS hE2_B
    rw [← mul_assoc] at h1
    exact agree_trans h1 hPS_R
  have hU0 : PowerSeries.coeff 0 (PS * E2prod (8 * K)) = 1 := by
    have hPS0 : PowerSeries.coeff 0 PS = 1 :=
      coeff_zero_prod_one_sub _ (fun i => i) (fun i hi => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1; omega)
    have hE0 : PowerSeries.coeff 0 (E2prod (8 * K)) = 1 :=
      coeff_zero_prod_one_sub _ (fun m => 2 * m) (fun m hm => by
        have := (Finset.mem_Icc.mp hm).1; omega)
    rw [coeff_zero_mul, hPS0, hE0, one_mul]
  have hAB : AgreeUpTo N Aser Bodd :=
    agree_cancel_unit hU0 (agree_trans hLHS (agree_symm hRHS))
  have hN := hAB N le_rfl
  simpa [Aser, Bodd] using hN

end OMA.P_oeis_a069911

theorem OMA.solution : type_of% @OMA.S_oeis_a069911.main :=
  OMA.P_oeis_a069911.main_proof
