import OMAStatements.S_oeis_a394682
import Mathlib

namespace OCX
open Finset Matrix

/-! ### counting triangular arrays -/
def cnt : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, ν => ∑ μ ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)), cnt m μ

lemma hockey (i j a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Icc a b, ((k + i).choose j : ℤ) = ((b + i + 1).choose (j + 1) : ℤ) - ((a + i).choose (j + 1) : ℤ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, Nat.choose_succ_succ]; push_cast; ring
  | succ b hb ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), ih]
    have : (b + 1 + i + 1).choose (j+1) = (b + 1 + i).choose j + (b + 1 + i).choose (j + 1) := Nat.choose_succ_succ _ _
    rw [this, show b + 1 + i = b + i + 1 by ring]; push_cast; ring

theorem cnt_det (m : ℕ) : ∀ ν : Fin m → ℕ, Monotone ν →
    (cnt m ν : ℤ) = (Matrix.of fun i j : Fin m => ((ν i + i).choose j : ℤ)).det := by
  induction m with
  | zero => intro ν _; simp [cnt]
  | succ m ih =>
    intro ν hν
    have hmono : ∀ μ ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)), Monotone μ := by
      intro μ hμ i j hij
      rcases eq_or_lt_of_le hij with rfl | h
      · exact le_rfl
      · have h1 := (mem_Icc.1 (Fintype.mem_piFinset.1 hμ i)).2
        have h2 := (mem_Icc.1 (Fintype.mem_piFinset.1 hμ j)).1
        refine h1.trans ((hν ?_).trans h2)
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]
        have := Fin.lt_def.1 h; omega
    unfold cnt
    push_cast
    rw [sum_congr rfl fun μ hμ => ih μ (hmono μ hμ)]
    have hsum := (Matrix.detRowAlternating (R := ℤ) (n := Fin m)).toMultilinearMap.map_sum_finset
      (fun (i : Fin m) (k : ℕ) (j : Fin m) => ((k + i).choose j : ℤ)) (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ))
    have e1 : ∑ μ ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)), (Matrix.of fun i j : Fin m => ((μ i + i).choose j : ℤ)).det
        = (Matrix.of fun i j : Fin m => ((ν i.succ + i + 1).choose (j + 1) : ℤ) - ((ν i.castSucc + i).choose (j + 1) : ℤ)).det := by
      refine (Eq.trans ?_ hsum.symm).trans ?_
      · rfl
      · change Matrix.det _ = Matrix.det _
        congr 1
        ext i j
        simp only [Matrix.of_apply, Finset.sum_apply]
        exact hockey i j _ _ (hν (by rw [Fin.le_def]; simp))
    rw [e1]
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := Matrix.of fun i j => ((ν i + i).choose j : ℤ) with hA
    set B : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := Matrix.of fun i j => Fin.cases (A 0 j) (fun i' => A i'.succ j - A i'.castSucc j) i with hB
    have hAB : A.det = B.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_) (fun i j => ?_)
      · simp [hB]
      · simp [hB]
    rw [hAB, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hB0 : B 0 0 = 1 := by simp [hB, hA]
    have hBs : ∀ i : Fin m, B i.succ 0 = 0 := by intro i; simp [hB, hA]
    simp only [hBs, hB0]
    simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1

lemma det_choose (m : ℕ) (l : Fin m → ℕ) :
    (∏ j : Fin m, ((j : ℕ).factorial : ℤ)) * (Matrix.of fun i j : Fin m => ((l i).choose j : ℤ)).det = ∏ i : Fin m, ∏ j ∈ Ioi i, ((l j : ℤ) - l i) := by
  rw [← Matrix.det_vandermonde (fun i => (l i : ℤ)), Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (l i : ℤ)) (fun j => descPochhammer ℤ j)
    (fun j => descPochhammer_natDegree ℤ j) (fun j => monic_descPochhammer ℤ j), ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

/-! ### an abstract bound -/
lemma abs_bound {X : Type*} [DecidableEq X] (r : X → (k : ℕ) → Fin k → ℕ) : ∀ (m : ℕ) (A : Finset X) (ν : Fin m → ℕ),
    (∀ x ∈ A, r x m = ν) →
    (∀ x ∈ A, ∀ k < m, ∀ i : Fin k, r x (k+1) i.castSucc ≤ r x k i ∧ r x k i ≤ r x (k+1) i.succ) →
    (∀ x ∈ A, ∀ y ∈ A, (∀ k ≤ m, r x k = r y k) → x = y) → A.card ≤ cnt m ν := by
  intro m
  induction m with
  | zero =>
    intro A ν _ _ hinj
    rw [cnt, Finset.card_le_one]
    intro x hx y hy
    refine hinj x hx y hy fun k hk => ?_
    have : k = 0 := by omega
    subst this
    ext i; exact i.elim0
  | succ m ih =>
    intro A ν hν hint hinj
    rw [cnt]
    have hmap : ∀ x ∈ A, r x m ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)) := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      have := hint x hx m (by omega) i
      rw [hν x hx] at this
      exact mem_Icc.2 this
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_le_sum fun μ _ => ih _ μ (fun x hx => (mem_filter.1 hx).2) (fun x hx k hk => hint x (mem_filter.1 hx).1 k (by omega)) ?_
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    refine hinj x hx1 y hy1 fun k hk => ?_
    rcases Nat.lt_or_ge k (m+1) with h | h
    · exact hxy k (by omega)
    · have : k = m + 1 := by omega
      subst this
      rw [hν x hx1, hν y hy1]

/-! ### lower sets of the cube -/
section cube
variable (n : ℕ)
abbrev Cube := Fin n × Fin n × Fin n

open Classical in
noncomputable def pp (I : Set (Cube n)) (a b : ℕ) : ℕ :=
  if h : a < n ∧ b < n then ((univ : Finset (Fin n)).filter (fun k => ((⟨a, h.1⟩, ⟨b, h.2⟩, k) : Cube n) ∈ I)).card else 0

lemma pp_le (I : Set (Cube n)) (a b : ℕ) : pp n I a b ≤ n := by
  unfold pp
  split_ifs
  · exact (card_le_univ _).trans (by simp)
  · exact Nat.zero_le _

lemma pp_anti (I : Set (Cube n)) (hI : IsLowerSet I) (a a' b b' : ℕ) (ha : a ≤ a') (hb : b ≤ b') : pp n I a' b' ≤ pp n I a b := by
  classical
  unfold pp
  by_cases h' : a' < n ∧ b' < n
  · have h : a < n ∧ b < n := ⟨by omega, by omega⟩
    rw [dif_pos h', dif_pos h]
    refine card_le_card fun k hk => ?_
    rw [mem_filter] at hk ⊢
    refine ⟨mem_univ _, hI ?_ hk.2⟩
    exact ⟨Fin.le_def.2 ha, Fin.le_def.2 hb, le_rfl⟩
  · rw [dif_neg h']; exact Nat.zero_le _

lemma pp_inj (I J : Set (Cube n)) (hI : IsLowerSet I) (hJ : IsLowerSet J) (h : ∀ a b, a < n → b < n → pp n I a b = pp n J a b) : I = J := by
  classical
  have key : ∀ (I : Set (Cube n)), IsLowerSet I → ∀ (a b k : Fin n), ((a, b, k) : Cube n) ∈ I ↔ (k : ℕ) < pp n I a b := by
    intro I hI a b k
    have hab : (a : ℕ) < n ∧ (b : ℕ) < n := ⟨a.2, b.2⟩
    unfold pp
    rw [dif_pos hab]
    set F := (univ : Finset (Fin n)).filter (fun k => ((a, b, k) : Cube n) ∈ I) with hF
    change _ ↔ (k : ℕ) < F.card
    constructor
    · intro hk
      have : Finset.Iic k ⊆ F := by
        intro x hx
        rw [Finset.mem_Iic] at hx
        exact mem_filter.2 ⟨mem_univ _, hI (Prod.mk_le_mk.2 ⟨le_rfl, Prod.mk_le_mk.2 ⟨le_rfl, hx⟩⟩) hk⟩
      have := card_le_card this
      rw [Fin.card_Iic] at this; omega
    · intro hk
      by_contra hnot
      have : F ⊆ Finset.Iio k := by
        intro x hx
        rw [Finset.mem_Iio]
        by_contra hx2
        rw [not_lt] at hx2
        exact hnot (hI (Prod.mk_le_mk.2 ⟨le_rfl, Prod.mk_le_mk.2 ⟨le_rfl, hx2⟩⟩) (mem_filter.1 hx).2)
      have := card_le_card this
      rw [Fin.card_Iio] at this; omega
  ext ⟨a, b, k⟩
  rw [key I hI, key J hJ, h a b a.2 b.2]

noncomputable def row (I : Set (Cube n)) (k : ℕ) (i : Fin k) : ℕ :=
  if n ≤ (i : ℕ) then n else if n + (i : ℕ) < k then 0 else pp n I (n - 1 - i) (k - 1 - i)

def top (i : Fin (2 * n)) : ℕ := if n ≤ (i : ℕ) then n else 0

lemma row_top (I : Set (Cube n)) : row n I (2 * n) = top n := by
  ext i
  unfold row top
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

lemma row_inter (I : Set (Cube n)) (hI : IsLowerSet I) (k : ℕ) (i : Fin k) :
    row n I (k+1) i.castSucc ≤ row n I k i ∧ row n I k i ≤ row n I (k+1) i.succ := by
  have hi := i.2
  unfold row
  simp only [Fin.val_castSucc, Fin.val_succ]
  constructor
  · split_ifs with h1 h2 h3 h4
    · exact le_rfl
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact pp_anti n I hI _ _ _ _ (by omega) (by omega)
  · split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first | exact le_rfl | exact Nat.zero_le _ | omega | exact pp_le n I _ _ | exact pp_anti n I hI _ _ _ _ (by omega) (by omega)

lemma lower_count : Nat.card {I : Set (Cube n) // IsLowerSet I} ≤ cnt (2 * n) (top n) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine abs_bound (fun (x : {I : Set (Cube n) // IsLowerSet I}) k => row n x.1 k) (2 * n) univ (top n)
    (fun x _ => row_top n x.1) (fun x _ k _ i => row_inter n x.1 x.2 k i) ?_
  intro x _ y _ hxy
  apply Subtype.ext
  refine pp_inj n x.1 y.1 x.2 y.2 fun a b ha hb => ?_
  have h := congrFun (hxy (b + n - a) (by omega)) ⟨n - 1 - a, by omega⟩
  simp only [row] at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  have e1 : n - 1 - (n - 1 - a) = a := by omega
  have e2 : b + n - a - 1 - (n - 1 - a) = b := by omega
  rw [e1, e2] at h
  exact h

lemma convex_count : Nat.card {S : Set (Cube n) // S.OrdConnected} ≤ cnt (2 * n) (top n) ^ 2 := by
  classical
  have h : Nat.card {S : Set (Cube n) // S.OrdConnected} ≤ Nat.card ({I : Set (Cube n) // IsLowerSet I} × {I : Set (Cube n) // IsLowerSet I}) := by
    let f : {S : Set (Cube n) // S.OrdConnected} → {I : Set (Cube n) // IsLowerSet I} × {I : Set (Cube n) // IsLowerSet I} := fun S =>
      (⟨{x | ∃ s ∈ S.1, x ≤ s}, fun x y hyx ⟨s, hs, hxs⟩ => ⟨s, hs, hyx.trans hxs⟩⟩,
       ⟨{x | (∃ s ∈ S.1, x ≤ s) ∧ x ∉ S.1}, fun x y hyx ⟨⟨s, hs, hxs⟩, hx⟩ => ⟨⟨s, hs, hyx.trans hxs⟩, fun hy => hx (S.2.out hy hs ⟨hyx, hxs⟩)⟩⟩)
    refine Nat.card_le_card_of_injective f ?_
    intro S T hST
    have h1 := congrArg (fun z => (z.1.1 : Set (Cube n))) hST
    have h2 := congrArg (fun z => (z.2.1 : Set (Cube n))) hST
    simp only [f] at h1 h2
    apply Subtype.ext
    ext x
    have g1 := Set.ext_iff.1 h1 x
    have g2 := Set.ext_iff.1 h2 x
    simp only [Set.mem_ofPred_eq] at g1 g2
    have k1 : x ∈ S.1 → ∃ s ∈ S.1, x ≤ s := fun h => ⟨x, h, le_rfl⟩
    have k2 : x ∈ T.1 → ∃ s ∈ T.1, x ≤ s := fun h => ⟨x, h, le_rfl⟩
    constructor
    · intro hx
      by_contra hn
      exact (g2.2 ⟨g1.1 (k1 hx), hn⟩).2 hx
    · intro hx
      by_contra hn
      exact (g2.1 ⟨g1.2 (k2 hx), hn⟩).2 hx
  rw [Nat.card_prod] at h
  have := lower_count n
  rw [sq]
  exact h.trans (Nat.mul_le_mul this this)
end cube

/-! ### the product formula -/
lemma prod_fin (m : ℕ) (f : ℕ → ℕ → ℝ) : ∏ i : Fin m, ∏ j ∈ Ioi i, f i j = ∏ j ∈ range m, ∏ i ∈ range j, f i j := by
  rw [prod_sigma', prod_sigma']
  refine prod_bij' (fun x _ => ⟨x.2, x.1⟩) (fun y hy => ⟨⟨y.2, ?_⟩, ⟨y.1, ?_⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rw [mem_sigma, mem_range, mem_range] at hy; omega
  · rw [mem_sigma, mem_range] at hy; exact hy.1
  · rintro ⟨i, j⟩ h
    rw [mem_sigma, mem_Ioi] at h
    rw [mem_sigma, mem_range, mem_range]
    exact ⟨j.2, Fin.lt_def.1 h.2⟩
  · rintro ⟨j, i⟩ h
    rw [mem_sigma, mem_range, mem_range] at h
    rw [mem_sigma, mem_Ioi]
    exact ⟨mem_univ _, Fin.lt_def.2 h.2⟩
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨j, i⟩ _; rfl
  · rintro ⟨i, j⟩ _; rfl

noncomputable def Sf (M : ℕ) : ℝ := ∑ m ∈ range M, Real.log (m.factorial : ℝ)

lemma desc_prod (t : ℕ) : ∏ i ∈ range t, ((t:ℝ) - i) = (t.factorial : ℝ) := by
  have : ∀ i ∈ range t, ((t:ℝ) - i) = ((t - i : ℕ) : ℝ) := fun i hi => by
    rw [Nat.cast_sub (mem_range.1 hi).le]
  rw [prod_congr rfl this, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

lemma desc_prod2 (N n : ℕ) (hn : n ≤ N) : ∏ i ∈ range n, ((N:ℝ) - i) = (N.factorial : ℝ) / ((N - n).factorial : ℝ) := by
  have : ∀ i ∈ range n, ((N:ℝ) - i) = ((N - i : ℕ) : ℝ) := fun i hi => by
    have := mem_range.1 hi
    rw [Nat.cast_sub (by omega)]
  rw [prod_congr rfl this, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
  have h := Nat.factorial_mul_descFactorial hn
  rw [eq_div_iff (by positivity)]
  rw [mul_comm]; exact_mod_cast h

lemma top_mono (n : ℕ) : Monotone (top n) := by
  intro i j hij
  unfold top
  have := Fin.le_def.1 hij
  split_ifs <;> omega

lemma log_cnt (n : ℕ) : Real.log (cnt (2 * n) (top n)) = Sf (3 * n) - 3 * Sf (2 * n) + 3 * Sf n := by
  set v : ℕ → ℕ := fun i => if n ≤ i then n + i else i with hv
  have h1 := cnt_det (2 * n) (top n) (top_mono n)
  have h2 := det_choose (2 * n) (fun i => top n i + i)
  rw [← h1] at h2
  have h3 : (∏ j ∈ range (2 * n), (j.factorial : ℝ)) * (cnt (2 * n) (top n) : ℝ) = ∏ j ∈ range (2 * n), ∏ i ∈ range j, ((v j : ℝ) - v i) := by
    rw [← prod_fin (2 * n) (fun i j => ((v j : ℝ) - v i)), ← Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ))]
    have h4 := congrArg (fun z : ℤ => (z : ℝ)) h2
    push_cast at h4
    rw [h4]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [top, hv]
    split_ifs <;> push_cast <;> ring
  have h5 : ∏ j ∈ range (2 * n), ∏ i ∈ range j, ((v j : ℝ) - v i) = (∏ j ∈ range n, (j.factorial : ℝ)) * ∏ t ∈ range n, ((((2 * n + t).factorial : ℝ) / ((n + t).factorial : ℝ)) * (t.factorial : ℝ)) := by
    rw [two_mul, prod_range_add]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have hjn := mem_range.1 hj
      rw [← desc_prod j]
      refine prod_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      simp only [hv]
      rw [if_neg (by omega), if_neg (by omega)]
    · refine prod_congr rfl fun t ht => ?_
      rw [prod_range_add]
      congr 1
      · have e : n + t = (n + n + t) - n := by omega
        rw [e, ← desc_prod2 (n + n + t) n (by omega)]
        refine prod_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        simp only [hv]
        rw [if_pos (by omega), if_neg (by omega)]
        have e2 : n + (n + n + t - n) = n + n + t := by omega
        rw [e2]
      · rw [← desc_prod t]
        refine prod_congr rfl fun i hi => ?_
        simp only [hv]
        rw [if_pos (by omega), if_pos (by omega)]
        push_cast; ring
  rw [h5] at h3
  have hne : ∀ s : Finset ℕ, ∏ j ∈ s, (j.factorial : ℝ) ≠ 0 := fun s => prod_ne_zero_iff.2 fun j _ => by positivity
  have hne2 : ∏ t ∈ range n, ((((2 * n + t).factorial : ℝ) / ((n + t).factorial : ℝ)) * (t.factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => by positivity
  have hc : (cnt (2 * n) (top n) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact mul_ne_zero (hne _) hne2 h3.symm
  have h6 := congrArg Real.log h3
  rw [Real.log_mul (hne _) hc, Real.log_mul (hne _) hne2, Real.log_prod (fun j _ => by positivity), Real.log_prod (fun j _ => by positivity), Real.log_prod (fun j _ => by positivity)] at h6
  have h7 : ∑ t ∈ range n, Real.log (((((2 * n + t).factorial : ℝ) / ((n + t).factorial : ℝ)) * (t.factorial : ℝ))) = (Sf (3 * n) - Sf (2 * n)) - (Sf (2 * n) - Sf n) + Sf n := by
    have e : ∀ t ∈ range n, Real.log (((((2 * n + t).factorial : ℝ) / ((n + t).factorial : ℝ)) * (t.factorial : ℝ))) = Real.log ((2 * n + t).factorial : ℝ) - Real.log ((n + t).factorial : ℝ) + Real.log (t.factorial : ℝ) := by
      intro t _
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib]
    have e1 : Sf (3 * n) = Sf (2 * n) + ∑ t ∈ range n, Real.log ((2 * n + t).factorial : ℝ) := by
      unfold Sf; rw [show 3 * n = 2 * n + n by ring, sum_range_add]
    have e2 : Sf (2 * n) = Sf n + ∑ t ∈ range n, Real.log ((n + t).factorial : ℝ) := by
      unfold Sf; rw [two_mul, sum_range_add]
    rw [e1, e2]
    unfold Sf; ring
  rw [h7] at h6
  change Sf (2 * n) + _ = Sf n + _ at h6
  linarith

/-! ### asymptotics -/
noncomputable def ph (M : ℕ) : ℝ := (M:ℝ)^2 / 2 * Real.log M - 3/4 * (M:ℝ)^2

lemma dlog (M : ℕ) (hM : 1 ≤ M) : 1 / ((M:ℝ) + 1) ≤ Real.log ((M:ℝ) + 1) - Real.log M ∧ Real.log ((M:ℝ) + 1) - Real.log M ≤ 1 / M := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  rw [← Real.log_div (by positivity) hM0.ne']
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((M:ℝ) + 1) / M by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

lemma fact_bd (M : ℕ) (hM : 1 ≤ M) : (M:ℝ) * Real.log M - M ≤ Real.log (M.factorial : ℝ) ∧ Real.log (M.factorial : ℝ) ≤ (M:ℝ) * Real.log M - M + Real.log M + 1 := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨d1, d2⟩ := dlog M hM
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at d1
    rw [le_div_iff₀ (by positivity)] at d2
    constructor <;> nlinarith [ih.1, ih.2]

lemma ph_step (M : ℕ) (hM : 1 ≤ M) : |ph (M+1) - ph M - ((M:ℝ) * Real.log M - M)| ≤ 1 + Real.log ((M:ℝ) + 1) := by
  have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨d1, d2⟩ := dlog M hM
  set d := Real.log ((M:ℝ) + 1) - Real.log M with hd
  have hl : 0 ≤ Real.log ((M:ℝ) + 1) := Real.log_nonneg (by linarith)
  have e : ph (M+1) - ph M - ((M:ℝ) * Real.log M - M) = (M:ℝ)^2 * d / 2 + M * d + Real.log ((M:ℝ) + 1) / 2 - M / 2 - 3/4 := by
    unfold ph
    rw [hd]; push_cast; ring
  rw [e]
  rw [div_le_iff₀ (by positivity)] at d1
  rw [le_div_iff₀ (by positivity)] at d2
  have hd0 : 0 ≤ d := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

lemma Sf_bd (M : ℕ) : |Sf M - ph M| ≤ M * (2 + 2 * Real.log M) := by
  induction M with
  | zero => simp [Sf, ph]
  | succ M ih =>
    have hs : Sf (M+1) = Sf M + Real.log (M.factorial : ℝ) := by unfold Sf; rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [Sf, ph]; norm_num
    have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h1 := ph_step M hM
    obtain ⟨f1, f2⟩ := fact_bd M hM
    have hl : Real.log M ≤ Real.log ((M:ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have hl0 : 0 ≤ Real.log M := Real.log_nonneg hM0
    rw [hs]
    push_cast
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 ih
    have hmul : (M:ℝ) * Real.log M ≤ M * Real.log ((M:ℝ) + 1) := mul_le_mul_of_nonneg_left hl (by linarith)
    push_cast at a1
    rw [abs_le]
    constructor <;> nlinarith

open Filter Topology in
lemma Sf_lim (c : ℕ) : Tendsto (fun n : ℕ => (Sf (c * n) - ph (c * n)) / (n:ℝ)^2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => (c:ℝ) * ((2 + 2 * Real.log c) * (1 / (n:ℝ)) + 2 * (Real.log n / n))) atTop (𝓝 ((c:ℝ) * ((2 + 2 * Real.log c) * 0 + 2 * 0))) :=
    ((hinv.const_mul _).add (hlog.const_mul _)).const_mul _
  rw [mul_zero, mul_zero, add_zero, mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0:ℝ) < (n:ℝ)^2 by positivity), div_le_iff₀ (by positivity)]
  refine (Sf_bd (c * n)).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hc0 : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [Real.log_mul hc0 hn0.ne']
  refine le_of_eq ?_
  field_simp
  ring

open Filter Topology in
lemma cnt_lim : Tendsto (fun n : ℕ => Real.log (cnt (2 * n) (top n)) / (n:ℝ)^2) atTop (𝓝 (9/2 * Real.log 3 - 6 * Real.log 2)) := by
  have h := ((Sf_lim 3).sub ((Sf_lim 2).const_mul 3)).add ((Sf_lim 1).const_mul 3)
  have h2 := h.add (tendsto_const_nhds (x := 9/2 * Real.log 3 - 6 * Real.log 2))
  rw [mul_zero, sub_zero, add_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [log_cnt, one_mul]
  have e : ph (3 * n) - 3 * ph (2 * n) + 3 * ph n = (9/2 * Real.log 3 - 6 * Real.log 2) * (n:ℝ)^2 := by
    unfold ph
    push_cast
    rw [Real.log_mul (by norm_num) hn0.ne', Real.log_mul (by norm_num) hn0.ne']
    ring
  have e2 : 9/2 * Real.log 3 - 6 * Real.log 2 = (ph (3 * n) - 3 * ph (2 * n) + 3 * ph n) / (n:ℝ)^2 := by
    rw [e]; field_simp
  rw [e2]
  ring

lemma num : 9 * Real.log 3 - 12 * Real.log 2 < 16 * Real.log 2 / 7 := by
  have h : Real.log ((3:ℝ)^63) < Real.log ((2:ℝ)^100) := Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
end OCX

open OCX Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394682.main) := by
  rintro ⟨_, h⟩
  have h1 := cnt_lim.const_mul 2
  have hle : ∀ n : ℕ, Real.log (OMA.S_oeis_a394682.a n) / (n:ℝ)^2 ≤ 2 * (Real.log (cnt (2 * n) (top n)) / (n:ℝ)^2) := by
    intro n
    have hc := convex_count n
    have hpos : 0 < OMA.S_oeis_a394682.a n := by
      unfold OMA.S_oeis_a394682.a
      haveI : Nonempty {S : Set (Fin n × Fin n × Fin n) // S.OrdConnected} := ⟨⟨∅, Set.ordConnected_empty⟩⟩
      exact Nat.card_pos
    have hl : Real.log (OMA.S_oeis_a394682.a n) ≤ 2 * Real.log (cnt (2 * n) (top n)) := by
      have : (OMA.S_oeis_a394682.a n : ℝ) ≤ (cnt (2 * n) (top n) : ℝ)^2 := by exact_mod_cast hc
      have h3 := Real.log_le_log (by exact_mod_cast hpos) this
      rw [Real.log_pow] at h3
      exact_mod_cast h3
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl (by positivity)
  have := le_of_tendsto_of_tendsto' h h1 hle
  have := num
  linarith
