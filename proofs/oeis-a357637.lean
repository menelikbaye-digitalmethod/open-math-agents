import OMAStatements.S_oeis_a357637

-- Problem: A357637 (conjecture of Gus Wiseman, 2022): the column sums of the triangle of the
-- numbers of partitions of n with half-alternating sum k are A029862.
-- Upstream: statements/oeis-a357637.lean (declaration OMA.S_oeis_a357637.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch. Let S a = 2 * (a / 4) + min (a % 4) 2 be the number of positions i < a with
-- sign + (S = 1, 2, 2, 2, 3, 4, 4, 4, ...). Reading the Ferrers diagram of a weakly decreasing
-- list column by column (zip_sum), the half-alternating sum of a partition p of n is
--   2 * (sum over t < n of S (rl p t)) - n,
-- where rl p t = number of parts of p larger than t is the t-th part of the conjugate partition.
-- So p lies in column j iff its conjugate q has weight sum_{a in q} S a = j. Conjugation
-- (conj) is injective, because the row lengths determine the multiplicities (cnt), hence a
-- bijection of the finite type of partitions of n: T n j is the number of partitions of n of
-- weight j (T_eq). Since S a <= a <= 2 * S a, such partitions have j <= n <= 2 * j (w_bounds).
-- A multiset of positive parts of weight j is the same as an exponent vector l with total j
-- such that S (m+1) divides l m (toL, toM, count_AB), and these are counted by the coefficient
-- of x^j in the finite product of the 1 / (1 - x^(S (m+1))), m < 4 * (j + 1) (coeff_fin).
-- Each odd value 2i+1 occurs once among the S a and each even value 2i+2 three times, so the
-- product over a block of four consecutive m is one factor of the product of A029862 (block);
-- the factors with i > j are 1 modulo x^(j+1), which gives the infinite product (hasProd_factor).

namespace OMA.P357637
open OMA.S_oeis_a357637
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- `S a` is the number of positions `i < a` carrying the sign `+`. -/
def S (a : ℕ) : ℕ := 2 * (a / 4) + min (a % 4) 2

theorem S_succ (m : ℕ) : S (m + 1) = S m + if m % 4 < 2 then 1 else 0 := by
  unfold S; split_ifs <;> omega

theorem S_le (a : ℕ) : S a ≤ a ∧ a ≤ 2 * S a := by unfold S; omega

theorem S_pos (a : ℕ) (h : 0 < a) : 0 < S a := by unfold S; omega

theorem sgn_sum (m : ℕ) :
    ∑ i ∈ range m, (if (0 + i) % 4 < 2 then (1 : ℤ) else -1) = 2 * (S m : ℤ) - m := by
  simp only [zero_add]
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [sum_range_succ, ih, S_succ]
    split_ifs <;> push_cast <;> omega

theorem boole_sum (N a : ℕ) (h : a ≤ N) : ∑ t ∈ range N, (if t < a then 1 else 0) = a := by
  rw [sum_boole]
  have : (range N).filter (fun t => t < a) = range a := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [this]; simp

/-- Weighted sum along a weakly decreasing list, read column by column. -/
theorem zip_sum (e : ℕ → ℤ) : ∀ (l : List ℕ) (k N : ℕ), l.Pairwise (· ≥ ·) → (∀ a ∈ l, a ≤ N) →
    ((l.zipIdx k).map fun x : ℕ × ℕ => e x.2 * (x.1 : ℤ)).sum
      = ∑ t ∈ range N, ∑ i ∈ range (l.countP (fun a => decide (t < a))), e (k + i) := by
  intro l
  induction l with
  | nil => intro k N _ _; simp
  | cons a l ih =>
    intro k N hp hN
    rw [List.pairwise_cons] at hp
    have haN : a ≤ N := hN a (by simp)
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons,
      ih (k + 1) N hp.2 (fun b hb => hN b (by simp [hb]))]
    have key : ∀ t ∈ range N,
        ∑ i ∈ range ((a :: l).countP (fun a => decide (t < a))), e (k + i)
          = (if t < a then e k else 0)
            + ∑ i ∈ range (l.countP (fun a => decide (t < a))), e (k + 1 + i) := by
      intro t _
      by_cases hta : t < a
      · rw [List.countP_cons_of_pos (by simpa using hta), sum_range_succ', if_pos hta]
        have hk : ∀ i, k + (i + 1) = k + 1 + i := fun i => by omega
        rw [add_zero, add_comm, sum_congr rfl (fun i _ => by rw [hk i])]
      · have h0 : l.countP (fun a => decide (t < a)) = 0 := by
          rw [List.countP_eq_zero]
          intro b hb
          have := hp.1 b hb
          simp only [decide_eq_true_eq]; omega
        rw [List.countP_cons_of_neg (by simpa using hta), h0, if_neg hta]; simp
    rw [sum_congr rfl key, sum_add_distrib]
    congr 1
    have : ∑ t ∈ range N, (if t < a then e k else 0) = (∑ t ∈ range N, (if t < a then 1 else 0) : ℕ) * e k := by
      push_cast; rw [sum_mul]; apply sum_congr rfl; intro t _; split_ifs <;> simp
    rw [this, boole_sum N a haN, mul_comm]

theorem rowsum (N : ℕ) : ∀ μ : Multiset ℕ, (∀ a ∈ μ, a ≤ N) →
    ∑ t ∈ range N, μ.countP (fun a => t < a) = μ.sum := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => intro _; simp
  | cons a μ ih =>
    intro h
    simp_rw [Multiset.countP_cons]
    rw [sum_add_distrib, ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)), Multiset.sum_cons,
      boole_sum N a (h a (Multiset.mem_cons_self a μ))]
    omega

/-- The length of row `t` of the Ferrers diagram whose columns are the parts of `p`. -/
def rl {n : ℕ} (p : n.Partition) (t : ℕ) : ℕ := p.parts.countP (fun a => t < a)

theorem halfAlt_sort {n : ℕ} (p : n.Partition) :
    halfAlt (p.parts.sort (· ≥ ·)) = 2 * ((∑ t ∈ range n, S (rl p t) : ℕ) : ℤ) - n := by
  have hL : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have hpw : (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hle : ∀ a ∈ p.parts.sort (· ≥ ·), a ≤ n := fun a ha =>
    Nat.Partition.le_of_mem_parts ((Multiset.mem_sort _).1 ha)
  have hc : ∀ t, (p.parts.sort (· ≥ ·)).countP (fun a => decide (t < a)) = rl p t := by
    intro t
    have h := Multiset.coe_countP (fun a => t < a) (p.parts.sort (· ≥ ·))
    rw [hL] at h
    exact h.symm
  have hz := zip_sum (fun i => if i % 4 < 2 then (1 : ℤ) else -1) _ 0 n hpw hle
  have hf : (fun x : ℕ × ℕ => if x.2 % 4 < 2 then (x.1 : ℤ) else -(x.1 : ℤ))
      = fun x : ℕ × ℕ => (fun i => if i % 4 < 2 then (1 : ℤ) else -1) x.2 * (x.1 : ℤ) := by
    funext x; dsimp only; split_ifs <;> simp
  unfold halfAlt
  rw [hf, hz]
  simp_rw [hc, sgn_sum]
  rw [sum_sub_distrib, ← mul_sum]
  have hr : ∑ t ∈ range n, rl p t = n :=
    (rowsum n p.parts (fun a ha => Nat.Partition.le_of_mem_parts ha)).trans p.parts_sum
  have hr' : (∑ t ∈ range n, (rl p t : ℤ)) = n := by exact_mod_cast hr
  rw [hr']; push_cast; rfl

/-! ### Conjugation -/

theorem filt_sum (g : ℕ → ℕ) (hg : g 0 = 0) : ∀ μ : Multiset ℕ,
    ((μ.filter (fun a => a ≠ 0)).map g).sum = (μ.map g).sum := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    by_cases h : a = 0
    · subst h; simp [hg, ih]
    · simp [h, ih]

theorem key0 (μ : Multiset ℕ) :
    μ = μ.filter (fun a => a ≠ 0) + Multiset.replicate (μ.count 0) 0 := by
  ext a
  by_cases h : a = 0
  · subst h; simp
  · have h' : ¬ (0 = a) := fun e => h e.symm
    simp [Multiset.count_replicate, h, h']

theorem filt_inj (μ ν : Multiset ℕ)
    (h : μ.filter (fun a => a ≠ 0) = ν.filter (fun a => a ≠ 0))
    (hc : Multiset.card μ = Multiset.card ν) : μ = ν := by
  have h1 := congrArg Multiset.card (key0 μ)
  have h2 := congrArg Multiset.card (key0 ν)
  rw [Multiset.card_add, Multiset.card_replicate] at h1 h2
  have h3 : μ.count 0 = ν.count 0 := by rw [h] at h1; omega
  rw [key0 μ, key0 ν, h, h3]

theorem cnt (b : ℕ) : ∀ μ : Multiset ℕ,
    μ.count (b + 1) + μ.countP (fun a => b + 1 < a) = μ.countP (fun a => b < a) := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.count_cons, Multiset.countP_cons, Multiset.countP_cons]
    split_ifs <;> omega

theorem anti (t t' : ℕ) (h : t ≤ t') : ∀ μ : Multiset ℕ,
    μ.countP (fun a => t' < a) ≤ μ.countP (fun a => t < a) := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    split_ifs <;> omega

theorem rl_zero {n : ℕ} (p : n.Partition) (t : ℕ) (h : n ≤ t) : rl p t = 0 := by
  unfold rl
  rw [Multiset.countP_eq_zero]
  intro a ha
  exact not_lt.2 (le_trans (Nat.Partition.le_of_mem_parts ha) h)

/-- The multiset of the row lengths `rl p t`, `t < n` (zeros included). -/
def R {n : ℕ} (p : n.Partition) : Multiset ℕ := (range n).val.map (rl p)

theorem R_sum {n : ℕ} (p : n.Partition) : (R p).sum = n :=
  (rowsum n p.parts (fun _ ha => Nat.Partition.le_of_mem_parts ha)).trans p.parts_sum

/-- The conjugate partition. -/
def conj {n : ℕ} (p : n.Partition) : n.Partition where
  parts := (R p).filter (fun a => a ≠ 0)
  parts_pos := by
    intro i hi
    have := (Multiset.mem_filter.1 hi).2
    omega
  parts_sum := by
    have h := filt_sum id rfl (R p)
    rw [Multiset.map_id, Multiset.map_id] at h
    rw [h, R_sum]

theorem conj_w {n : ℕ} (p : n.Partition) :
    ((conj p).parts.map S).sum = ∑ t ∈ range n, S (rl p t) := by
  show (((R p).filter (fun a => a ≠ 0)).map S).sum = _
  rw [filt_sum S (by simp [S]), R, Multiset.map_map]
  rfl

theorem conj_inj {n : ℕ} : Function.Injective (conj (n := n)) := by
  intro p q h
  have h1 : (R p).filter (fun a => a ≠ 0) = (R q).filter (fun a => a ≠ 0) :=
    congrArg Nat.Partition.parts h
  have h2 : R p = R q := filt_inj _ _ h1 (by simp [R])
  have hpw : ∀ r : n.Partition, ((List.range n).map (rl r)).Pairwise (· ≥ ·) := by
    intro r
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := n)).imp (fun {a b} hab => anti a b (le_of_lt hab) r.parts)
  have h3 : (List.range n).map (rl p) = (List.range n).map (rl q) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (hpw p) (hpw q)
    exact Multiset.coe_eq_coe.1 (show (((List.range n).map (rl p) : List ℕ) : Multiset ℕ)
      = (((List.range n).map (rl q) : List ℕ) : Multiset ℕ) from h2)
  have h4 : ∀ t, rl p t = rl q t := by
    intro t
    by_cases ht : t < n
    · exact List.map_inj_left.1 h3 t (List.mem_range.2 ht)
    · rw [rl_zero p t (not_lt.1 ht), rl_zero q t (not_lt.1 ht)]
  apply Nat.Partition.ext
  ext a
  cases a with
  | zero =>
    rw [Multiset.count_eq_zero_of_notMem (fun h0 => lt_irrefl _ (p.parts_pos h0)),
      Multiset.count_eq_zero_of_notMem (fun h0 => lt_irrefl _ (q.parts_pos h0))]
  | succ b =>
    have e1 := cnt b p.parts
    have e2 := cnt b q.parts
    have e3 := h4 b
    have e4 := h4 (b + 1)
    unfold rl at e3 e4
    omega

theorem T_eq (n j : ℕ) :
    T n j = (univ.filter fun q : n.Partition => (q.parts.map S).sum = j).card := by
  unfold T
  have e1 : (univ.filter fun p : n.Partition => halfAlt (p.parts.sort (· ≥ ·)) = 2 * (j : ℤ) - n)
      = univ.filter fun p : n.Partition => ((conj p).parts.map S).sum = j := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [halfAlt_sort, conj_w]
    constructor
    · intro h
      have h' : ((∑ t ∈ range n, S (rl p t) : ℕ) : ℤ) = (j : ℤ) := by linarith
      exact_mod_cast h'
    · intro h; rw [h]
  rw [e1]
  exact Finset.card_bijective conj (Finite.injective_iff_bijective.1 conj_inj) (by intro p; simp)

theorem w_bounds : ∀ μ : Multiset ℕ, (μ.map S).sum ≤ μ.sum ∧ μ.sum ≤ 2 * (μ.map S).sum := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    have := S_le a
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    omega

/-! ### Counting multisets by weight -/

theorem wsum (M : ℕ) (f : ℕ → ℕ) : ∀ μ : Multiset ℕ, (∀ a ∈ μ, 1 ≤ a ∧ a ≤ M) →
    ∑ m ∈ range M, f (m + 1) * μ.count (m + 1) = (μ.map f).sum := by
  intro μ
  induction μ using Multiset.induction_on with
  | empty => intro _; simp
  | cons a μ ih =>
    intro h
    have ha := h a (Multiset.mem_cons_self a μ)
    have hs : ∑ m ∈ range M, f (m + 1) * (if m + 1 = a then 1 else 0) = f a := by
      rw [Finset.sum_eq_single (a - 1)]
      · have : a - 1 + 1 = a := by omega
        simp [this]
      · intro b _ hb
        have : b + 1 ≠ a := by omega
        simp [this]
      · intro h0; exfalso; apply h0; rw [mem_range]; omega
    simp_rw [Multiset.count_cons, mul_add]
    rw [sum_add_distrib, ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)), hs,
      Multiset.map_cons, Multiset.sum_cons]
    omega

/-- From a multiset of parts to the exponent vector `m ↦ S (m+1) * (multiplicity of m+1)`. -/
noncomputable def toL (M : ℕ) (μ : Multiset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range M) (fun m => if m ∈ range M then S (m + 1) * μ.count (m + 1) else 0)
    (by intro a h; by_contra hc; simp [hc] at h)

/-- From an exponent vector back to a multiset of parts. -/
def toM (M : ℕ) (l : ℕ →₀ ℕ) : Multiset ℕ :=
  ∑ m ∈ range M, Multiset.replicate (l m / S (m + 1)) (m + 1)

theorem toL_apply (M : ℕ) (μ : Multiset ℕ) (m : ℕ) :
    toL M μ m = if m ∈ range M then S (m + 1) * μ.count (m + 1) else 0 := rfl

theorem mem_toM (M : ℕ) (l : ℕ →₀ ℕ) (a : ℕ) (h : a ∈ toM M l) : 1 ≤ a ∧ a ≤ M := by
  unfold toM at h
  rw [Multiset.mem_sum] at h
  obtain ⟨m, hm, ha⟩ := h
  have := Multiset.eq_of_mem_replicate ha
  rw [mem_range] at hm
  omega

theorem count_toM (M : ℕ) (l : ℕ →₀ ℕ) (m : ℕ) (hm : m < M) :
    (toM M l).count (m + 1) = l m / S (m + 1) := by
  unfold toM
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    have : ¬ (b + 1 = m + 1) := by omega
    rw [if_neg this]
  · intro h0; exfalso; exact h0 (mem_range.2 hm)

theorem sigma_ext {n n' : ℕ} (q : n.Partition) (q' : n'.Partition) (h : q.parts = q'.parts) :
    (⟨n, q⟩ : Σ n : ℕ, n.Partition) = ⟨n', q'⟩ := by
  have hn : n = n' := by rw [← q.parts_sum, ← q'.parts_sum, h]
  subst hn
  rw [Nat.Partition.ext h]

theorem count_AB (j M : ℕ) (hM : 2 * j ≤ M) :
    ((Icc j (2 * j)).sigma
        (fun n => univ.filter fun q : n.Partition => (q.parts.map S).sum = j)).card
      = ((finsuppAntidiag (range M) j).filter
        (fun l : ℕ →₀ ℕ => ∀ m ∈ range M, S (m + 1) ∣ l m)).card := by
  have hq : ∀ x : Σ n : ℕ, n.Partition, (x.2.parts.map S).sum = j →
      ∀ a ∈ x.2.parts, 1 ≤ a ∧ a ≤ M := by
    intro x hx a ha
    have h1 := x.2.parts_pos ha
    have h2 := Nat.Partition.le_of_mem_parts ha
    have h3 := (w_bounds x.2.parts).2
    rw [x.2.parts_sum, hx] at h3
    omega
  refine Finset.card_nbij' (fun x => toL M x.2.parts)
    (fun l => ⟨(toM M l).sum, ⟨toM M l, fun {i} hi => (mem_toM M l i hi).1, rfl⟩⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter, mem_univ, true_and] at hx
    have hw := wsum M S x.2.parts (hq x hx.2)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, ?_⟩
    · rw [← hx.2, ← hw]
      apply sum_congr rfl
      intro m hm
      rw [toL_apply, if_pos hm]
    · intro m hm
      rw [toL_apply, if_pos hm]
      exact dvd_mul_right _ _
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq, mem_finsuppAntidiag] at hl
    obtain ⟨⟨hsum, hsupp⟩, hdvd⟩ := hl
    have hw := wsum M S (toM M l) (mem_toM M l)
    have hj : ((toM M l).map S).sum = j := by
      rw [← hw, ← hsum]
      apply sum_congr rfl
      intro m hm
      rw [count_toM M l m (mem_range.1 hm)]
      exact Nat.mul_div_cancel' (hdvd m hm)
    have hb := w_bounds (toM M l)
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter, mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, hj⟩ <;> omega
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter, mem_univ, true_and] at hx
    obtain ⟨n, q⟩ := x
    apply sigma_ext
    show toM M (toL M q.parts) = q.parts
    ext a
    cases a with
    | zero =>
      rw [Multiset.count_eq_zero_of_notMem (fun h0 => by have := (mem_toM M _ 0 h0).1; omega),
        Multiset.count_eq_zero_of_notMem (fun h0 => lt_irrefl _ (q.parts_pos h0))]
    | succ m =>
      by_cases hm : m < M
      · rw [count_toM M _ m hm, toL_apply, if_pos (mem_range.2 hm)]
        exact Nat.mul_div_cancel_left _ (S_pos (m + 1) (by omega))
      · rw [Multiset.count_eq_zero_of_notMem (fun h0 => by have := (mem_toM M _ _ h0).2; omega),
          Multiset.count_eq_zero_of_notMem (fun h0 => by have := (hq ⟨n, q⟩ hx.2 _ h0).2; omega)]
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq, mem_finsuppAntidiag] at hl
    obtain ⟨⟨hsum, hsupp⟩, hdvd⟩ := hl
    ext m
    show toL M (toM M l) m = l m
    rw [toL_apply]
    by_cases hm : m ∈ range M
    · rw [if_pos hm, count_toM M l m (mem_range.1 hm)]
      exact Nat.mul_div_cancel' (hdvd m hm)
    · rw [if_neg hm]
      symm
      exact Finsupp.notMem_support_iff.1 (fun h0 => hm (hsupp h0))

/-! ### Power series -/

theorem cc_ne (a : ℕ) (ha : 0 < a) : constantCoeff (1 - X ^ a : ℚ⟦X⟧) ≠ 0 := by
  have : a ≠ 0 := by omega
  simp [this]

theorem inv_eq (a : ℕ) (ha : 0 < a) :
    ((1 - X ^ a : ℚ⟦X⟧))⁻¹ = PowerSeries.mk (fun k => if a ∣ k then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (cc_ne a ha)]
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_one]
  by_cases hk : a ≤ k
  · rw [if_pos hk, coeff_mk]
    have hd : a ∣ k ↔ a ∣ k - a := by
      constructor
      · intro h; exact Nat.dvd_sub h (dvd_refl a)
      · intro h
        have h2 := Nat.dvd_add h (dvd_refl a)
        rwa [Nat.sub_add_cancel hk] at h2
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0]
    by_cases h : a ∣ k
    · rw [if_pos h, if_pos (hd.1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hd.2 h'))]; simp
  · rw [if_neg hk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have : ¬ a ∣ k := fun h => hk (Nat.le_of_dvd (by omega) h)
      rw [if_neg this, if_neg hk0]; simp

theorem coeff_fin (j M : ℕ) :
    coeff j (∏ m ∈ range M, ((1 - X ^ (S (m + 1)) : ℚ⟦X⟧))⁻¹)
      = (((finsuppAntidiag (range M) j).filter
        (fun l : ℕ →₀ ℕ => ∀ m ∈ range M, S (m + 1) ∣ l m)).card : ℚ) := by
  rw [PowerSeries.coeff_prod]
  have : ∀ l ∈ finsuppAntidiag (range M) j,
      ∏ m ∈ range M, coeff (l m) (((1 - X ^ (S (m + 1)) : ℚ⟦X⟧))⁻¹)
        = if ∀ m ∈ range M, S (m + 1) ∣ l m then (1 : ℚ) else 0 := by
    intro l _
    have h1 : ∀ m ∈ range M, coeff (l m) (((1 - X ^ (S (m + 1)) : ℚ⟦X⟧))⁻¹)
        = if S (m + 1) ∣ l m then (1 : ℚ) else 0 := by
      intro m _
      rw [inv_eq _ (S_pos (m + 1) (by omega)), coeff_mk]
    rw [prod_congr rfl h1, Finset.prod_ite_zero, prod_const_one]
  rw [sum_congr rfl this, sum_boole]

theorem block (N : ℕ) :
    ∏ m ∈ range (4 * N), ((1 - X ^ (S (m + 1)) : ℚ⟦X⟧))⁻¹ = ∏ i ∈ range N, factor i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : S (4 * N + 1) = 2 * N + 1 := by unfold S; omega
    have e2 : S (4 * N + 1 + 1) = 2 * N + 2 := by unfold S; omega
    have e3 : S (4 * N + 1 + 1 + 1) = 2 * N + 2 := by unfold S; omega
    have e4 : S (4 * N + 1 + 1 + 1 + 1) = 2 * N + 2 := by unfold S; omega
    rw [show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_succ, ih, e1, e2, e3, e4, factor]
    ring

theorem one_dvd (k : ℕ) (a b : ℚ⟦X⟧) (ha : X ^ k ∣ a - 1) (hb : X ^ k ∣ b - 1) :
    X ^ k ∣ a * b - 1 := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left hb a) ha

theorem inv_dvd (k a : ℕ) (ha : 0 < a) (hk : k ≤ a) :
    (X : ℚ⟦X⟧) ^ k ∣ ((1 - X ^ a : ℚ⟦X⟧))⁻¹ - 1 := by
  have h1 := PowerSeries.inv_mul_cancel (1 - X ^ a : ℚ⟦X⟧) (cc_ne a ha)
  have : ((1 - X ^ a : ℚ⟦X⟧))⁻¹ - 1 = ((1 - X ^ a : ℚ⟦X⟧))⁻¹ * X ^ a := by
    have h2 : ((1 - X ^ a : ℚ⟦X⟧))⁻¹ * X ^ a
        = ((1 - X ^ a : ℚ⟦X⟧))⁻¹ - ((1 - X ^ a : ℚ⟦X⟧))⁻¹ * (1 - X ^ a) := by ring
    rw [h2, h1]
  rw [this]
  exact Dvd.dvd.mul_left (pow_dvd_pow X hk) _

theorem factor_dvd (d i : ℕ) (h : d ≤ i) : (X : ℚ⟦X⟧) ^ (d + 1) ∣ factor i - 1 := by
  have h1 := inv_dvd (d + 1) (2 * i + 1) (by omega) (by omega)
  have h2 := inv_dvd (d + 1) (2 * i + 2) (by omega) (by omega)
  have h3 : ((1 - X ^ (2 * i + 2) : ℚ⟦X⟧)⁻¹) ^ 3
      = (1 - X ^ (2 * i + 2) : ℚ⟦X⟧)⁻¹ * (1 - X ^ (2 * i + 2) : ℚ⟦X⟧)⁻¹
        * (1 - X ^ (2 * i + 2) : ℚ⟦X⟧)⁻¹ := by ring
  unfold factor
  rw [h3]
  exact one_dvd _ _ _ h1 (one_dvd _ _ _ (one_dvd _ _ _ h2 h2) h2)

theorem coeff_congr (d : ℕ) (a b : ℚ⟦X⟧) (hb : X ^ (d + 1) ∣ b - 1) :
    coeff d (a * b) = coeff d a := by
  have h1 : a * b = a + a * (b - 1) := by ring
  have h2 : coeff d (a * (b - 1)) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 (Dvd.dvd.mul_left hb a) d (by omega)
  rw [h1, map_add, h2, add_zero]

theorem hasProd_factor :
    HasProd factor (PowerSeries.mk fun d => coeff d (∏ i ∈ range (d + 1), factor i)) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d => tendsto_atTop_of_eventually_const (i₀ := range (d + 1)) (fun s hs => ?_)
  rw [coeff_mk, ← Finset.prod_sdiff hs, mul_comm]
  apply coeff_congr
  apply Finset.prod_induction factor (fun x => X ^ (d + 1) ∣ x - 1)
  · intro a b ha hb; exact one_dvd _ _ _ ha hb
  · simp
  · intro i hi
    rw [mem_sdiff, mem_range] at hi
    exact factor_dvd d i (by omega)

theorem vanish (j n : ℕ) (h : 2 * j < n) : T n j = 0 := by
  rw [T_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ hq
  have h2 := (w_bounds q.parts).2
  rw [q.parts_sum, hq] at h2
  omega

theorem col_sum (j : ℕ) :
    ((∑ n ∈ Icc j (2 * j), T n j : ℕ) : ℚ) = coeff j (∏' i : ℕ, factor i) := by
  rw [hasProd_factor.tprod_eq, coeff_mk, ← block, coeff_fin,
    ← count_AB j (4 * (j + 1)) (by omega), Finset.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact T_eq n j

end OMA.P357637

theorem OMA.solution : type_of% @OMA.S_oeis_a357637.main :=
  ⟨OMA.P357637.vanish, OMA.P357637.col_sum⟩
