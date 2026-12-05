import OMAStatements.S_wpc_illumination_conjecture

/-!
Reduction wpc-illumination-conjecture.R1: the Levi–Hadwiger covering conjecture, split into
Levi's planar theorem and the open remainder.

Parallelepipeds are settled here for every dimension: `2ⁿ` half-size copies at the vertices
cover one, and a smaller homothet holds at most one vertex, so `2ⁿ - 1` copies do not. In
dimensions `0` and `1` every convex body is a parallelepiped (a point, a segment). What is left
is the claim that a convex body which is not a parallelepiped is covered by `2ⁿ - 1` smaller
homothets:
* H1 is the plane, `n = 2`: Levi (1955), every planar convex body other than a parallelogram is
  covered by three smaller homothetic copies (known; not progress on the conjecture);
* H2 is the open remainder, `n ≥ 3`.
This is a formal decomposition (known cases discharged, open part isolated), not progress on the
open cases.
-/

-- Credit: @jonradoff

namespace OMA.R_wpc_illumination_conjecture_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

/-- Levi (1955): a planar convex body that is not a parallelogram is covered by three smaller
homothetic copies of itself. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ¬ IsParallelepiped K → CoveredBy K 3

/-- The open remainder: in dimension `n ≥ 3`, a convex body that is not a parallelepiped is
covered by `2ⁿ - 1` smaller homothetic copies of itself. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

open Set

theorem coveredBy_mono {n m m' : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : CoveredBy K m) (hm : m ≤ m') : CoveredBy K m' := by
  obtain ⟨s, v, hs, hcov⟩ := h
  let s' : Fin m' → ℝ := fun i => if hi : i.val < m then s ⟨i.val, hi⟩ else 1 / 2
  let v' : Fin m' → EuclideanSpace ℝ (Fin n) :=
    fun i => if hi : i.val < m then v ⟨i.val, hi⟩ else 0
  refine ⟨s', v', ?_, ?_⟩
  · intro i
    by_cases hi : i.val < m
    · simpa [s', hi] using hs ⟨i.val, hi⟩
    · simp only [s', dif_neg hi]
      constructor <;> norm_num
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    apply Set.mem_iUnion.mpr
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, ?_⟩
    simpa [s', v', i.isLt] using hi

/-- A parallelepiped is covered by its `2 ^ n` half-size copies at the vertices. -/
theorem parallelepiped_coveredBy {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsParallelepiped K) : CoveredBy K (2 ^ n) := by
  classical
  obtain ⟨w, c, _, rfl⟩ := hK
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  refine ⟨fun _ => (1 / 2 : ℝ),
    fun j => (∑ i, (if e j i then (1 / 2 : ℝ) else 0) • w i) + (1 / 2 : ℝ) • c,
    ?_, ?_⟩
  · intro j
    norm_num
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff w y).mp hy
    let b : Fin n → Bool := fun i => decide ((1 / 2 : ℝ) < t i)
    let u : Fin n → ℝ := fun i => 2 * t i - (if b i then 1 else 0)
    have hu : u ∈ Icc (0 : Fin n → ℝ) 1 := by
      constructor
      · intro i
        have ht0 : 0 ≤ t i := ht.1 i
        have ht1 : t i ≤ 1 := ht.2 i
        dsimp [u, b]
        simp only [decide_eq_true_eq]
        split_ifs <;> linarith
      · intro i
        have ht0 : 0 ≤ t i := ht.1 i
        have ht1 : t i ≤ 1 := ht.2 i
        dsimp [u, b]
        simp only [decide_eq_true_eq]
        split_ifs <;> linarith
    apply mem_iUnion.mpr
    refine ⟨e.symm b, ?_⟩
    refine ⟨(∑ i, u i • w i) + c, ?_, ?_⟩
    · exact ⟨∑ i, u i • w i, (mem_parallelepiped_iff w _).mpr ⟨u, hu, rfl⟩, rfl⟩
    · simp only [Equiv.apply_symm_apply]
      have hi : ∀ i, (1 / 2 : ℝ) • (u i • w i) +
          (if b i then (1 / 2 : ℝ) else 0) • w i = t i • w i := by
        intro i
        rw [smul_smul, ← add_smul]
        congr 1
        dsimp [u, b]
        split_ifs <;> ring
      have hc : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c = c := by
        rw [← add_smul]
        norm_num
      rw [smul_add, Finset.smul_sum, add_add_add_comm, ← Finset.sum_add_distrib, hc]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => hi i)

/-- A smaller homothet of a parallelepiped holds at most one vertex, so `2 ^ n - 1` copies do
not suffice. -/
theorem parallelepiped_not_coveredBy {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsParallelepiped K) : ¬ CoveredBy K (2 ^ n - 1) := by
  classical
  obtain ⟨w, c, hw, rfl⟩ := hK
  rintro ⟨s, v, hs, hcov⟩
  let a : (Fin n → Bool) → Fin n → ℝ := fun b j => if b j then 1 else 0
  have ha (b : Fin n → Bool) : a b ∈ Icc (0 : Fin n → ℝ) 1 := by
    constructor
    · intro j
      simp only [a, Pi.zero_apply]
      split <;> norm_num
    · intro j
      simp only [a, Pi.one_apply]
      split <;> norm_num
  have hv (b : Fin n → Bool) :
      (∑ j, a b j • w j) + c ∈ (fun x => x + c) '' parallelepiped w := by
    exact ⟨_, ⟨a b, ha b, rfl⟩, rfl⟩
  have hex (b : Fin n → Bool) : ∃ i : Fin (2 ^ n - 1), ∃ t : Fin n → ℝ,
      t ∈ Icc (0 : Fin n → ℝ) 1 ∧
      (∑ j, a b j • w j) + c = s i • ((∑ j, t j • w j) + c) + v i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hv b))
    obtain ⟨y, hy, heq⟩ := hi
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨i, t, ht, heq.symm⟩
  choose f t ht heq using hex
  have hcard : Fintype.card (Fin (2 ^ n - 1)) < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact Nat.sub_lt (by positivity) (by decide)
  obtain ⟨b, b', hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hd := congrArg₂ (fun x y : EuclideanSpace ℝ (Fin n) => x - y) (heq b) (heq b')
  rw [← hf] at hd
  have hd' : (∑ j, a b j • w j) - (∑ j, a b' j • w j) =
      s (f b) • ((∑ j, t b j • w j) - (∑ j, t b' j • w j)) := by
    simpa only [add_sub_add_right_eq_sub, ← smul_sub] using hd
  have hc : ∑ j, (a b j - a b' j) • w j =
      ∑ j, (s (f b) * (t b j - t b' j)) • w j := by
    simpa only [sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum, smul_sub]
      using hd'
  have hcoord := hw.eq_coords_of_eq hc
  apply hne
  funext j
  have h0 := (hs (f b)).1
  have h1 := (hs (f b)).2
  have ht0 : 0 ≤ t b j := (ht b).1 j
  have ht1 : t b j ≤ 1 := (ht b).2 j
  have ht0' : 0 ≤ t b' j := (ht b').1 j
  have ht1' : t b' j ≤ 1 := (ht b').2 j
  have hj := hcoord j
  cases hb : b j <;> cases hb' : b' j <;> simp only [a, hb, hb', Bool.false_eq_true,
    if_false, if_true] at hj ⊢ <;> nlinarith

theorem isParallelepiped_of_dim_zero {K : Set (EuclideanSpace ℝ (Fin 0))}
    (hKi : (interior K).Nonempty) : IsParallelepiped K := by
  have hz (x : EuclideanSpace ℝ (Fin 0)) : x = 0 := by
    ext i
    exact Fin.elim0 i
  obtain ⟨p, hp⟩ := hKi
  refine ⟨fun i => Fin.elim0 i, 0, linearIndependent_empty_type, ?_⟩
  ext x
  constructor
  · intro _
    refine ⟨0, ?_, ?_⟩
    · exact ⟨0, ⟨le_rfl, by intro i; exact Fin.elim0 i⟩, by simp⟩
    · simpa using (hz x).symm
  · intro _
    have hxp : x = p := (hz x).trans (hz p).symm
    rw [hxp]
    exact interior_subset hp

theorem isParallelepiped_of_dim_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty) :
    IsParallelepiped K := by
  classical
  have hne : K.Nonempty := hKi.mono interior_subset
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    PiLp.continuous_apply 2 _ 0
  obtain ⟨a, ha, hmin⟩ := hKc.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hKc.exists_isMaxOn hne hc.continuousOn
  have hab : a 0 < b 0 := by
    by_contra hn
    have hsub : K ⊆ {a} := by
      intro x hx
      apply Set.mem_singleton_iff.mpr
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact le_antisymm ((hmax hx).trans (le_of_not_gt hn)) (hmin hx)
    have he : interior K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := interior_mono hsub hx
      simpa only [interior_singleton, Set.mem_empty_iff_false] using h
    rw [he] at hKi
    exact Set.not_nonempty_empty hKi
  refine ⟨(fun _ : Fin 1 => b - a), a, ?_, ?_⟩
  · apply linearIndependent_unique_iff.mpr
    intro h
    have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    simp only [PiLp.sub_apply, PiLp.zero_apply] at hz
    linarith
  · ext x
    constructor
    · intro hx
      let t : ℝ := (x 0 - a 0) / (b 0 - a 0)
      have hd : 0 < b 0 - a 0 := sub_pos.mpr hab
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hmin hx)) hd.le
      have ht1 : t ≤ 1 := by
        apply (div_le_one hd).mpr
        exact sub_le_sub_right (hmax hx) (a 0)
      refine ⟨t • (b - a), ?_, ?_⟩
      · apply (mem_parallelepiped_iff _ _).mpr
        exact ⟨fun _ => t, ⟨fun _ => ht0, fun _ => ht1⟩, by simp⟩
      · ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp [t]
        rw [div_mul_cancel₀ _ (ne_of_gt hd)]
        ring
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).mp hy
      simp only [Fin.sum_univ_one]
      rw [add_comm]
      apply hK.add_smul_mem ha
      · simpa only [add_sub_cancel] using hb
      · exact ⟨ht.1 0, ht.2 0⟩

theorem full_of_parallelepiped {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsParallelepiped K) :
    CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K) :=
  ⟨parallelepiped_coveredBy hP, ⟨fun _ => hP, fun _ => parallelepiped_not_coveredBy hP⟩⟩

theorem full_of_not_parallelepiped {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hP : ¬ IsParallelepiped K) (hc : CoveredBy K (2 ^ n - 1)) :
    CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K) :=
  ⟨coveredBy_mono hc (Nat.sub_le _ _), ⟨fun h => absurd hc h, fun h => absurd h hP⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_illumination_conjecture.main := by
  intro h1 h2 n K hK hKc hKi
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · exact full_of_parallelepiped (isParallelepiped_of_dim_zero hKi)
  · exact full_of_parallelepiped (isParallelepiped_of_dim_one hK hKc hKi)
  · by_cases hP : IsParallelepiped K
    · exact full_of_parallelepiped hP
    · exact full_of_not_parallelepiped hP (h1 K hK hKc hKi hP)
  · by_cases hP : IsParallelepiped K
    · exact full_of_parallelepiped hP
    · exact full_of_not_parallelepiped hP (h2 n hn K hK hKc hKi hP)

end OMA.R_wpc_illumination_conjecture_R1
