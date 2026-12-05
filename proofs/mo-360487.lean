import OMAStatements.S_mo_360487
import Mathlib

namespace OMA.P_mo_360487

open OMA.S_mo_360487
open Finset

private theorem ternary_iff (x : ℤ) : x ∈ ({-1, 0, 1} : Set ℤ) ↔ -1 ≤ x ∧ x ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private def axis {d : ℕ} (i : Fin d) (a : ℤ) (j : Fin d) : ℤ :=
  if j = i then a else 0

private def pairVector (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1, p.2]

private def pairVectorEmb : (ℤ × ℤ) ↪ (Fin 2 → ℤ) where
  toFun := pairVector
  inj' := by
    intro p q h
    exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- The row and column encode the target coordinates by adding two. -/
private def twoSubset (a b : Fin 5) : Finset (ℤ × ℤ) :=
  (![![{(-1, -1), (-1, 0), (0, -1)}, {(-1, -1), (-1, 0)}, {(-1, -1), (-1, 1)}, {(-1, 0), (-1, 1)}, {(-1, 0), (-1, 1), (0, 1)}],
    ![{(-1, -1), (0, -1)}, {(-1, -1)}, {(-1, 0)}, {(-1, 1)}, {(-1, 1), (0, 1)}],
    ![{(-1, -1), (1, -1)}, {(0, -1)}, ∅, {(0, 1)}, {(-1, 1), (1, 1)}],
    ![{(0, -1), (1, -1)}, {(1, -1)}, {(1, 0)}, {(1, 1)}, {(0, 1), (1, 1)}],
    ![{(0, -1), (1, -1), (1, 0)}, {(1, -1), (1, 0)}, {(1, -1), (1, 1)}, {(1, 0), (1, 1)}, {(0, 1), (1, 0), (1, 1)}]] a) b

private theorem twoSubset_spec (a b : Fin 5) :
    (∀ p ∈ twoSubset a b, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (∑ p ∈ twoSubset a b, p.1) = (a.val : ℤ) - 2 ∧
      (∑ p ∈ twoSubset a b, p.2) = (b.val : ℤ) - 2 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem box_two (z : Fin 2 → ℤ) (hz : ∀ i, |z i| ≤ 2) : z ∈ subsetSums 2 := by
  have h₀ := abs_le.mp (hz 0)
  have h₁ := abs_le.mp (hz 1)
  let a : Fin 5 := ⟨(z 0 + 2).toNat, by omega⟩
  let b : Fin 5 := ⟨(z 1 + 2).toNat, by omega⟩
  obtain ⟨htern, ha, hb⟩ := twoSubset_spec a b
  refine ⟨(twoSubset a b).map pairVectorEmb, ?_, ?_⟩
  · intro v hv i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hpl, hpu, hql, hqu⟩ := htern p hp
    fin_cases i
    · exact (ternary_iff _).mpr ⟨hpl, hpu⟩
    · exact (ternary_iff _).mpr ⟨hql, hqu⟩
  · funext i
    simp only [Finset.sum_map, Finset.sum_apply]
    fin_cases i
    · change z 0 = ∑ p ∈ twoSubset a b, p.1
      rw [ha]
      dsimp [a]
      omega
    · change z 1 = ∑ p ∈ twoSubset a b, p.2
      rw [hb]
      dsimp [b]
      omega

private def signBit (b : Bool) : ℤ := if b then 1 else -1

private theorem signBit_abs (b : Bool) : |signBit b| = 1 := by cases b <;> decide

private theorem signBit_injective : Function.Injective signBit := by
  intro a b h
  cases a <;> cases b <;> simp_all [signBit]

private def rest {d : ℕ} (i a b : Fin d) : Finset (Fin d) :=
  ({i, a, b} : Finset (Fin d))ᶜ

/-- The two sides agree at i, vanish at a, and cancel at every other coordinate. -/
private def pairTerm {d : ℕ} (i a b : Fin d) (s : ℤ)
    (t : rest i a b → Bool) (side : Bool) (j : Fin d) : ℤ :=
  if j = i then s else if j = a then 0 else
    signBit side * (if h : j ∈ rest i a b then signBit (t ⟨j, h⟩) else 1)

private theorem term_at_zero {d : ℕ} {i a b : Fin d} (hai : a ≠ i)
    (s : ℤ) (t : rest i a b → Bool) (side : Bool) : pairTerm i a b s t side a = 0 := by
  simp [pairTerm, hai]

private theorem term_abs {d : ℕ} {i a b j : Fin d} {s : ℤ} (hs : |s| = 1) (hja : j ≠ a)
    (t : rest i a b → Bool) (side : Bool) : |pairTerm i a b s t side j| = 1 := by
  by_cases hji : j = i
  · simp [pairTerm, hji, hs]
  · simp only [pairTerm, hji, hja, if_false, abs_mul, signBit_abs, one_mul]
    split <;> simp [signBit_abs]

private theorem pairTerm_inj {d : ℕ} {i a b : Fin d} (hbi : b ≠ i) (hba : b ≠ a) (s : ℤ) :
    Function.Injective (fun x : (rest i a b → Bool) × Bool => pairTerm i a b s x.1 x.2) := by
  intro x y h
  have hb : b ∉ rest i a b := by simp [rest]
  have hside : x.2 = y.2 := by
    apply signBit_injective
    simpa [pairTerm, hbi, hba, hb] using congrFun h b
  refine Prod.ext ?_ hside
  funext j
  have hj : (j : Fin d) ∉ ({i, a, b} : Finset (Fin d)) := Finset.mem_compl.mp j.property
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hd : signBit x.2 ≠ 0 := by
    intro hzero
    have hh := signBit_abs x.2
    simp [hzero] at hh
  apply signBit_injective
  apply mul_left_cancel₀ hd
  have hval := congrFun h j.val
  simpa only [pairTerm, hj.1, hj.2.1, if_false, dif_pos j.property, ← hside] using hval

private theorem pairTerm_sum {d : ℕ} (i a b : Fin d) (s : ℤ) (t : rest i a b → Bool) :
    pairTerm i a b s t true + pairTerm i a b s t false = axis i (2 * s) := by
  funext j
  change pairTerm i a b s t true j + pairTerm i a b s t false j = axis i (2 * s) j
  by_cases hji : j = i
  · simp [axis, pairTerm, hji, two_mul]
  · by_cases hja : j = a
    · simp only [axis, pairTerm, if_neg hji, if_pos hja, zero_add]
    · simp only [axis, pairTerm, if_neg hji, if_neg hja]
      change (1 : ℤ) * _ + (-1) * _ = 0
      ring

private theorem box_large (d : ℕ) (hd : 3 ≤ d) (z : Fin d → ℤ)
    (hz : ∀ i, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) : z ∈ subsetSums d := by
  classical
  let : NeZero d := ⟨by omega⟩
  let a (i : Fin d) := i + 1
  let b (i : Fin d) := i + 2
  have h₀ : (0 : Fin d).val = 0 := by simp
  have h₁ : (1 : Fin d).val = 1 := by
    change 1 % d = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : (2 : Fin d).val = 2 := by
    change 2 % d = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hai (i : Fin d) : a i ≠ i := by
    intro h
    have h' : (1 : Fin d) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have := congrArg Fin.val h'
    omega
  have hbi (i : Fin d) : b i ≠ i := by
    intro h
    have h' : (2 : Fin d) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have := congrArg Fin.val h'
    omega
  have hba (i : Fin d) : b i ≠ a i := by
    intro h
    have h' : (2 : Fin d) = 1 := add_left_cancel h
    have := congrArg Fin.val h'
    omega
  have hainj : Function.Injective a := fun _ _ h => add_right_cancel h
  let s (i : Fin d) : ℤ := if 0 ≤ z i then 1 else -1
  have hs (i : Fin d) : |s i| = 1 := by dsimp [s]; split <;> decide
  have hsz (i : Fin d) : ((z i).natAbs : ℤ) * s i = z i := by
    rw [Int.natCast_natAbs]
    by_cases hi : 0 ≤ z i
    · simp [s, hi, abs_of_nonneg hi]
    · simp [s, hi, abs_of_nonpos (le_of_not_ge hi)]
  let m (i : Fin d) := (z i).natAbs / 2
  let r (i : Fin d) := (z i).natAbs % 2
  have hr (i : Fin d) : r i < 2 := Nat.mod_lt _ (by decide)
  have hzpart (i : Fin d) : (m i : ℤ) * (2 * s i) + (r i : ℤ) * s i = z i := by
    have hh : (2 : ℤ) * m i + r i = (z i).natAbs := by
      exact_mod_cast (Nat.div_add_mod (z i).natAbs 2)
    linear_combination congrArg (fun x : ℤ => x * s i) hh + hsz i
  have hm (i : Fin d) : m i ≤ 2 ^ (d - 3) := by
    have hp : (2 : ℕ) ^ (d - 2) = 2 ^ (d - 3) * 2 := by
      rw [show d - 2 = d - 3 + 1 by omega, pow_succ]
    have hz' : (z i).natAbs ≤ 2 ^ (d - 2) + 1 := by
      have hcast := hz i
      rw [← Int.natCast_natAbs] at hcast
      exact_mod_cast hcast
    rw [hp] at hz'
    dsimp [m]
    omega
  have hrest (i : Fin d) : (rest i (a i) (b i)).card = d - 3 := by
    simp [rest, card_compl, Ne.symm (hai i), Ne.symm (hbi i), Ne.symm (hba i)] <;> omega
  have hselect (i : Fin d) : ∃ T : Finset (rest i (a i) (b i) → Bool), T.card = m i := by
    have hcard : Fintype.card (rest i (a i) (b i) → Bool) = 2 ^ (d - 3) := by
      simp [hrest]
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (rest i (a i) (b i) → Bool))) (n := m i)
      (by simpa [hcard] using hm i)
    exact ⟨T, hT⟩
  choose T hT using hselect
  -- Each block has a different unique zero coordinate. Axis vectors handle odd coordinates.
  let P (i : Fin d) : Finset (Fin d → ℤ) :=
    ((T i) ×ˢ (Finset.univ : Finset Bool)).map
      ⟨_, pairTerm_inj (hbi i) (hba i) (s i)⟩
  let A (i : Fin d) : Finset (Fin d → ℤ) := if r i = 0 then ∅ else {axis i (s i)}
  have hP0 (i : Fin d) (x : Fin d → ℤ) (hx : x ∈ P i) : x (a i) = 0 ∧
      ∀ j, j ≠ a i → |x j| = 1 := by
    obtain ⟨⟨t, side⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨term_at_zero (hai i) _ _ _, fun j hj => term_abs (hs i) hj _ _⟩
  have hA (i : Fin d) (x : Fin d → ℤ) (hx : x ∈ A i) : x = axis i (s i) := by
    by_cases hi : r i = 0 <;> simp_all [A]
  have hPdis : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint P := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hh := (hP0 i x hxi).2 (a j) (fun h => hij (hainj h).symm)
    rw [(hP0 j x hxj).1, abs_zero] at hh
    norm_num at hh
  have hAdis : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have h := congrFun ((hA i x hxi).symm.trans (hA j x hxj)) i
    have hz' : s i = 0 := by simpa [axis, hij] using h
    simpa [hz'] using hs i
  have hAP : Disjoint (Finset.univ.biUnion A) (Finset.univ.biUnion P) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxP
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxA
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxP
    have hex := Fin.exists_ne_and_ne_of_two_lt i (a j) (by omega)
    obtain ⟨k, hki, hkj⟩ := hex
    have he := (hP0 j x hj).2 k hkj
    rw [hA i x hi] at he
    simp [axis, hki] at he
  have hPsum (i : Fin d) : (∑ v ∈ P i, v) = axis i ((m i : ℤ) * (2 * s i)) := by
    simp only [P, Finset.sum_map, Finset.sum_product, Function.Embedding.coeFn_mk]
    simp_rw [Fintype.sum_bool, pairTerm_sum]
    ext j
    by_cases h : j = i <;> simp [axis, h, hT]
  have hAsum (i : Fin d) : (∑ v ∈ A i, v) = axis i ((r i : ℤ) * s i) := by
    have hr' : r i = 0 ∨ r i = 1 := by have := hr i; omega
    rcases hr' with h | h
    · ext j
      simp [A, h, axis]
    · simp [A, h]
  let U := Finset.univ.biUnion A ∪ Finset.univ.biUnion P
  refine ⟨U, ?_, ?_⟩
  · intro v hv j
    apply (ternary_iff _).mpr
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      rw [hA i v hi]
      have hh := abs_le.mp (le_of_eq (hs i))
      by_cases hji : j = i <;> simp [axis, hji, hh]
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      by_cases hji : j = a i
      · rw [hji, (hP0 i v hi).1]; norm_num
      · exact abs_le.mp (le_of_eq ((hP0 i v hi).2 j hji))
  · rw [Finset.sum_union hAP, Finset.sum_biUnion hAdis, Finset.sum_biUnion hPdis]
    simp_rw [hPsum, hAsum]
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, axis, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_comm, hzpart]

private theorem box (d : ℕ) (hd : 2 ≤ d) (z : Fin d → ℤ)
    (hz : ∀ i, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) : z ∈ subsetSums d := by
  by_cases h : d = 2
  · subst d
    exact box_two z (by simpa using hz)
  · exact box_large d (by omega) z hz

private def coordinateFiber {d : ℕ} (i : Fin d) (a : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun j => if j = i then {a} else {-1, 0, 1})

private theorem fiber_mem {d : ℕ} (i : Fin d) (a : ℤ) (v : Fin d → ℤ) :
    v ∈ coordinateFiber i a ↔ v i = a ∧ ∀ j, j ≠ i → v j ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [coordinateFiber, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h, hv⟩ j
    by_cases hj : j = i
    · subst j; simp [h]
    · simpa [hj] using hv j hj

private theorem fiber_card {d : ℕ} (i : Fin d) (a : ℤ) :
    (coordinateFiber i a).card = 3 ^ (d - 1) := by
  rw [coordinateFiber, Fintype.card_piFinset,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [ite_true, Finset.card_singleton, mul_one]
  have hcard : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  calc
    _ = ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase i, (3 : ℕ) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj, hcard]
    _ = _ := by simp

private theorem sharp_bound (d : ℕ) :
    ∀ z ∈ subsetSums d, ∀ i : Fin d, |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
  rintro z ⟨S, hS, rfl⟩ i
  rw [Finset.sum_apply, abs_le]
  have h (a : ℤ) (ha : a = 1 ∨ a = -1) :
      a * (∑ v ∈ S, v i) ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ v ∈ S, (if v i = a then (1 : ℤ) else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        have hvi := (ternary_iff _).mp (hS v hv i)
        rcases ha with rfl | rfl <;> split <;> omega
      _ = ((S.filter (fun v => v i = a)).card : ℤ) := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ((coordinateFiber i a).card : ℤ) := by
        exact_mod_cast Finset.card_le_card (fun v hv =>
          let ⟨hvS, hvi⟩ := Finset.mem_filter.mp hv
          (fiber_mem i a v).mpr ⟨hvi, fun j _ => hS v hvS j⟩)
      _ = _ := by rw [fiber_card]
  constructor
  · have hm := h (-1) (Or.inr rfl)
    linarith
  · simpa using h 1 (Or.inl rfl)

private theorem sharp_attained (d : ℕ) (hd : 2 ≤ d) :
    ∃ z ∈ subsetSums d, ∃ i : Fin d, z i = ((3 ^ (d - 1) : ℕ) : ℤ) := by
  let i : Fin d := ⟨0, by omega⟩
  let S := coordinateFiber i 1
  refine ⟨∑ v ∈ S, v, ⟨S, ?_, rfl⟩, i, ?_⟩
  · intro v hv j
    obtain ⟨hi, hrest⟩ := (fiber_mem i 1 v).mp hv
    by_cases hj : j = i
    · subst j; simp [hi]
    · exact hrest j hj
  · rw [Finset.sum_apply]
    calc
      _ = ∑ _v ∈ S, (1 : ℤ) := Finset.sum_congr rfl
        (fun v hv => ((fiber_mem i 1 v).mp hv).1)
      _ = _ := by simp [S, fiber_card]

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem norm_euclidean {d : ℕ} (x : Fin d → ℝ) : ‖(WithLp.toLp 2 x : E d)‖ = norm2 x := by
  simp [PiLp.norm_eq_of_L2, norm2, Real.norm_eq_abs, sq_abs]

private theorem radius_bounds (d : ℕ) (hd : 2 ≤ d) :
    0 < Real.sqrt (d : ℝ) ∧ Real.sqrt (d : ℝ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  have hn : d - 2 < 2 ^ (d - 2) := Nat.lt_two_pow_self
  have hM : (d : ℝ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ 2 ^ (d - 2) + 1 by omega)
  have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Real.sqrt_pos.2 (by linarith), le_trans ?_ hM⟩
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg ((d : ℝ) - 1)]⟩

private theorem normalize_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    ‖x - NormedSpace.normalize y‖ ≤ 2 * ‖x - y‖ := by
  let u := NormedSpace.normalize y
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hy
  have heq : y - u = (‖y‖ - 1) • u := by
    rw [sub_smul, one_smul]
    exact congrArg (· - u) (NormedSpace.norm_smul_normalize y).symm
  have hnear : ‖y - u‖ ≤ ‖x - y‖ := by
    rw [heq, norm_smul, hu, mul_one, Real.norm_eq_abs, ← hx, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  change ‖x - u‖ ≤ _
  calc
    _ = ‖(x - y) + (y - u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - y‖ + ‖y - u‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private theorem normalize_coords {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (NormedSpace.normalize (WithLp.toLp 2 x : E d)) i = x i / norm2 x := by
  rw [NormedSpace.normalize, norm_euclidean, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
    div_eq_mul_inv, mul_comm]

private theorem covering (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : norm2 x = 1) :
    ∃ u ∈ Vsum d, norm2 (x - u) ≤ Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  let m : ℕ := 2 ^ (d - 2) + 1
  let M : ℝ := m
  have hM : 0 < M := by positivity
  obtain ⟨hs, hsM⟩ := radius_bounds d hd
  let X : E d := WithLp.toLp 2 x
  have hX : ‖X‖ = 1 := (norm_euclidean x).trans hx
  let z (i : Fin d) : ℤ := round (M * x i)
  let Z : E d := WithLp.toLp 2 (fun i => (z i : ℝ))
  have hround (i : Fin d) : |M * x i - (z i : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hzbound (i : Fin d) : |z i| ≤ (m : ℤ) := by
    have hxi : |x i| ≤ 1 := by
      have hh := PiLp.norm_apply_le X i
      rw [hX] at hh
      simpa [Real.norm_eq_abs, X, PiLp.toLp_apply] using hh
    have hMX : |M * x i| ≤ M := by
      rw [abs_mul, abs_of_pos hM]
      simpa using mul_le_mul_of_nonneg_left hxi hM.le
    have hl := abs_le.mp (hround i)
    have hb := abs_le.mp hMX
    have hup : (z i : ℝ) < ((m : ℤ) + 1 : ℤ) := by push_cast; change (z i : ℝ) < M + 1; linarith
    have hlo : (((-(m : ℤ) - 1 : ℤ)) : ℝ) < (z i : ℝ) := by
      push_cast
      change -M - 1 < (z i : ℝ)
      linarith
    have hu' : z i < (m : ℤ) + 1 := by exact_mod_cast hup
    have hl' : -(m : ℤ) - 1 < z i := by exact_mod_cast hlo
    exact abs_le.mpr ⟨by omega, by omega⟩
  have herr : ‖M • X - Z‖ ≤ Real.sqrt (d : ℝ) / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hs.le (by norm_num : (0 : ℝ) ≤ 2))).mp
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ), div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ))]
    calc
      _ ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs, smul_eq_mul, X, Z]
        exact pow_le_pow_left₀ (abs_nonneg _) (hround i) _
      _ = _ := by simp; ring
  have hZ : Z ≠ 0 := by
    intro heq
    rw [heq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hX, mul_one] at herr
    change Real.sqrt (d : ℝ) ≤ M at hsM
    linarith
  have hz : z ≠ 0 := by
    intro h
    apply hZ
    ext i
    have hi : z i = 0 := congrFun h i
    change (z i : ℝ) = 0
    simp [hi]
  let U := NormedSpace.normalize Z
  let u : Fin d → ℝ := fun i => U i
  refine ⟨u, ⟨z, box d hd z hzbound, hz, normalize_coords _⟩, ?_⟩
  let Y : E d := M⁻¹ • Z
  have hY : Y ≠ 0 := smul_ne_zero (inv_ne_zero hM.ne') hZ
  have hUY : NormedSpace.normalize Y = U := NormedSpace.normalize_smul_of_pos (inv_pos.mpr hM) Z
  have hxy : X - Y = M⁻¹ • (M • X - Z) := by simp [Y, smul_sub, smul_smul, hM.ne']
  have hdist := normalize_near hX hY
  rw [hUY, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)] at hdist
  have hu : WithLp.toLp 2 u = U := by ext i; rfl
  rw [← norm_euclidean, WithLp.toLp_sub, hu]
  change ‖X - U‖ ≤ Real.sqrt (d : ℝ) / M
  calc
    _ ≤ 2 * (M⁻¹ * ‖M • X - Z‖) := hdist
    _ ≤ 2 * (M⁻¹ * (Real.sqrt (d : ℝ) / 2)) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem isolation (d : ℕ) (hd : 2 ≤ d) (u : Fin d → ℝ) (hu : u ∈ Vsum d) :
    ∃ v ∈ Vsum d, v ≠ u ∧ norm2 (u - v) ≤
      3 * Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  let M : ℝ := ((2 ^ (d - 2) + 1 : ℕ) : ℝ)
  let ε := Real.sqrt (d : ℝ) / M
  obtain ⟨hs, hsM⟩ := radius_bounds d hd
  have hM : 0 < M := by positivity
  have hε : 0 < ε := div_pos hs hM
  have hε₁ : ε ≤ 1 := (div_le_one hM).mpr hsM
  let U : E d := WithLp.toLp 2 u
  have hU : ‖U‖ = 1 := by
    obtain ⟨z, _, hz, hzdef⟩ := hu
    let Z : E d := WithLp.toLp 2 (fun i => (z i : ℝ))
    have hZ : Z ≠ 0 := by
      intro heq
      apply hz
      funext i
      have hi : (z i : ℝ) = 0 := congrArg (fun w : E d => w i) heq
      exact_mod_cast hi
    have hUZ : U = NormedSpace.normalize Z := by
      ext i
      exact (hzdef i).trans (normalize_coords (fun j => (z j : ℝ)) i).symm
    rw [hUZ]
    exact NormedSpace.norm_normalize hZ
  have hdim : 1 < Module.rank ℝ (E d) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa [E, finrank_euclideanSpace_fin] using (show 1 < d by omega)
  -- Distances from U on the sphere include the interval between U and its antipode.
  let S := Metric.sphere (0 : E d) 1
  have hS : IsPreconnected S := isPreconnected_sphere hdim 0 1
  have hmem : U ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hU
  have hneg : -U ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right, norm_neg] using hU
  have hmin : (0 : ℝ) ∈ (fun w : E d => dist U w) '' S := ⟨U, hmem, dist_self _⟩
  have hmax : (2 : ℝ) ∈ (fun w : E d => dist U w) '' S := by
    refine ⟨-U, hneg, ?_⟩
    change dist U (-U) = 2
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ U, norm_smul, hU]
    norm_num
  have himage := hS.image (fun w : E d => dist U w) (continuous_const.dist continuous_id).continuousOn
  obtain ⟨X, hX, hdist⟩ := (isPreconnected_iff_ordConnected.mp himage).out hmin hmax
    (show 2 * ε ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith, by linarith⟩)
  change dist U X = 2 * ε at hdist
  let x : Fin d → ℝ := fun i => X i
  have hxe : WithLp.toLp 2 x = X := by ext i; rfl
  have hx : norm2 x = 1 := by
    rw [← norm_euclidean, hxe]
    simpa [S, Metric.mem_sphere, dist_zero_right] using hX
  obtain ⟨v, hv, hvnear⟩ := covering d hd x hx
  let V : E d := WithLp.toLp 2 v
  have hvdist : dist X V ≤ ε := by
    rw [dist_eq_norm, ← hxe, ← WithLp.toLp_sub, norm_euclidean]
    exact hvnear
  refine ⟨v, hv, ?_, ?_⟩
  · intro heq
    have hVU : V = U := congrArg (WithLp.toLp 2) heq
    rw [hVU, dist_comm, hdist] at hvdist
    linarith
  · rw [← norm_euclidean, WithLp.toLp_sub, ← dist_eq_norm]
    change dist U V ≤ _
    calc
      _ ≤ dist U X + dist X V := dist_triangle _ _ _
      _ ≤ 3 * ε := by linarith
      _ = _ := by dsimp [ε, M]; ring

end OMA.P_mo_360487

theorem OMA.solution : type_of% @OMA.S_mo_360487.main := by
  intro d hd
  exact ⟨OMA.P_mo_360487.box d hd, OMA.P_mo_360487.covering d hd,
    OMA.P_mo_360487.isolation d hd, OMA.P_mo_360487.sharp_bound d,
    OMA.P_mo_360487.sharp_attained d hd⟩
