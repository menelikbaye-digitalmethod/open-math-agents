import OMAStatements.S_mo_382396

namespace OMA.S_mo_382396

open Finset

private def toggle (k : Coord) (s : Coord → Bool) : Coord → Bool :=
  fun i => if i = k then !(s i) else s i

private def reflect (k : Coord) (x : Vec) : Vec :=
  fun i => if i = k then -x i else x i

private theorem toggle_twice (k : Coord) : Function.Involutive (toggle k) := by
  intro s
  funext i
  by_cases h : i = k <;> simp [toggle, h]

private theorem reflect_twice (k : Coord) : Function.Involutive (reflect k) := by
  intro x
  funext i
  by_cases h : i = k <;> simp [reflect, h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem signProduct_toggle (k : Coord) (s : Coord → Bool) :
    signProduct (toggle k s) = -signProduct s := by
  have hk : k ∈ (univ : Finset Coord) := mem_univ k
  unfold signProduct
  rw [← prod_erase_mul _ (fun i => sign (toggle k s i)) hk,
    ← prod_erase_mul _ (fun i => sign (s i)) hk]
  have he : ∏ i ∈ (univ : Finset Coord).erase k, sign (toggle k s i) =
      ∏ i ∈ (univ : Finset Coord).erase k, sign (s i) :=
    prod_congr rfl fun i hi => by simp [toggle, (mem_erase.mp hi).1]
  rw [he]
  simp [toggle, sign_not]

private theorem signProduct_cases (s : Coord → Bool) : signProduct s = 1 ∨ signProduct s = -1 := by
  have h : signProduct s * signProduct s = 1 := by
    unfold signProduct
    rw [← prod_mul_distrib]
    calc
      (∏ i, sign (s i) * sign (s i)) = ∏ _ : Coord, (1 : ℝ) :=
        prod_congr rfl fun i _ => by cases s i <;> norm_num [sign]
      _ = 1 := prod_const_one
  have hz : (signProduct s - 1) * (signProduct s + 1) = 0 := by
    calc (signProduct s - 1) * (signProduct s + 1) = signProduct s * signProduct s - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_iff_add_eq_zero.mpr

private theorem dot_reflect (k : Coord) (u v : Vec) :
    dot u (reflect k v) = dot (reflect k u) v := by
  unfold dot
  exact sum_congr rfl fun i _ => by by_cases h : i = k <;> simp [reflect, h]

private theorem reflect_coordinateRoot (k a b : Coord) (c d : Bool) :
    reflect k (coordinateRoot (a, b, c, d)) =
      coordinateRoot (a, b, (if a = k then !c else c), (if b = k then !d else d)) := by
  funext i
  by_cases ha : i = a
  · subst i
    by_cases h : a = k <;> simp [coordinateRoot, reflect, h, sign_not]
  · by_cases hb : i = b
    · subst i
      by_cases h : b = k
      · subst h; simp [coordinateRoot, reflect, ha, sign_not]
      · simp [coordinateRoot, reflect, ha, h]
    · simp [coordinateRoot, reflect, ha, hb]

private theorem reflect_coordinateRoots (k : Coord) (r : Vec) :
    r ∈ coordinateRoots → reflect k r ∈ coordinateRoots := by
  classical
  simp only [coordinateRoots, mem_image, mem_filter, mem_univ, true_and]
  rintro ⟨⟨a, b, c, d⟩, hab, rfl⟩
  exact ⟨(a, b, (if a = k then !c else c), (if b = k then !d else d)),
    hab, (reflect_coordinateRoot k a b c d).symm⟩

private theorem coordinateSum_reflect (k : Coord) (x : Vec) :
    (∑ r ∈ coordinateRoots, Real.exp (dot r (reflect k x))) =
      ∑ r ∈ coordinateRoots, Real.exp (dot r x) := by
  let e : Vec ≃ Vec := ⟨reflect k, reflect k, reflect_twice k, reflect_twice k⟩
  apply sum_equiv e
  · intro r
    change r ∈ coordinateRoots ↔ reflect k r ∈ coordinateRoots
    exact ⟨reflect_coordinateRoots k r, fun h => by
      simpa only [reflect_twice k r] using reflect_coordinateRoots k (reflect k r) h⟩
  · intro r _
    exact congrArg Real.exp (dot_reflect k r x)

private theorem roots_disjoint : Disjoint coordinateRoots signRoots := by
  classical
  refine disjoint_left.mpr ?_
  intro r hr hs
  obtain ⟨⟨a, b, c, d⟩, _, rfl⟩ := mem_image.mp hr
  obtain ⟨s, _, he⟩ := mem_image.mp hs
  have ht := congrFun he a
  change sign (s a) = (if a = a then 2 * sign c else _) at ht
  cases hc : c <;> cases hsa : s a <;> norm_num [sign, hc, hsa] at ht

private theorem signVector_injective : Function.Injective (fun (s : Coord → Bool) i => sign (s i)) := by
  intro s t h
  funext i
  have he := congrFun h i
  change sign (s i) = sign (t i) at he
  cases hs : s i <;> cases ht : t i <;> (simp [sign, hs, ht] at he ⊢; try linarith)

private theorem signSum (x : Vec) :
    (∑ r ∈ signRoots, Real.exp (dot r x)) =
      ∑ s : Coord → Bool, if signProduct s = 1 then Real.exp (dot (fun i => sign (s i)) x) else 0 := by
  classical
  unfold signRoots
  rw [sum_image signVector_injective.injOn, sum_filter]

private theorem signSum_reflect (k : Coord) (x : Vec) :
    (∑ r ∈ signRoots, Real.exp (dot r (reflect k x))) =
      ∑ s : Coord → Bool, if signProduct s = -1 then Real.exp (dot (fun i => sign (s i)) x) else 0 := by
  classical
  rw [signSum]
  let e : (Coord → Bool) ≃ (Coord → Bool) :=
    ⟨toggle k, toggle k, toggle_twice k, toggle_twice k⟩
  conv_lhs => rw [← e.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  change (if signProduct (toggle k s) = 1 then Real.exp (dot (fun i => sign (toggle k s i)) (reflect k x)) else 0) = _
  have hvector : (fun i => sign (toggle k s i)) = reflect k (fun i => sign (s i)) := by
    funext i
    by_cases h : i = k <;> simp [toggle, reflect, h, sign_not]
  simp only [signProduct_toggle, neg_eq_iff_eq_neg, hvector, dot_reflect]
  rw [reflect_twice]

private noncomputable def potential (x : Vec) : ℝ := ∑ r ∈ roots, Real.exp (dot r x)

private theorem potential_invariant (x : Vec) (g : Vec ≃ₗ[ℝ] Vec)
    (hg : ∀ u v, dot (g u) (g v) = dot u v) (hr : roots.map g.toEquiv.toEmbedding = roots) :
    potential (g x) = potential x := by
  unfold potential
  conv_lhs => rw [← hr, sum_map]
  exact sum_congr rfl fun r _ => congrArg Real.exp (hg r x)

private theorem potential_difference (k : Coord) (x : Vec) :
    potential x - potential (reflect k x) =
      ∏ i, (Real.exp (x i) - Real.exp (-x i)) := by
  classical
  unfold potential roots
  rw [sum_union roots_disjoint, sum_union roots_disjoint, coordinateSum_reflect,
    add_sub_add_left_eq_sub, signSum, signSum_reflect, ← sum_sub_distrib]
  calc
    _ = ∑ s : Coord → Bool, signProduct s * Real.exp (dot (fun i => sign (s i)) x) := by
      apply sum_congr rfl
      intro s _
      rcases signProduct_cases s with h | h <;> norm_num [h]
    _ = ∑ s : Coord → Bool, ∏ i, sign (s i) * Real.exp (sign (s i) * x i) := by
      apply sum_congr rfl
      intro s _
      rw [signProduct, dot, Real.exp_sum, prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Coord) (b : Bool) => sign b * Real.exp (sign b * x i))]
      apply prod_congr rfl
      intro i _
      rw [show (univ : Finset Bool) = {false, true} by decide]
      simp [sign, sub_eq_add_neg]

private theorem allCoords_ne_zero_of_split (x : Vec)
    (hsplit : ∃ y, BC8Orbit x y ∧ ¬ D8Orbit x y) : ∀ i, x i ≠ 0 := by
  obtain ⟨y, ⟨p, s, hy⟩, hd⟩ := hsplit
  intro i hi
  rcases signProduct_cases s with h | h
  · exact hd ⟨p, s, h, hy⟩
  · let j := p.symm i
    apply hd
    refine ⟨p, toggle j s, by rw [signProduct_toggle, h, neg_neg], ?_⟩
    intro k
    by_cases hk : k = j
    · subst k
      have hj : x (p j) = 0 := by simpa [j] using hi
      simp [hy j, hj]
    · simpa [toggle, hk] using hy k

private theorem reflect_in_BC8Orbit (k : Coord) (x : Vec) : BC8Orbit x (reflect k x) := by
  refine ⟨Equiv.refl _, fun i => decide (i = k), ?_⟩
  intro i
  by_cases h : i = k <;> simp [reflect, sign, h]

end OMA.S_mo_382396

open OMA.S_mo_382396 in
theorem OMA.solution : type_of% @OMA.S_mo_382396.main := by
  intro x hsplit hall
  obtain ⟨g, hg, hr, hx⟩ := hall _ (reflect_in_BC8Orbit 0 x)
  have h := potential_invariant x g hg hr
  rw [hx] at h
  have hp := potential_difference 0 x
  rw [h, sub_self] at hp
  apply (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun he =>
    allCoords_ne_zero_of_split x hsplit i
      (CharZero.eq_neg_self_iff.mp (Real.exp_injective he))) hp.symm
