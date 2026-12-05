import OMAStatements.S_mo_235776

open OMA.S_mo_235776 Filter Topology

namespace HullComparisons

private theorem edge_bound (n : ℕ) (p : Fin n → Point) (size : Point → Point → Point → ℝ)
    (g : SimpleGraph (Fin n)) (rule : pruned p size g) : 3 * edgeCount g ≤ n ^ 2 := by
  classical
  have free : g.CliqueFree 4 := by
    by_contra hn
    let e := SimpleGraph.topEmbeddingOfNotCliqueFree hn
    obtain ⟨σ, _, _, missing⟩ := rule e.toEmbedding
    exact missing (e.map_rel_iff.mpr (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)))
  have bound := (SimpleGraph.isTuranMaximal_turanGraph (n := n) (r := 3) (by decide)).2 free
  have sizeBound := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := 3)
  change 3 * g.edgeFinset.card ≤ n ^ 2
  omega

private theorem certificate (a b c d : Point) :
    sideCertificate a b c d = 4 * turn a b c * turn a b d := by
  have sqLen (p q : Point) :
      length p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [sideCertificate, sqLen, turn]
  ring

private theorem positive_length (x y : Point) : 0 < length x y ↔ x ≠ y := by
  constructor
  · intro h eq
    subst y
    simp [length] at h
  · intro h
    apply Real.sqrt_pos.mpr
    by_contra! hsq
    have h₁ : x.1 = y.1 := by nlinarith [sq_nonneg (x.2 - y.2), sq_nonneg (x.1 - y.1)]
    have h₂ : x.2 = y.2 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    exact h (Prod.ext h₁ h₂)

private theorem hull_test (n : ℕ) (p : Fin n → Point) (a b : Fin n) :
    hullSide p a b ↔ numericalSide p a b := by
  let f (i : Fin n) := turn (p a) (p b) (p i)
  unfold hullSide numericalSide
  simp only [positive_length, certificate]
  change (p a ≠ p b ∧ ((∀ i, 0 ≤ f i) ∨ ∀ i, f i ≤ 0) ∧ _) ↔
    (p a ≠ p b ∧ (∀ i j, 0 ≤ 4 * f i * f j) ∧ _)
  have diag (i : Fin n) : 4 * f i * f i = 0 ↔ f i = 0 := by simp
  constructor
  · rintro ⟨hne, side, ends⟩
    refine ⟨hne, ?_, fun k hk => ends k ((diag k).mp hk)⟩
    intro i j
    rcases side with side | side
    · exact mul_nonneg (mul_nonneg (by norm_num) (side i)) (side j)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (side i)) (side j)
  · rintro ⟨hne, products, ends⟩
    refine ⟨hne, ?_, fun k hk => ends k ((diag k).mpr hk)⟩
    by_cases nonneg : ∀ i, 0 ≤ f i
    · exact Or.inl nonneg
    · push Not at nonneg
      obtain ⟨i, hi⟩ := nonneg
      right
      intro j
      by_contra! hj
      exact (not_lt_of_ge (products i j))
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi) hj)

private def rowX (i : ℕ) : ℚ := ((i + 1 : ℚ) - 1 / (i + 1)) / 2
private def rowRadius (i : ℕ) : ℚ := ((i + 1 : ℚ) + 1 / (i + 1)) / 2

private theorem rowMono : StrictMono rowX := by
  intro i j hij
  have lt : (i : ℚ) < j := by exact_mod_cast hij
  have hi : (0 : ℚ) < i + 1 := by positivity
  have inv := one_div_le_one_div_of_le hi (show (i : ℚ) + 1 ≤ j + 1 by linarith)
  unfold rowX
  linarith

private theorem radius_eq (i : ℕ) :
    Real.sqrt (((rowX i : ℚ) : ℝ) ^ 2 + 1) = (rowRadius i : ℚ) := by
  have den : (i : ℝ) + 1 ≠ 0 := by positivity
  have hr : 0 ≤ ((rowRadius i : ℚ) : ℝ) := by
    unfold rowRadius
    push_cast
    positivity
  rw [← Real.sqrt_sq hr]
  apply congrArg Real.sqrt
  unfold rowX rowRadius
  push_cast
  field_simp
  ring

private def picture {n : ℕ} (h : ℝ) : Label n → Point
  | .peak => (0, 1)
  | .moving => (1, h)
  | .row i => ((rowX i.val : ℚ), 0)

private theorem picture_injective {n : ℕ} {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (picture (n := n) h) := by
  intro i j eq
  cases i with
  | peak => cases j <;> simp_all [picture]
  | moving => cases j <;> simp_all [picture]
  | row i =>
    cases j with
    | peak => simp [picture] at eq
    | moving => simp_all [picture, eq_comm]
    | row j =>
      have hr : ((rowX i.val : ℚ) : ℝ) = ((rowX j.val : ℚ) : ℝ) := congrArg Prod.fst eq
      have hq : rowX i.val = rowX j.val := by
        exact_mod_cast hr
      exact congrArg Label.row (Fin.ext (rowMono.injective hq))

private abbrev special {n : ℕ} : Sym2 (Label n) := s(.peak, .moving)

private theorem special_length {n : ℕ} :
    edgeLength (picture (n := n) 0) special = Real.sqrt 2 := by
  norm_num [edgeLength, special, picture, length]

private theorem other_even {n : ℕ} (e : Sym2 (Label n)) (he : e ≠ special) (h : ℝ) :
    edgeLength (picture (-h)) e = edgeLength (picture h) e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    cases i <;> cases j <;>
      simp_all [edgeLength, special, picture, length]

private theorem length_swap (a b : Point) : length a b = length b a := by
  unfold length
  apply congrArg Real.sqrt
  ring

private theorem flat_length (x y : ℚ) :
    length ((x : ℝ), 0) ((y : ℝ), 0) = ((|x - y| : ℚ) : ℝ) := by
  simp [length, Real.sqrt_sq_eq_abs]

private theorem peak_row (i : ℕ) :
    length (0, 1) ((rowX i : ℚ), 0) = ((rowRadius i : ℚ) : ℝ) := by
  simpa [length] using radius_eq i

private theorem other_rational {n : ℕ} (e : Sym2 (Label n)) (he : e ≠ special) :
    ∃ r : ℚ, edgeLength (picture 0) e = r := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    change ∃ r : ℚ, length (picture 0 i) (picture 0 j) = r
    cases i <;> cases j
    · exact ⟨0, by norm_num [picture, length]⟩
    · exact (he rfl).elim
    · exact ⟨_, peak_row _⟩
    · exact (he (Sym2.eq_swap)).elim
    · exact ⟨0, by norm_num [picture, length]⟩
    · rename_i j
      exact ⟨|1 - rowX j.val|, by simpa [picture] using flat_length 1 (rowX j.val)⟩
    · rename_i i
      exact ⟨_, (length_swap _ _).trans (peak_row i.val)⟩
    · rename_i i
      exact ⟨|rowX i.val - 1|, by simpa [picture] using flat_length (rowX i.val) 1⟩
    · exact ⟨_, flat_length _ _⟩

private theorem total_continuous {n : ℕ} (s : Finset (Sym2 (Label n))) :
    Continuous (fun h => total (picture h) s) := by
  unfold total
  apply continuous_finsetSum
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    cases i <;> cases j <;> simp only [edgeLength, Sym2.lift_mk, picture, length] <;> fun_prop

private def rest {n : ℕ} (s : Finset (Sym2 (Label n))) := s.erase special

private theorem rest_even {n : ℕ} (s : Finset (Sym2 (Label n))) (h : ℝ) :
    total (picture (-h)) (rest s) = total (picture h) (rest s) := by
  apply Finset.sum_congr rfl
  intro e he
  exact other_even e (Finset.ne_of_mem_erase he) h

private theorem rest_rational {n : ℕ} (s : Finset (Sym2 (Label n))) :
    ∃ r : ℚ, total (picture 0) (rest s) = r := by
  classical
  have h : ∀ e ∈ rest s, ∃ r : ℚ, edgeLength (picture 0) e = r :=
    fun e he => other_rational e (Finset.ne_of_mem_erase he)
  choose f hf using h
  refine ⟨∑ e ∈ (rest s).attach, f e.val e.property, ?_⟩
  push_cast
  unfold total
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun e _ => hf e.val e.property

private theorem split_total {n : ℕ} (s : Finset (Sym2 (Label n))) (h : ℝ) :
    total (picture h) s = total (picture h) (rest s) +
      (if special ∈ s then edgeLength (picture (n := n) h) special else 0) := by
  by_cases hs : special ∈ s
  · rw [if_pos hs]
    exact (s.sum_erase_add (edgeLength (picture h)) hs).symm
  · simp [rest, hs]

private theorem distinct_at_zero {n : ℕ} (s t : Finset (Sym2 (Label n)))
    (hs : special ∈ s) (ht : special ∉ t) :
    total (picture 0) s ≠ total (picture 0) t := by
  obtain ⟨a, ha⟩ := rest_rational s
  obtain ⟨b, hb⟩ := rest_rational t
  rw [split_total s, split_total t, if_pos hs, if_neg ht, add_zero, special_length, ha, hb]
  intro eq
  apply irrational_sqrt_two
  exact ⟨b - a, by push_cast; linarith⟩

private theorem stable_comparison {n : ℕ} (s t : Finset (Sym2 (Label n))) :
    ∀ᶠ h : ℝ in 𝓝 0,
      (total (picture (-h)) s ≤ total (picture (-h)) t ↔
        total (picture h) s ≤ total (picture h) t) := by
  have separated (u v : Finset (Sym2 (Label n)))
      (hlt : total (picture 0) u < total (picture 0) v) :
      ∀ᶠ h : ℝ in 𝓝 0, total (picture (-h)) u < total (picture (-h)) v ∧
        total (picture h) u < total (picture h) v := by
    have pos := (total_continuous u).continuousAt.tendsto.eventually_lt
      (total_continuous v).continuousAt.tendsto hlt
    have neg : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    exact (neg.eventually pos).and pos
  by_cases same : (special ∈ s ↔ special ∈ t)
  · filter_upwards with h
    rw [split_total s (-h), split_total t (-h), split_total s h, split_total t h,
      rest_even s, rest_even t]
    by_cases hs : special ∈ s
    · simp [hs, same.mp hs]
    · have ht : special ∉ t := fun ht => hs (same.mpr ht)
      simp [hs, ht]
  · have ne : total (picture 0) s ≠ total (picture 0) t := by
      by_cases hs : special ∈ s
      · exact distinct_at_zero s t hs (fun ht => same ⟨fun _ => ht, fun _ => hs⟩)
      · exact (distinct_at_zero t s (by tauto) hs).symm
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · filter_upwards [separated s t hlt] with h hh using ⟨fun _ => hh.2.le, fun _ => hh.1.le⟩
    · filter_upwards [separated t s hgt] with h hh using
        ⟨fun x => (not_le_of_gt hh.1 x).elim, fun x => (not_le_of_gt hh.2 x).elim⟩

private theorem construction (n : ℕ) :
    ∃ p q : Label n → Point,
      Function.Injective p ∧ Function.Injective q ∧
      (∀ s t : Finset (Sym2 (Label n)), total p s ≤ total p t ↔ total q s ≤ total q t) ∧
      (∀ k, k ≠ .row 0 → k ≠ .moving → 0 < turn (p (.row 0)) (p .moving) (p k)) ∧
      (∃ i j, turn (q (.row 0)) (q .moving) (q i) < 0 ∧
        0 < turn (q (.row 0)) (q .moving) (q j)) := by
  have allPairs : ∀ᶠ h : ℝ in 𝓝 0, ∀ s t : Finset (Sym2 (Label n)),
      total (picture (-h)) s ≤ total (picture (-h)) t ↔
        total (picture h) s ≤ total (picture h) t :=
    Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr fun t => stable_comparison s t
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp allPairs
  let h := δ / 2
  have hp : 0 < h := by dsimp [h]; linarith
  have hd : dist h 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; dsimp [h]; linarith
  have zeroX : rowX 0 = 0 := by norm_num [rowX]
  have xpos (i : Fin (n + 2)) (hi : i ≠ 0) : 0 < ((rowX i.val : ℚ) : ℝ) := by
    have hi' : 0 < i.val := Nat.pos_of_ne_zero fun eq => hi (Fin.ext eq)
    exact_mod_cast zeroX ▸ rowMono hi'
  refine ⟨picture (-h), picture h, picture_injective (neg_ne_zero.mpr hp.ne'),
    picture_injective hp.ne', hnear hd, ?_, ?_⟩
  · intro k hk hm
    cases k with
    | peak => simp [picture, turn, zeroX]
    | moving => exact (hm rfl).elim
    | row i =>
      have hx := xpos i (fun eq => hk (congrArg Label.row eq))
      simp [picture, turn, zeroX, hp, hx]
  · refine ⟨.row 1, .peak, ?_, ?_⟩
    · have hx : 0 < rowX 1 := by norm_num [rowX]
      simp [picture, turn, zeroX, hp, hx]
    · simp [picture, turn, zeroX]

end HullComparisons

theorem OMA.solution : type_of% @OMA.S_mo_235776.main := by
  exact ⟨HullComparisons.edge_bound, HullComparisons.certificate,
    HullComparisons.hull_test, HullComparisons.construction⟩
