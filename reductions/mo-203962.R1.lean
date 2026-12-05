import OMAStatements.S_mo_203962

-- Credit: @perturbedmuffin
-- Each cell is an edge of the bipartite graph of rows and columns.
-- Integer edge-color weights at multiplicity d describe fractional colorings
-- with denominator d. All color totals are prescribed before rounding.

namespace OMA.R_mo_203962_R1

open OMA.S_mo_203962

/-- A fractional Ferrers coloring attains a row/column cut bound for each
prefix, with integral nonincreasing color totals. For fixed totals and cuts,
the array constraints are a rational linear feasibility problem. -/
def H1 : Prop :=
  ∀ D : YoungDiagram, ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
    0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
    (∃ w : D.cells → Fin N → ℕ,
        (∀ a, ∑ i, w a i = d) ∧
        (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
        (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
        (∀ i, ∑ a, w a i = d * profile i.val)) ∧
    ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
      ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
        ∑ i ∈ Finset.range k, profile i

/-- Remove a prime factor from the multiplicity of a feasible weighted
coloring, preserving its prescribed integer color totals. The new array may
redistribute the weights among cells and colors. -/
def H2 : Prop :=
  ∀ (D : YoungDiagram) (N : ℕ) (profile : ℕ → ℕ), Antitone profile →
    (∀ i, N ≤ i → profile i = 0) →
    let F := fun d : ℕ => ∃ w : D.cells → Fin N → ℕ,
        (∀ a, ∑ i, w a i = d) ∧
        (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
        (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
        (∀ i, ∑ a, w a i = d * profile i.val)
    ∀ p t : ℕ, p.Prime → 0 < t → F (p*t) → F t

lemma coordinate_capacity {α : Type*} (c v : α → ℕ)
    (h : ∀ a b, c a = c b → v a = v b → a = b) (k r : ℕ) :
    ({a : α | c a < k ∧ v a < r} : Set α).ncard ≤ k*r := by
  have hcap := Set.ncard_le_ncard_of_injOn
      (s := {a : α | c a < k ∧ v a < r}) (t := Set.Iio k ×ˢ Set.Iio r)
      (fun a => (c a, v a)) (fun _ ha => ha)
      (fun x _ y _ ht => h x y (congrArg Prod.fst ht) (congrArg Prod.snd ht))
      ((Set.finite_Iio k).prod (Set.finite_Iio r))
  simpa only [Set.ncard_prod, Set.ncard_Iio_nat] using hcap

lemma prefixCount_le_cut {D : YoungDiagram} {c : D.cells → ℕ} (hc : Proper c) (k r s : ℕ) :
    prefixCount c k ≤ k*(r+s) +
      ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard := by
  let R := {a : D.cells | c a < k ∧ a.val.1 < r}
  let C := {a : D.cells | c a < k ∧ a.val.2 < s}
  let E := {a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2}
  have hR : R.ncard ≤ k*r := by
    apply coordinate_capacity c (fun a => a.val.1) _ k r
    intro a b hcol heq
    by_contra hne
    exact hc a b hne (Or.inl heq) hcol
  have hC : C.ncard ≤ k*s := by
    apply coordinate_capacity c (fun a => a.val.2) _ k s
    intro a b hcol heq
    by_contra hne
    exact hc a b hne (Or.inr heq) hcol
  have hsub : {a : D.cells | c a < k} ⊆ (R ∪ C) ∪ E := by
    intro a ha
    by_cases hr : a.val.1 < r
    · exact Or.inl (Or.inl ⟨ha,hr⟩)
    by_cases hs : a.val.2 < s
    · exact Or.inl (Or.inr ⟨ha,hs⟩)
    exact Or.inr ⟨le_of_not_gt hr,le_of_not_gt hs⟩
  change _ ≤ k*(r+s)+E.ncard
  calc
    prefixCount c k ≤ ((R ∪ C) ∪ E).ncard := Set.ncard_le_ncard hsub
    _ ≤ (R ∪ C).ncard + E.ncard := Set.ncard_union_le _ _
    _ ≤ (R.ncard + C.ncard) + E.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ k*(r+s)+E.ncard := by rw [Nat.mul_add]; omega

lemma pair_sum_le {α : Type*} (S : Finset α) (f : α → ℕ) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : f a + f b ≤ ∑ i ∈ S, f i := by
  classical
  have hsub : ({a,b} : Finset α) ⊆ S := by simpa [Finset.insert_subset_iff] using And.intro ha hb
  simpa [hne] using Finset.sum_le_sum_of_subset (f := f) hsub

lemma extract_coloring {D : YoungDiagram} {N : ℕ} (w : D.cells → Fin N → ℕ) (p : ℕ → ℕ)
    (hp : ∀ i, N ≤ i → p i = 0)
    (hcell : ∀ a, (∑ i, w a i) = 1)
    (hrow : ∀ r i, (∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i) ≤ 1)
    (hcol : ∀ s i, (∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i) ≤ 1)
    (htotal : ∀ i : Fin N, (∑ a, w a i) = p i.val) :
    ∃ c : D.cells → ℕ, Proper c ∧ ∀ j, frequency c j = p j := by
  classical
  have hex (a : D.cells) : ∃ i, 0 < w a i := by
    by_contra! h
    have hh : ∀ i, w a i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simpa [hh] using hcell a
  choose u hu using hex
  have hval (a : D.cells) : w a (u a) = 1 := by
    have hle : w a (u a) ≤ ∑ i, w a i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (w a i)) (Finset.mem_univ _)
    have := hcell a
    have := hu a
    omega
  have heq (a : D.cells) (i : Fin N) : w a i = if (u a).val = i.val then 1 else 0 := by
    by_cases hj : (u a).val = i.val
    · rw [if_pos hj, ← Fin.ext hj]
      exact hval a
    · rw [if_neg hj]
      have hne : u a ≠ i := fun h => hj (congrArg Fin.val h)
      have hle := pair_sum_le Finset.univ (w a) (Finset.mem_univ _) (Finset.mem_univ _) hne
      rw [hval, hcell] at hle
      omega
  let c : D.cells → ℕ := fun a => (u a).val
  refine ⟨c, ?_, ?_⟩
  · intro a b hab hpos hc
    have hcolor : u a = u b := Fin.ext hc
    have hua := hval a
    have hub : w b (u a) = 1 := hcolor ▸ hval b
    rcases hpos with hr | hs
    · let T := Finset.univ.filter (fun t : D.cells => t.val.1 = a.val.1)
      have h₂ := pair_sum_le T (fun t => w t (u a)) (a := a) (b := b) (by simp [T]) (by simp [T,hr]) hab
      have h₁ := hrow a.val.1 (u a)
      change T.sum (fun t => w t (u a)) ≤ 1 at h₁
      omega
    · let T := Finset.univ.filter (fun t : D.cells => t.val.2 = a.val.2)
      have h₂ := pair_sum_le T (fun t => w t (u a)) (a := a) (b := b) (by simp [T]) (by simp [T,hs]) hab
      have h₁ := hcol a.val.2 (u a)
      change T.sum (fun t => w t (u a)) ≤ 1 at h₁
      omega
  · intro j
    have hf : frequency c j = ∑ a, if c a = j then 1 else 0 := by
      simp [frequency, Set.ncard_eq_toFinset_card', Finset.sum_boole]
    rw [hf]
    by_cases hj : j < N
    · let i : Fin N := ⟨j,hj⟩
      simpa only [heq,c,i] using htotal i
    · have hne (a : D.cells) : c a ≠ j := Nat.ne_of_lt (lt_of_lt_of_le (u a).isLt (le_of_not_gt hj))
      simp [hne,hp j (le_of_not_gt hj)]

theorem prefixCount_eq_sum_frequency {D : YoungDiagram} (c : D.cells → ℕ) (k : ℕ) :
    prefixCount c k = ∑ i ∈ Finset.range k, frequency c i := by
  induction k with
  | zero => simp [prefixCount]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold prefixCount frequency
    have heq : {x : D.cells | c x < k+1} =
        {x : D.cells | c x < k} ∪ {x : D.cells | c x = k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [heq]
    apply Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)
    rw [Set.disjoint_left]
    exact fun x hx hy => (show c x < k from hx).ne (show c x = k from hy)

theorem main : H1 → H2 → type_of% @OMA.S_mo_203962.main := by
  classical
  intro hfrac hround D
  obtain ⟨N, d, profile, hd, hanti, hend, hweights, hcuts⟩ := hfrac D
  let F := fun d : ℕ => ∃ w : D.cells → Fin N → ℕ,
        (∀ a, ∑ i, w a i = d) ∧
        (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
        (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
        (∀ i, ∑ a, w a i = d * profile i.val)
  have descend (b : ℕ) : 0 < b → F b → F 1 := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb hF
      by_cases h1 : b = 1
      · simpa [h1] using hF
      obtain ⟨p, hp, t, hbt⟩ := Nat.exists_prime_and_dvd h1
      have ht : 0 < t := by by_contra! hh; simp_all
      have hlt : t < b := by have := hp.two_le; nlinarith
      exact ih t hlt ht (hround D N profile hanti hend p t hp ht (hbt ▸ hF))
  obtain ⟨w, he, hr, hc, hm⟩ := descend d hd hweights
  obtain ⟨color, hproper, hfreq⟩ := extract_coloring w profile hend he hr hc
    (fun i => by simpa only [one_mul] using hm i)
  refine ⟨color, hproper, ?_, ?_⟩
  · exact (funext hfreq).symm ▸ hanti
  · intro other hother _ k
    obtain ⟨r,s, hcut⟩ := hcuts k
    calc
      prefixCount other k ≤ _ := prefixCount_le_cut hother k r s
      _ ≤ ∑ i ∈ Finset.range k, profile i := hcut
      _ = prefixCount color k := by rw [prefixCount_eq_sum_frequency]; simp only [hfreq]

end OMA.R_mo_203962_R1
