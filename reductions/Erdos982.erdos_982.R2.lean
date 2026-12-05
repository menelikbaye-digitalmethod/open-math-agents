import FormalConjectures.ErdosProblems.«982»

-- Reduction Erdos982.erdos_982.R2
-- Credit: @aptimass

/-!
# Two-vertex deletion for Erdős Problem 982

In a smallest failing polygon with `2 * k + 2` vertices, every deletion of two
vertices preserves all the radii at some surviving vertex with exactly `k`
radii. Each such vertex can witness at most `b.choose 2 - d` deletions, where
`b` counts its neighbors at repeated radii and `d` counts its two-point shells.
If one of these vertices has no singleton shell, its shell sizes are forced.
-/

namespace OMA.R_Erdos982_erdos_982_R2

open EuclideanGeometry Finset

private noncomputable def radii {n : ℕ} (p : Fin n → ℝ²) (s : Finset (Fin n)) (v : Fin n) :=
  (s.erase v).image (fun j => dist (p v) (p j))

private noncomputable def shell {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) (r : ℝ) :=
  (univ.erase v).filter (fun j => dist (p v) (p j) = r)

/-- Neighbors whose distance from the observer occurs more than once. -/
private noncomputable def repeatedNeighbors {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :=
  (univ.erase v).filter (fun j => 2 ≤ (shell p v (dist (p v) (p j))).card)

/-- Radii occurring at exactly two neighbors. -/
private noncomputable def doubleRadii {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :=
  (radii p univ v).filter (fun r => (shell p v r).card = 2)

/-- If every maximizer has a singleton shell, find a pair whose deletion
removes a whole shell at every surviving maximizer. Only polygons passing
the necessary lower bound on the number of witnessed pairs enter this case. -/
def H1 : Prop := ∀ n k : ℕ, n = 2 * k + 2 → 1 ≤ k → ∀ p : Fin n → ℝ²,
    Function.Injective p → IsCcwConvexPolygon p →
    let D := fun v => (univ.erase v).image (fun j => dist (p v) (p j))
    let C := fun v r => (univ.erase v).filter (fun j => dist (p v) (p j) = r)
    let M := univ.filter (fun v => (D v).card = k)
    let B := fun v => (univ.erase v).filter (fun j => 2 ≤ (C v (dist (p v) (p j))).card)
    let pairs := fun v => ((D v).filter (fun r => (C v r).card = 2)).card
    (∀ v, (D v).card ≤ k) → 3 ≤ M.card →
    n.choose 2 ≤ ∑ v ∈ M, ((B v).card.choose 2 - pairs v) →
    (∀ v, (D v).card = k → ∃ r, (C v r).card = 1) →
    ∃ t : Finset (Fin n), t.card = 2 ∧ ∀ v ∉ t, (D v).card = k →
      ∃ r ∈ D v, C v r ⊆ t

/-- The geometric case of a vertex with one three-point distance class
and two points in each of its other nonempty distance classes. -/
def H2 : Prop := ∀ n k : ℕ, n = 2 * k + 2 → 1 ≤ k → ∀ p : Fin n → ℝ²,
    Function.Injective p → IsCcwConvexPolygon p → ∀ v r,
    let D := fun w => (univ.erase w).image (fun j => dist (p w) (p j))
    let C := fun d => (univ.erase v).filter (fun j => dist (p v) (p j) = d)
    (C r).card = 3 → (∀ d ∈ D v, d ≠ r → (C d).card = 2) →
    ∃ w, k + 1 ≤ (D w).card

section

private theorem mem_radii {n : ℕ} {p : Fin n → ℝ²} {s : Finset (Fin n)} {v : Fin n} {r : ℝ} :
    r ∈ radii p s v ↔ ∃ j ∈ s, j ≠ v ∧ dist (p v) (p j) = r := by
  simp only [radii, mem_image, mem_erase]
  grind

private theorem radii_subset {n : ℕ} {p : Fin n → ℝ²} (s : Finset (Fin n)) (v : Fin n) :
    radii p s v ⊆ radii p univ v := by
  intro d hd
  obtain ⟨j, _, hj, he⟩ := mem_radii.mp hd
  exact mem_radii.mpr ⟨j, mem_univ _, hj, he⟩

private theorem one_triple {n k : ℕ} (hn : n = 2 * k + 2) (p : Fin n → ℝ²) (v : Fin n)
    (hc : (radii p univ v).card = k) (hs : ∀ r, (shell p v r).card ≠ 1) :
    ∃ r, (shell p v r).card = 3 ∧ ∀ d ∈ radii p univ v, d ≠ r → (shell p v d).card = 2 := by
  classical
  let s := radii p univ v
  let f := fun r => (shell p v r).card
  have hi : ∀ r ∈ s, 2 ≤ f r := by
    intro r hr
    obtain ⟨j, _, hj, he⟩ := mem_radii.mp hr
    have hm : j ∈ shell p v r := by simpa [shell, hj] using he
    have hp : 0 < f r := card_pos.mpr ⟨j, hm⟩
    have := hs r
    change f r ≠ 1 at this
    omega
  have hsum : ∑ r ∈ s, f r = 2 * k + 1 := by
    change (∑ r ∈ s, ((univ.erase v).filter (fun j => dist (p v) (p j) = r)).card) = _
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    · simp [card_erase_of_mem, hn]
    · intro j hj
      exact mem_image_of_mem _ hj
  let g := fun r => f r - 2
  have hsplit : ∑ r ∈ s, f r = ∑ r ∈ s, (g r + 2) :=
    sum_congr rfl (fun r hr => by dsimp [g]; have := hi r hr; omega)
  rw [sum_add_distrib] at hsplit
  have hsc : s.card = k := hc
  simp [hsc] at hsplit
  have hg : ∑ r ∈ s, g r = 1 := by omega
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ s, g a ≠ 0 := by
    by_contra! h
    have := sum_eq_zero h
    omega
  have hga := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) ha
  have hrest := sum_erase_add s g ha
  have he : ∑ r ∈ s.erase a, g r = 0 := by omega
  have hz := (sum_eq_zero_iff_of_nonneg (f := g) (fun _ _ => Nat.zero_le _)).mp he
  refine ⟨a, ?_, ?_⟩
  · change f a = 3
    change f a - 2 ≠ 0 at ha'
    change f a - 2 ≤ _ at hga
    omega
  · intro d hd hda
    have hzero := hz d (mem_erase.mpr ⟨hda, hd⟩)
    change f d - 2 = 0 at hzero
    change f d = 2
    have := hi d hd
    omega

private theorem restrict_witness {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hcc : IsCcwConvexPolygon p) (s : Finset (Fin n))
    (ih : ∀ q : Fin s.card → ℝ², Function.Injective q → IsCcwConvexPolygon q →
      ∃ w, s.card / 2 ≤ (radii q univ w).card) :
    ∃ v ∈ s, s.card / 2 ≤ (radii p s v).card := by
  let e := s.orderEmbOfFin rfl
  obtain ⟨w, hw⟩ := ih (p ∘ e) (hp.comp e.injective)
    (fun _ _ _ hij hjk => hcc (e.strictMono hij) (e.strictMono hjk))
  refine ⟨e w, s.orderEmbOfFin_mem rfl w, hw.trans (card_le_card ?_)⟩
  intro r hr
  obtain ⟨j, _, hj, he⟩ := mem_radii.mp hr
  exact mem_radii.mpr ⟨e j, s.orderEmbOfFin_mem rfl j, fun h => hj (e.injective h), he⟩

/-- Count all possible two-vertex deletions by their surviving observers.
For each observer, exclude singleton neighbors and each whole doubleton shell. -/
private theorem count_pairs {n k : ℕ} (p : Fin n → ℝ²)
    (survive : ∀ t : Finset (Fin n), t.card = 2 →
      ∃ v ∉ t, (radii p univ v).card = k ∧ radii p tᶜ v = radii p univ v) :
    n.choose 2 ≤ ∑ v ∈ univ.filter (fun v => (radii p univ v).card = k),
      ((repeatedNeighbors p v).card.choose 2 - (doubleRadii p v).card) := by
  classical
  let centers := univ.filter (fun v => (radii p univ v).card = k)
  let pairs := fun v => powersetCard 2 (repeatedNeighbors p v)
  let forbidden := fun v => (doubleRadii p v).image (shell p v)
  have shell_info {v : Fin n} {r : ℝ} {j : Fin n} (h : j ∈ shell p v r) :
      j ≠ v ∧ dist (p v) (p j) = r := by simpa [shell] using h
  have inside (v) : forbidden v ⊆ pairs v := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have hc := (mem_filter.mp hr).2
    refine mem_powersetCard.mpr ⟨?_, hc⟩
    intro j hj
    obtain ⟨hjv, hdist⟩ := shell_info hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjv, mem_univ _⟩, by rw [hdist, hc]⟩
  have size (v) : (forbidden v).card = (doubleRadii p v).card := by
    apply card_image_of_injOn
    intro r hr d _ heq
    have hcard := (mem_filter.mp hr).2
    obtain ⟨j, hj⟩ : (shell p v r).Nonempty := card_pos.mp (by omega)
    exact (shell_info hj).2.symm.trans (shell_info (heq ▸ hj : j ∈ shell p v d)).2
  have cover : powersetCard 2 (univ : Finset (Fin n)) ⊆
      centers.biUnion (fun v => pairs v \ forbidden v) := by
    intro t ht
    have ht2 := (mem_powersetCard.mp ht).2
    obtain ⟨v, hv, hc, hsame⟩ := survive t ht2
    refine mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hc⟩, mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · refine mem_powersetCard.mpr ⟨?_, ht2⟩
      intro j hj
      have hjv : j ≠ v := fun he => hv (he ▸ hj)
      let r := dist (p v) (p j)
      have hr : r ∈ radii p univ v := mem_radii.mpr ⟨j, mem_univ _, hjv, rfl⟩
      rw [← hsame] at hr
      obtain ⟨i, hi, hiv, hid⟩ := mem_radii.mp hr
      have hij : i ≠ j := fun he => (mem_compl.mp hi) (he ▸ hj)
      have hsub : {i,j} ⊆ shell p v r := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hiv, mem_univ _⟩, hid⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjv, mem_univ _⟩, rfl⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjv, mem_univ _⟩, by simpa [hij] using card_le_card hsub⟩
    · intro hforbid
      obtain ⟨r, hr, heq⟩ := mem_image.mp hforbid
      have hmem := (mem_filter.mp hr).1
      rw [← hsame] at hmem
      obtain ⟨j, hj, hjv, hdist⟩ := mem_radii.mp hmem
      apply mem_compl.mp hj
      rw [← heq]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjv, mem_univ _⟩, hdist⟩
  have hle := (card_le_card cover).trans card_biUnion_le
  simpa only [centers, card_powersetCard, card_univ, Fintype.card_fin,
    card_sdiff_of_subset (inside _), pairs, size] using hle

private theorem ccw_case (cover : H1) (triple : H2) (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → ℝ²) (hp : Function.Injective p) (hcc : IsCcwConvexPolygon p) :
    ∃ v, n / 2 ≤ (radii p univ v).card := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4
    · let v : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have hne : j ≠ v := fun h => by simpa [v, j] using congrArg Fin.val h
      have hd : dist (p v) (p j) ∈ radii p univ v :=
        mem_radii.mpr ⟨j, mem_univ _, hne, rfl⟩
      have hpos := card_pos.mpr ⟨_, hd⟩
      exact ⟨v, by omega⟩
    have sub : ∀ s : Finset (Fin n), 2 ≤ s.card → s.card < n →
        ∃ v ∈ s, s.card / 2 ≤ (radii p s v).card := by
      intro s h2 hlt
      exact restrict_witness p hp hcc s (ih s.card hlt h2)
    by_cases hodd : n % 2 = 1
    · let v : Fin n := ⟨0, by omega⟩
      let s := univ.erase v
      have hs : s.card = n - 1 := by simp [s, card_erase_of_mem]
      obtain ⟨w, _, hw⟩ := sub s (by omega) (by omega)
      have hle := card_le_card (radii_subset (p := p) s w)
      exact ⟨w, by omega⟩
    let k := n / 2 - 1
    have he : n = 2 * k + 2 := by dsimp [k]; omega
    have hk : 1 ≤ k := by omega
    by_contra! bad
    have bound : ∀ v, (radii p univ v).card ≤ k := fun v => by have := bad v; omega
    have survive : ∀ t : Finset (Fin n), t.card = 2 →
        ∃ v ∉ t, (radii p univ v).card = k ∧ radii p tᶜ v = radii p univ v := by
      intro t ht
      have hs : tᶜ.card = n - 2 := by simp [card_compl, ht]
      obtain ⟨v, hv, hw⟩ := sub tᶜ (by omega) (by omega)
      have hb := bound v
      have hsub := radii_subset (p := p) tᶜ v
      have hle := card_le_card hsub
      exact ⟨v, mem_compl.mp hv, by omega, eq_of_subset_of_card_le hsub (by omega)⟩
    have hthree : 3 ≤ (univ.filter (fun v => (radii p univ v).card = k)).card := by
      by_contra! hfew
      obtain ⟨t, hsub, ht⟩ := exists_superset_card_eq (Nat.le_of_lt_succ hfew)
        (show 2 ≤ Fintype.card (Fin n) by simpa using hn)
      obtain ⟨v, hv, heq, _⟩ := survive t ht
      exact hv (hsub (mem_filter.mpr ⟨mem_univ _, heq⟩))
    by_cases singles : ∀ v, (radii p univ v).card = k → ∃ r, (shell p v r).card = 1
    · obtain ⟨t, ht, hkill⟩ := cover n k he hk p hp hcc bound hthree (count_pairs p survive) singles
      obtain ⟨v, hv, hc, hsame⟩ := survive t ht
      obtain ⟨r, hr, hrt⟩ := hkill v hv hc
      change r ∈ radii p univ v at hr
      rw [← hsame] at hr
      obtain ⟨j, hj, hjv, hd⟩ := mem_radii.mp hr
      exact (mem_compl.mp hj) (hrt (mem_filter.mpr ⟨mem_erase.mpr ⟨hjv, mem_univ _⟩, hd⟩))
    · push Not at singles
      obtain ⟨v, hv, hnonsingle⟩ := singles
      obtain ⟨r, hr, hrest⟩ := one_triple he p v hv hnonsingle
      obtain ⟨w, hw⟩ := triple n k he hk p hp hcc v r hr hrest
      change k + 1 ≤ (radii p univ w).card at hw
      have := bound w
      omega

end

theorem main : H1 → H2 → type_of% @Erdos982.erdos_982 := by
  intro cover triple n hn p hp hpoly
  have : NeZero n := ⟨by omega⟩
  have convert_set (q : Fin n → ℝ²) (v : Fin n) :
      { d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (q v) (q j) } =
        (radii q univ v : Set ℝ) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_radii, mem_univ, true_and]
    grind
  rcases hpoly with hcc | hcw
  · obtain ⟨v, hv⟩ := ccw_case cover triple n (by omega) p hp hcc
    exact ⟨v, by rwa [convert_set, Set.ncard_coe_finset]⟩
  · let q : Fin n → ℝ² := fun i => p (-i)
    obtain ⟨v, hv⟩ := ccw_case cover triple n (by omega) q (fun _ _ h => neg_injective (hp h)) hcw
    have hsub : radii q univ v ⊆ radii p univ (-v) := by
      intro d hd
      obtain ⟨j, _, hj, hr⟩ := mem_radii.mp hd
      exact mem_radii.mpr ⟨-j, mem_univ _, fun h => hj (neg_injective h), hr⟩
    exact ⟨-v, by rw [convert_set, Set.ncard_coe_finset]; exact hv.trans (card_le_card hsub)⟩

end OMA.R_Erdos982_erdos_982_R2
