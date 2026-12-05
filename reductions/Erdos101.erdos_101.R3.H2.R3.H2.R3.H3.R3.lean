import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

/-!
# Many-root thinning for four-point lines

A quintic triangle-degree moment forces a positive density of sets of roots
with a quadratic number of common opposite pairs. Simultaneous radial thinning
keeps the full four-point support of a positive fraction of those pairs. The
remaining geometric estimate permits a sparse exceptional family of root sets.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Simultaneous radial thinning. Select at most one point on each line through
each prescribed root, while keeping all four points of a positive fraction
of the marked opposite lines. Marks on the same line are counted separately. -/
def H1 : Prop :=
  ∀ (T R : Finset ℝ²), NonCollinearFor 5 (T : Set ℝ²) → R ⊆ T →
    ∀ D : Finset (Finset ℝ²),
    (∀ e ∈ D, e.card = 2 ∧ (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) →
    ∃ X ⊆ T \ R, (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
      D.card ≤ 81 ^ R.card * (D.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card


/-- Away from a sparse exceptional family of root sets, a common radial
transversal supports subquadratically many marked pairs whose opposite
four-point line survives intact and whose spokes are all four-point lines. -/
def H2 : Prop :=
  ∃ r : ℕ, 5 ≤ r ∧ ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∃ Bad : Finset (Finset ℝ²), b * Bad.card < T.card ^ r ∧
      ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun z : ℝ² => line[ℝ,v,z]) (X : Set ℝ²)) →
        ∀ F ⊆ X.powersetCard 2,
          (∀ e ∈ F, (∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
            (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X) →
          b * F.card < T.card ^ 2

section
variable {α β : Type*} [DecidableEq α]

lemma card_link (D : Finset (Finset α)) (v : α) :
    (((D.filter (v ∈ ·)).image (·.erase v))).card = (D.filter (v ∈ ·)).card := by
  apply card_image_of_injOn
  intro s hs t ht heq
  simpa [(mem_filter.mp hs).2, (mem_filter.mp ht).2] using congrArg (insert v) heq

lemma link_uniform {D : Finset (Finset α)} {U : Finset α} (hD : D ⊆ U.powersetCard 3) (v : α) :
    ((D.filter (v ∈ ·)).image (·.erase v)) ⊆ (U.erase v).powersetCard 2 := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := mem_image.mp he
  obtain ⟨hD', hv⟩ := mem_filter.mp hs
  obtain ⟨hsU, hc⟩ := mem_powersetCard.mp (hD hD')
  exact mem_powersetCard.mpr ⟨erase_subset_erase _ hsU, by simp [card_erase_of_mem hv, hc]⟩

/-- Total r-subset incidence mass in a family of high-degree columns. -/
lemma common_rows_moment {U : Finset α} {H : Finset β} (f : β → Finset α) {n m r : ℕ}
    (hm : 0 < m) (hsize : m * (2*r) ≤ n)
    (hsub : ∀ e ∈ H, f e ⊆ U) (hdeg : ∀ e ∈ H, n ≤ m * (f e).card) :
    H.card*n^r ≤ (2*m)^r * (r.factorial * ∑ A ∈ U.powersetCard r,
        (H.filter (fun e => A ⊆ f e)).card) := by
  classical
  let G := fun R : Finset α => H.filter (fun e => R ⊆ f e)
  have htwo (e) (he : e ∈ H) : 2*r ≤ (f e).card :=
    Nat.le_of_mul_le_mul_left (hsize.trans (hdeg e he)) hm
  have hcol (e) (he : e ∈ H) : n^r ≤ (2*m)^r * (r.factorial * (f e).card.choose r) := by
    let a := (f e).card + 1 - r
    have hda : (f e).card ≤ 2*a := by dsimp [a]; have := htwo e he; omega
    have hna : n ≤ (2*m)*a := calc
      n ≤ m * (f e).card := hdeg e he
      _ ≤ m * (2*a) := Nat.mul_le_mul_left _ hda
      _ = _ := by ring
    have hlo := (f e).card.pow_sub_le_descFactorial r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hlo
    calc
      _ ≤ ((2*m)*a)^r := Nat.pow_le_pow_left hna r
      _ = (2*m)^r * a^r := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  let rel := fun e (A : Finset α) => A ⊆ f e
  have hrow (e) (he : e ∈ H) :
      bipartiteAbove rel (U.powersetCard r) e = (f e).powersetCard r := by
    ext A
    simp only [bipartiteAbove, mem_filter, mem_powersetCard, rel]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hsub e he), h.2⟩, h.1⟩⟩
  have hcount : ∑ e ∈ H, (f e).card.choose r = ∑ A ∈ U.powersetCard r, (G A).card := calc
    _ = ∑ e ∈ H, (bipartiteAbove rel (U.powersetCard r) e).card := by
      apply sum_congr rfl
      intro e he
      rw [hrow e he, card_powersetCard]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
  calc
    H.card * n^r = ∑ _ ∈ H, n^r := by simp
    _ ≤ ∑ e ∈ H, (2*m)^r * (r.factorial * (f e).card.choose r) := sum_le_sum hcol
    _ = (2*m)^r * (r.factorial * ∑ e ∈ H, (f e).card.choose r) := by simp [mul_sum]
    _ = _ := by rw [hcount]

/-- A positive density of all r-root sets supports a positive density of all opposite pairs. -/
theorem many_common_roots_of_energy {U : Finset α} {D : Finset (Finset α)} {n c r : ℕ}
    (hD : D ⊆ U.powersetCard 3) (hc : 0 < c) (hn : 0 < n) (hU : U.card ≤ n)
    (hsize : c^2 * (2*r) ≤ n)
    (henergy : 9*n^5 ≤ c^2 * ∑ v ∈ U, (D.filter (v ∈ ·)).card^2) :
    ∃ A ⊆ U.powersetCard r, n^r ≤ (2 * (c^2 * (2*c^2)^r * r.factorial)) * A.card ∧
      ∀ R ∈ A, ∃ E ⊆ U.powersetCard 2, n^2 ≤ (2 * (c^2 * (2*c^2)^r * r.factorial)) * E.card ∧
        ∀ e ∈ E, ∀ v ∈ R, e ∈ ((D.filter (v ∈ ·)).image (·.erase v)) := by
  classical
  let P := U.powersetCard 2
  let f := fun e : Finset α => U.filter (fun v => e ∈ ((D.filter (v ∈ ·)).image (·.erase v)))
  let m := c^2
  have hm : 0 < m := pow_pos hc _
  have hP : P.card ≤ n^2 := by
    dsimp [P]; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hU _)
  have hL (v : α) : ((D.filter (v ∈ ·)).image (·.erase v)) ⊆ P := (link_uniform hD v).trans (powersetCard_mono (erase_subset ..))
  have hrow (v : α) :
      bipartiteAbove (fun v e => e ∈ ((D.filter (v ∈ ·)).image (·.erase v))) P v = ((D.filter (v ∈ ·)).image (·.erase v)) := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hL v h,h⟩⟩
  have hin : (∑ v ∈ U, (((D.filter (v ∈ ·)).image (·.erase v))).card) = ∑ e ∈ P, (f e).card := calc
    _ = ∑ v ∈ U, (bipartiteAbove (fun v e => e ∈ ((D.filter (v ∈ ·)).image (·.erase v))) P v).card := by simp only [hrow]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have hmoment : (∑ v ∈ U, (D.filter (v ∈ ·)).card^2) ≤ n^2 * ∑ e ∈ P, (f e).card := by
    rw [← hin, mul_sum]
    apply sum_le_sum
    intro v _
    rw [← card_link, sq]
    exact Nat.mul_le_mul_right _ ((card_le_card (hL v)).trans hP)
  have htotal : 9*n^3 ≤ m * ∑ e ∈ P, (f e).card := by
    apply Nat.le_of_mul_le_mul_left (c := n^2) _ (pow_pos hn _)
    calc
      n^2*(9*n^3) = 9*n^5 := by ring
      _ ≤ m * _ := henergy
      _ ≤ m * (n^2 * ∑ e ∈ P, (f e).card) := Nat.mul_le_mul_left _ hmoment
      _ = _ := by ring
  let H := P.filter (fun e => n ≤ m * (f e).card)
  let L := P.filter (fun e => ¬ n ≤ m * (f e).card)
  have hsum : (∑ e ∈ H, m*(f e).card) + (∑ e ∈ L, m*(f e).card) = ∑ e ∈ P, m*(f e).card :=
    sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ e ∈ H, m*(f e).card) ≤ H.card * (m*n) := by
    calc
      _ ≤ ∑ _ ∈ H, m*n := sum_le_sum (fun e _ => Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ _)).trans hU))
      _ = _ := by simp
  have hlo : (∑ e ∈ L, m*(f e).card) ≤ n^2 * n := by
    calc
      _ ≤ ∑ _ ∈ L, n := sum_le_sum (fun e he => le_of_lt (lt_of_not_ge (mem_filter.mp he).2))
      _ = L.card * n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hP)
  rw [mul_sum, ← hsum] at htotal
  have hmass : n^2 ≤ m * H.card := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    have hadd := htotal.trans (Nat.add_le_add hhi hlo)
    nlinarith only [hadd]
  let Q := U.powersetCard r
  let G := fun R : Finset α => H.filter (fun e => R ⊆ f e)
  let q := m * (2*m)^r * r.factorial
  have hQ : Q.card ≤ n^r := by
    dsimp [Q]; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hU _)
  have hg (R : Finset α) : (G R).card ≤ n^2 :=
    (card_le_card ((filter_subset _ H).trans (filter_subset _ P))).trans hP
  have hmom := common_rows_moment (U := U) (H := H) f hm hsize
    (fun e _ => filter_subset _ _) (fun e he => (mem_filter.mp he).2)
  have hagg : n^2 * n^r ≤ q * ∑ R ∈ Q, (G R).card := calc
    _ ≤ (m * H.card) * n^r := Nat.mul_le_mul_right _ hmass
    _ = m * (H.card * n^r) := mul_assoc .. 
    _ ≤ m * ((2*m)^r * (r.factorial * ∑ R ∈ Q, (G R).card)) := Nat.mul_le_mul_left _ hmom
    _ = _ := by dsimp [q]; ring
  let A := Q.filter (fun R => n^2 ≤ (2*q)*(G R).card)
  let Z := Q.filter (fun R => ¬ n^2 ≤ (2*q)*(G R).card)
  have hsplit : (∑ R ∈ A, (2*q)*(G R).card) + (∑ R ∈ Z, (2*q)*(G R).card) =
      ∑ R ∈ Q, (2*q)*(G R).card := sum_filter_add_sum_filter_not _ _ _
  have ha : (∑ R ∈ A, (2*q)*(G R).card) ≤ A.card * ((2*q)*n^2) := calc
    _ ≤ ∑ _ ∈ A, (2*q)*n^2 := sum_le_sum fun R _ => Nat.mul_le_mul_left _ (hg R)
    _ = _ := by simp
  have hz : (∑ R ∈ Z, (2*q)*(G R).card) ≤ n^r * n^2 := calc
    _ ≤ ∑ _ ∈ Z, n^2 := sum_le_sum fun R hR => le_of_lt (lt_of_not_ge (mem_filter.mp hR).2)
    _ = Z.card * n^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ Q)).trans hQ)
  refine ⟨A,filter_subset _ _, ?_, ?_⟩
  · have hstrong := Nat.mul_le_mul_left 2 hagg
    rw [← mul_assoc 2 q _, mul_sum, ← hsplit] at hstrong
    have hadd := hstrong.trans (Nat.add_le_add ha hz)
    change n^r ≤ (2*q) * A.card
    apply Nat.le_of_mul_le_mul_right (c := n^2) _ (pow_pos hn _)
    nlinarith only [hadd]
  · intro R hR
    refine ⟨G R,(filter_subset _ H).trans (filter_subset _ P), (mem_filter.mp hR).2, ?_⟩
    intro e he v hv
    exact (mem_filter.mp ((mem_filter.mp he).2 hv)).2

end

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H3 := by
  intro thin sparse c C hc
  obtain ⟨r,hr,hsparse⟩ := sparse
  let a := 2 * (c^2 * (2*c^2)^r * r.factorial)
  let b := a * 81^r
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := Nat.mul_pos ha (pow_pos (by decide) _)
  have hab : a ≤ b := by
    change a ≤ a * 81^r
    simpa using Nat.mul_le_mul_left a (show 1 ≤ 81^r from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  obtain ⟨N,hN⟩ := hsparse b hb
  refine ⟨0, max N (max (c^2*(2*r)) 1), ?_⟩
  intro T B hn hcap _ _ _ W _
  let U := T \ B
  let D := (U.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ,x,y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ,x,y] → q ∈ line[ℝ,x,y] → Disjoint (W p) (W q)))
  change c ^ 2 * ∑ v ∈ U, (D.filter (v ∈ ·)).card ^ 2 < 9 * T.card ^ 5
  by_contra! h
  obtain ⟨roots,hroots,hmass,hfamily⟩ := many_common_roots_of_energy
    (U := U) (D := D) (r := r) (filter_subset _ _) hc (by omega : 0 < T.card)
    (card_le_card sdiff_subset) (by omega) h
  obtain ⟨Bad,hbad,hgood⟩ := hN T (by omega) hcap
  have hsmall : Bad.card < roots.card := by
    by_contra! hsmall
    have hlarge := hmass.trans (Nat.mul_le_mul hab hsmall)
    omega
  obtain ⟨R,hR,hRB⟩ := exists_mem_notMem_of_card_lt_card hsmall
  obtain ⟨hRU, hRcard⟩ := mem_powersetCard.mp (hroots hR)
  have hRT : R ⊆ T := hRU.trans sdiff_subset
  obtain ⟨E,hEU,hEcard,hcommon⟩ := hfamily R hR
  obtain ⟨v₀,hv₀⟩ := card_pos.mp (show 0 < R.card by omega)
  let S (e : Finset ℝ²) := T.filter fun z => z ∈ affineSpan ℝ (e : Set ℝ²)
  have facts (e : Finset ℝ²) (he : e ∈ E) (v : ℝ²) (hv : v ∈ R) :
      e.card = 2 ∧ v ∉ affineSpan ℝ (e : Set ℝ²) ∧ (S e).card = 4 ∧
      e ⊆ S e ∧ ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    obtain ⟨hesub,htwo⟩ := mem_powersetCard.mp (hEU he)
    obtain ⟨s,hs,hpair⟩ := mem_image.mp (hcommon e he v hv)
    have hvs := (mem_filter.mp hs).2
    have htriangle : insert v e ∈ D := by rw [← hpair, insert_erase hvs]; exact (mem_filter.mp hs).1
    have hnot : v ∉ e := hpair ▸ notMem_erase v s
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp htwo
    obtain ⟨_,hnc,hline⟩ := mem_filter.mp htriangle
    have hL := (hline x (by simp) y (by simp) hxy).1
    have hroot : v ∉ line[ℝ,x,y] := by
      intro hvL
      apply hnc
      simpa only [coe_insert, coe_singleton] using
        (collinear_insert_iff_of_mem_affineSpan hvL).mpr (collinear_pair ℝ x y)
    have hset : (↑(S {x,y}) : Set ℝ²) = (line[ℝ,x,y] : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [S, and_comm]
    refine ⟨htwo, by simpa only [coe_pair] using hroot, ?_, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset,hset]
      exact hL.2
    · intro p hp
      exact mem_filter.mpr ⟨(mem_sdiff.mp (hesub hp)).1, subset_affineSpan ℝ _ hp⟩
    · intro p hp
      exact (hline v (mem_insert_self ..) p (mem_insert_of_mem hp) (fun h => hnot (h ▸ hp))).1
  obtain ⟨X,hX,hdir,hthin⟩ := thin T R hcap hRT E (fun e he =>
    ⟨(facts e he v₀ hv₀).1,(facts e he v₀ hv₀).2.2.1,fun v hv => (facts e he v hv).2.1⟩)
  let F := E.filter (fun (e : Finset ℝ²) => S e ⊆ X)
  change E.card ≤ 81 ^ R.card * F.card at hthin
  rw [hRcard] at hthin
  have hFX : F ⊆ X.powersetCard 2 := by
    intro e he
    obtain ⟨heE,hsX⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨(facts e heE v₀ hv₀).2.2.2.1.trans hsX,(facts e heE v₀ hv₀).1⟩
  have hbound := hgood R (mem_powersetCard.mpr ⟨hRT,hRcard⟩) hRB X hX hdir F hFX (by
    intro e he
    obtain ⟨heE,hSX⟩ := mem_filter.mp he
    exact ⟨fun v hv => (facts e heE v hv).2.2.2.2,(facts e heE v₀ hv₀).2.2.1,hSX⟩)
  have ht : T.card ^ 2 ≤ b * F.card := by
    simpa only [b, mul_assoc] using hEcard.trans (Nat.mul_le_mul_left a hthin)
  exact (Nat.not_lt_of_ge ht) hbound

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
