import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2

/-!
# Interpolation anchors with many common four-line transversals

Choose a first-color anchor and one point of each of the next two colors on
each rainbow line. A compatible anchor sees both points of a base line by
four-point lines. Triangle removal yields quadratically many base lines with
linearly many compatible anchors. We prove the higher-moment step: for any
fixed sample size, positively many injective samples see quadratically many
common base lines. Thus it suffices to exclude this for a single sample whose
rectangular interpolation matrix is nonsingular.
-/

-- Credit: @meteorite6

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Triangle supersaturation in a three-color linear hypergraph. On every
selected hyperedge, linearly many first-color vertices are joined in the
two shadows to its second and third vertices. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (α β : Type) [Fintype α] [Fintype β] (E : Finset α)
      (a b h : β → α), N ≤ Fintype.card α →
      (∀ e, a e ∈ E) →
      Function.Injective (fun e => (a e, b e)) →
      Function.Injective (fun e => (a e, h e)) →
      Function.Injective (fun e => (b e, h e)) →
      η * (Fintype.card α : ℝ)^2 ≤ Fintype.card β →
      ∃ D : Finset β, c * (Fintype.card α : ℝ)^2 ≤ D.card ∧
        ∀ e ∈ D, c * Fintype.card α ≤
          ((univ.filter (fun p : ↥E =>
            (∃ j, a j = p.val ∧ b j = b e) ∧
            (∃ j, a j = p.val ∧ h j = h e))).card : ℝ)

/-- At the chosen density, find an interpolation order such that every
nonsingular array has fewer common base lines than the moment threshold.
The two endpoints are distinct and neither is an anchor. The remaining
points of a base line and the other points on its spokes may be arbitrary. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ x : (Fin (d+1) × Fin (d+1)) → ℝ², (∀ i, x i ∈ S) → Function.Injective x →
    (Matrix.of (fun i j => x i 0 ^ (j.1 : ℕ) * x i 1 ^ (j.2 : ℕ))).det ≠ 0 →
    ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (u v : ↥B → ℝ²),
      (∀ e, e.val ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        u e ∈ S ∧ u e ∈ e.val ∧ v e ∈ S ∧ v e ∈ e.val ∧ u e ≠ v e) →
      (∀ i e, x i ≠ u e ∧ x i ≠ v e) →
      ((univ.filter (fun e : ↥B => ∀ i,
        line[ℝ, x i, u e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, x i, v e] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)
          < (c * (c/2) ^ Fintype.card (Fin (d+1) × Fin (d+1)) / 2) * (S.card : ℝ)^2

lemma samples_in_fiber {ι β : Type} [DecidableEq ι] [Fintype ι] [Fintype β]
    (U : Finset β) :
    U.card.descFactorial (Fintype.card ι) ≤
      (univ.filter (fun x : ι → β => Function.Injective x ∧ ∀ i, x i ∈ U)).card := by
  classical
  let T := univ.filter (fun x : ι → β => Function.Injective x ∧ ∀ i, x i ∈ U)
  let lift (e : ι ↪ ↥U) : ↥T :=
    ⟨fun i => (e i : β), mem_filter.mpr
        ⟨mem_univ _, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩⟩
  have inj : Function.Injective lift := by
    intro e f h
    ext i
    exact congrFun (congrArg Subtype.val h) i
  simpa only [Fintype.card_embedding_eq, Fintype.card_coe] using
    Fintype.card_le_of_injective lift inj

/-- Double-count ordered samples of distinct vertices in the neighborhoods.
At least half the total mass comes from tuples with many common neighbors. -/
theorem many_popular_tuples {ι β γ : Type} [DecidableEq ι] [Fintype ι] [Fintype β]
    (E : Finset γ) (f : γ → Finset β) (c : ℝ) (hc : 0 < c) (n : ℕ)
    (hβ : Fintype.card β ≤ n) (hE : E.card ≤ n^2)
    (hmass : c * (n : ℝ)^2 ≤ E.card)
    (hdeg : ∀ e ∈ E, c * n ≤ (f e).card)
    (hlarge : 2 * (Fintype.card ι : ℝ) ≤ c * n) (hn : 0 < n) :
    let k := Fintype.card ι
    let q := c * (c/2)^k / 2
    q * (Fintype.card β : ℝ)^k ≤
      ((univ.filter (fun x : ι → β => Function.Injective x ∧
        q * (n : ℝ)^2 ≤ (E.filter (fun e => ∀ i, x i ∈ f e)).card)).card : ℝ) := by
  classical
  let k := Fintype.card ι
  let q := c * (c/2)^k / 2
  let T : Finset (ι → β) := univ.filter Function.Injective
  let F (x : ι → β) := E.filter (fun e => ∀ i, x i ∈ f e)
  let P := T.filter (fun x => q * (n : ℝ)^2 ≤ (F x).card)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hTk : T.card ≤ n ^ k := by
    calc
      T.card ≤ Fintype.card (ι → β) := card_le_univ _
      _ = (Fintype.card β)^k := Fintype.card_fun
      _ ≤ n^k := Nat.pow_le_pow_left hβ _
  have lower (e) (he : e ∈ E) :
      ((c/2)*(n : ℝ))^k ≤
        ((T.filter (fun x => ∀ i, x i ∈ f e)).card : ℝ) := by
    let u := (f e).card
    have hu : c * n ≤ (u : ℝ) := hdeg e he
    have hku : 2 * k ≤ u := by
      exact_mod_cast hlarge.trans hu
    have hk : k ≤ u + 1 := by omega
    have hbase : (c/2)*(n : ℝ) ≤ ((u + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      push_cast
      change 2 * (k : ℝ) ≤ c * n at hlarge
      nlinarith only [hu, hlarge]
    have hsub := u.pow_sub_le_descFactorial k
    have hcard := samples_in_fiber (ι := ι) (f e)
    have eq : (T.filter (fun x => ∀ i, x i ∈ f e)) =
        univ.filter (fun x : ι → β => Function.Injective x ∧ ∀ i, x i ∈ f e) := by
      ext x
      simp [T]
    rw [eq]
    calc
      _ ≤ (((u + 1 - k : ℕ) : ℝ))^k := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ _ := by exact_mod_cast hsub.trans hcard
  have doubleCount : (∑ e ∈ E, (T.filter (fun x => ∀ i, x i ∈ f e)).card) =
      ∑ x ∈ T, (F x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e (x : ι → β) => ∀ i, x i ∈ f e)
  have mass : (c*(n : ℝ)^2) * (((c/2)*n)^k) ≤ ∑ x ∈ T, ((F x).card : ℝ) := by
    calc
      _ ≤ (E.card : ℝ) * (((c/2)*n)^k) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = ∑ _e ∈ E, (((c/2)*n)^k) := by simp
      _ ≤ _ := sum_le_sum lower
      _ = ∑ x ∈ T, ((F x).card : ℝ) := by exact_mod_cast doubleCount
  have split : (∑ x ∈ P, ((F x).card : ℝ)) +
      (∑ x ∈ T \ P, ((F x).card : ℝ)) = ∑ x ∈ T, ((F x).card : ℝ) := by
    rw [add_comm, sum_sdiff (filter_subset ..)]
  have high : (∑ x ∈ P, ((F x).card : ℝ)) ≤ P.card * (n : ℝ)^2 := by
    calc
      _ ≤ ∑ _x ∈ P, (n : ℝ)^2 := sum_le_sum fun x _ => by
        exact_mod_cast (card_le_card (filter_subset ..) : (F x).card ≤ E.card).trans hE
      _ = _ := by simp
  have low : (∑ x ∈ T \ P, ((F x).card : ℝ)) ≤ (n : ℝ)^k * (q * n^2) := by
    calc
      _ ≤ ∑ _x ∈ T \ P, q * (n : ℝ)^2 := sum_le_sum fun x hx => by
        obtain ⟨hT, hP⟩ := mem_sdiff.mp hx
        exact le_of_lt (lt_of_not_ge fun h => hP (mem_filter.mpr ⟨hT,h⟩))
      _ = ((T \ P).card : ℝ) * (q * n^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
        (card_le_card (sdiff_subset (s := T) (t := P))).trans hTk) (by positivity)
  have lowerTotal : (2*q*(n : ℝ)^k) * n^2 ≤
      (P.card : ℝ) * n^2 + (n : ℝ)^k * (q*n^2) := by
    calc
      _ = (c*(n : ℝ)^2) * (((c/2)*n)^k) := by dsimp [q]; rw [mul_pow]; ring
      _ ≤ _ := mass.trans (split ▸ add_le_add high low)
  have hp : q*(n : ℝ)^k ≤ P.card := by
    apply le_of_mul_le_mul_right (a := (n : ℝ)^2) _ (sq_pos_of_pos hn')
    nlinarith only [lowerTotal]
  have goalEq : P = univ.filter (fun x : ι → β => Function.Injective x ∧
      q*(n : ℝ)^2 ≤ (E.filter (fun e => ∀ i, x i ∈ f e)).card) := by
    ext x
    simp [P,T,F]
  change q*(Fintype.card β : ℝ)^k ≤ _
  rw [← goalEq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hβ) k) hq).trans hp

lemma mark_of_one {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) : ∃ p, p ∈ W ∧ p ∈ L := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (W.filter (fun p => p ∈ L)).card by omega)
  exact ⟨p, mem_filter.mp hp⟩

lemma two_marks_identify {S U V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hd : Disjoint U V) (maps : ∀ e : ↥B, e.val ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (u v : ↥B → ↥S) (hu : ∀ e, (u e).val ∈ U ∧ (u e).val ∈ e.val)
    (hv : ∀ e, (v e).val ∈ V ∧ (v e).val ∈ e.val) :
    Function.Injective (fun e => (u e, v e)) := by
  intro e e' heq
  obtain ⟨eu,ev⟩ := Prod.mk.inj heq
  have huv : (u e).val ≠ (v e).val :=
    fun h => disjoint_left.mp hd (hu e).1 (h ▸ (hv e).1)
  apply Subtype.ext
  exact (OMA.R_Erdos101_erdos_101_R1.line_through (maps e) (hu e).2 (hv e).2 huv).symm.trans
    (OMA.R_Erdos101_erdos_101_R1.line_through (maps e')
      (eu ▸ (hu e').2 : (u e).val ∈ e'.val) (ev ▸ (hv e').2 : (v e).val ∈ e'.val) huv)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2.H2 := by
  intro shadows sparse η hη
  obtain ⟨c, hc, M, hextract⟩ := shadows η hη
  obtain ⟨d, N, hNgeom⟩ := sparse c hc
  let ι := Fin (d+1) × Fin (d+1)
  let k := Fintype.card ι
  let q := c * (c/2)^k / 2
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (k : ℝ) / c)
  refine ⟨d, q, hq, max (max M N) (max K 1), ?_⟩
  intro S W0 W1 W2 W3 hn w0 w1 w2 _ d01 d02 _ d12 _ _ cap _ _ _ _
    B dense rainbow _ _ _ _ _ _
  have rich (e : ↥B) := (rainbow e.val e.property).1
  choose p hp using fun e : ↥B => mark_of_one (rainbow e.val e.property).2.1
  choose u hu using fun e : ↥B => mark_of_one (rainbow e.val e.property).2.2.1
  choose v hv using fun e : ↥B => mark_of_one (rainbow e.val e.property).2.2.2.1
  let a (e : ↥B) : ↥S := ⟨p e, w0 (hp e).1⟩
  let b (e : ↥B) : ↥S := ⟨u e, w1 (hu e).1⟩
  let h (e : ↥B) : ↥S := ⟨v e, w2 (hv e).1⟩
  let b0 := two_marks_identify d01 rich a b hp hu
  let h0 := two_marks_identify d02 rich a h hp hv
  let bh := two_marks_identify d12 rich b h hu hv
  let E : Finset (↥S) := univ.filter (fun z : ↥S => z.val ∈ W0)
  have a_mem (e : ↥B) : a e ∈ E := mem_filter.mpr ⟨mem_univ _, (hp e).1⟩
  obtain ⟨D, hD, hfib⟩ := hextract (↥S) (↥B) E a b h
    (by simpa using (show M ≤ S.card by omega)) a_mem b0 h0 bh (by simpa using dense)
  let links (e : ↥B) : Finset (↥E) := univ.filter (fun z : ↥E =>
    (∃ j, a j = z.val ∧ b j = b e) ∧ (∃ j, a j = z.val ∧ h j = h e))
  have wcap : Fintype.card (↥W0) ≤ S.card := by simpa using card_le_card w0
  have bcap : Fintype.card (↥B) ≤ S.card^2 := by
    simpa [sq] using Fintype.card_le_of_injective (fun e => (b e, h e)) bh
  have size : 2 * (Fintype.card ι : ℝ) ≤ c * S.card := by
    have hKS : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
    have hlow := (div_lt_iff₀ hc).mp hK
    have hupper := mul_le_mul_of_nonneg_right hKS hc.le
    nlinarith only [hlow, hupper]
  let forget (z : ↥E) : ↥W0 := ⟨z.val.val, (mem_filter.mp z.property).2⟩
  have hf : Function.Injective forget := by
    intro z y hz
    have he : z.val.val = y.val.val := congrArg (fun v : ↥W0 => v.val) hz
    exact Subtype.ext (Subtype.ext he)
  let near (e : ↥B) := (links e).image forget
  have many (e) (he : e ∈ D) : c * S.card ≤ (near e).card := by
    unfold near
    rw [card_image_of_injective _ hf]
    have hcol := hfib e he
    rw [Fintype.card_coe] at hcol
    apply hcol.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    simp only [mem_filter] at hw
    exact mem_filter.mpr ⟨mem_univ _, hw.2⟩
  have sees (r : ↥W0) (e : ↥B) (hr : r ∈ near e) :
      line[ℝ, r.val, u e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, r.val, v e] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    obtain ⟨_, ⟨j,ja,jb⟩, l,la,lh⟩ := mem_filter.mp hw
    have pz : p j = (forget w).val := congrArg (fun t : ↥S => t.val) ja
    have uz : u j = u e := congrArg (fun t : ↥S => t.val) jb
    have pz' : p l = (forget w).val := congrArg (fun t : ↥S => t.val) la
    have vz : v l = v e := congrArg (fun t : ↥S => t.val) lh
    have hdu : (forget w).val ≠ u e := fun he =>
      disjoint_left.mp d01 (forget w).property (he ▸ (hu e).1)
    have hdv : (forget w).val ≠ v e := fun he =>
      disjoint_left.mp d02 (forget w).property (he ▸ (hv e).1)
    constructor
    · rw [OMA.R_Erdos101_erdos_101_R1.line_through (rich j)
        (pz ▸ (hp j).2) (uz ▸ (hu j).2) hdu]
      exact rich j
    · rw [OMA.R_Erdos101_erdos_101_R1.line_through (rich l)
        (pz' ▸ (hp l).2) (vz ▸ (hv l).2) hdv]
      exact rich l
  have popular := many_popular_tuples (ι := ι) D near c hc S.card wcap
    ((card_le_univ D).trans bcap) (by simpa only [Fintype.card_coe] using hD) many size (by omega)
  have eqCard := Fintype.card_coe W0
  change q * (W0.card : ℝ)^k ≤ _
  rw [← eqCard]
  apply popular.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨_, hxinj, hcommon⟩ := hx
  let z (i : ι) := (x i).val
  have zW (i : ι) : z i ∈ W0 := (x i).property
  have zInj : Function.Injective z := Subtype.val_injective.comp hxinj
  refine mem_filter.mpr ⟨mem_univ _, hxinj, ?_⟩
  by_contra hdet
  have hdiff (i : ι) (e : ↥B) : z i ≠ u e ∧ z i ≠ v e :=
    ⟨fun he => disjoint_left.mp d01 (zW i) (he ▸ (hu e).1),
     fun he => disjoint_left.mp d02 (zW i) (he ▸ (hv e).1)⟩
  have bound := hNgeom S (by omega) cap z (fun i => w0 (zW i)) zInj hdet B u v
    (fun e => ⟨rich e, w1 (hu e).1, (hu e).2, w2 (hv e).1, (hv e).2,
      fun he => disjoint_left.mp d12 (hu e).1 (he ▸ (hv e).1)⟩) hdiff
  apply bound.not_ge
  apply hcommon.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  simp only [mem_filter] at he
  exact mem_filter.mpr ⟨mem_univ _, fun i => sees (x i) e (he.2 i)⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1
