import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
import Mathlib

/-! Exact overlap frequencies and the finite second-moment bound for friendly bisections.
Credit: @Stefan2git. The graph probability/counting bridge is from the merged
proof of Green91.green_91. The combinatorial argument uses the oriented
bisection counts in Minzer, Sah and Sawhney, Sections 3 and 7. -/

section
/- Exact overlap frequencies for oriented balanced bipartitions. -/
namespace Green91Overlap
open Finset
open scoped Classical

abbrev cuts (m : ℕ) := (univ : Finset (Fin (2*m))).powersetCard m

theorem overlap_count {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (k : ℕ) :
    ((cuts m).filter fun t => (t ∩ s).card = k).card = (m.choose k)^2 := by
  classical
  let L := ((cuts m).filter fun t => (t ∩ s).card = k)
  let A := s.powersetCard k
  let B := sᶜ.powersetCard (m-k)
  have he : L.card = (A ×ˢ B).card := by
    apply Finset.card_bij (fun t _ => (t ∩ s,t \ s))
    · intro t ht
      obtain ⟨hb,hk⟩ := mem_filter.mp ht
      have htc := (mem_powersetCard.mp hb).2
      have hkc := card_sdiff_add_card_inter t s
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,hk⟩,
        mem_powersetCard.mpr ⟨?_,by change (t \ s).card = m-k; omega⟩⟩
      intro x hx
      exact mem_compl.mpr (mem_sdiff.mp hx).2
    · intro t _ u _ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      ext x
      by_cases hxs : x ∈ s
      · simpa only [mem_inter,hxs,and_true] using (Finset.ext_iff.mp h₁ x)
      · simpa only [mem_sdiff,hxs,not_false_eq_true,and_true] using (Finset.ext_iff.mp h₂ x)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨has,hak⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs,hbk⟩ := mem_powersetCard.mp hb
      have disj : Disjoint a b := disjoint_left.mpr fun x hx hy => (mem_compl.mp (hbs hy)) (has hx)
      have left : (a ∪ b) ∩ s = a := by
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim id fun hb' => False.elim ((mem_compl.mp (hbs hb')) hsx),
          fun hx => ⟨Or.inl hx,has hx⟩⟩
      have right : (a ∪ b) \ s = b := by
        ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim (fun ha' => False.elim (hsx (has ha'))) id,
          fun hx => ⟨Or.inr hx,mem_compl.mp (hbs hx)⟩⟩
      have hkm := card_le_card has
      refine ⟨a ∪ b,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by rw [left,hak]⟩,
        Prod.ext left right⟩
      rw [card_union_of_disjoint disj,hak,hbk]
      omega
  change L.card = _
  rw [he,card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,hs]
  have hdiff : 2*m-m=m := by omega
  rw [hdiff,pow_two]
  by_cases hk : k ≤ m
  · rw [Nat.choose_symm hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),zero_mul,zero_mul]

/-- Summing a quantity depending only on the overlap with a fixed cut. -/
theorem sum_overlap {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (q : ℕ → ℝ) :
    (∑ t ∈ cuts m, q (t ∩ s).card) =
      ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * q k := by
  classical
  have maps (t : Finset (Fin (2*m))) (_ht : t ∈ cuts m) : (t ∩ s).card ∈ range (m+1) :=
    mem_range.mpr (by have := card_le_card (inter_subset_right (s₁:=t) (s₂:=s)); omega)
  rw [← sum_fiberwise_of_maps_to' maps q]
  apply sum_congr rfl
  intro k _
  rw [sum_const, nsmul_eq_mul, overlap_count s hs k, Nat.cast_pow]

end Green91Overlap
end

section
/- Relabeling two balanced subsets by matching their four membership regions. -/
namespace Green91CutOrbit
open Finset Green91
open scoped Classical

private def bits {α : Type*} [DecidableEq α] (s t : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ s),decide (x ∈ t))

private def cell {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α) : Bool × Bool → Finset α
  | (false,false) => (s ∪ t)ᶜ
  | (false,true) => t \ s
  | (true,false) => s \ t
  | (true,true) => s ∩ t

private lemma cell_spec {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α)
    (b : Bool × Bool) (x : α) : x ∈ cell s t b ↔ bits s t x = b := by
  rcases b with ⟨i,j⟩
  cases i <;> cases j <;> simp [cell,bits,Prod.ext_iff,and_comm]

theorem relabel_cuts {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) :
    ∃ e : Equiv.Perm (Fin (2*m)), (∀ v, v ∈ a ↔ e v ∈ s) ∧ (∀ v, v ∈ b ↔ e v ∈ t) := by
  classical
  have counts (c : Bool × Bool) : (cell a b c).card = (cell s t c).card := by
    rcases c with ⟨i,j⟩
    cases i <;> cases j
    · simp only [cell, card_compl, Fintype.card_fin]
      have := card_union_add_card_inter a b
      have := card_union_add_card_inter s t
      omega
    · change (b \ a).card = (t \ s).card
      have h₁ := card_sdiff_add_card_inter b a
      have h₂ := card_sdiff_add_card_inter t s
      rw [inter_comm b a] at h₁
      rw [inter_comm t s] at h₂
      omega
    · change (a \ b).card = (s \ t).card
      have := card_sdiff_add_card_inter a b
      have := card_sdiff_add_card_inter s t
      omega
    · exact hk
  let f (c : Bool × Bool) : {v // bits a b v = c} ≃ {v // bits s t v = c} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_of_subtype _ (cell_spec a b c), Fintype.card_of_subtype _ (cell_spec s t c)]
      exact counts c)
  let e := Equiv.ofFiberEquiv f
  have eqb (v) : bits s t (e v) = bits a b v := Equiv.ofFiberEquiv_map f v
  refine ⟨e,fun v => ?_,fun v => ?_⟩
  · have eq := congrArg Prod.fst (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm
  · have eq := congrArg Prod.snd (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm

private def graphEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (SimpleGraph (Fin n)) where
  toFun G := G.comap e.symm
  invFun G := G.comap e
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

theorem friendliness_relabel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (s t : Finset (Fin n)) (h : ∀ v, v ∈ s ↔ e v ∈ t) (v : Fin n) :
    friendliness G s v = friendliness (G.comap e.symm) t (e v) := by
  classical
  unfold friendliness
  congr 2
  all_goals
    apply Finset.card_bijective e e.bijective
    intro w
    simp [h]

theorem joint_count_congr {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) (h : ℝ) :
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G a v : ℝ)) ∧ ∀ v, h ≤ (friendliness G b v : ℝ)).card =
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  obtain ⟨e,ea,eb⟩ := relabel_cuts a b s t ha hb hs ht hk
  apply Finset.card_bijective (graphEquiv e) (graphEquiv e).bijective
  intro G
  simp only [mem_filter,mem_univ,true_and]
  have tr (p q : Finset (Fin (2*m))) (hp : ∀ v, v ∈ p ↔ e v ∈ q) :
      (∀ v, h ≤ (friendliness G p v : ℝ)) ↔ ∀ v, h ≤ (friendliness (graphEquiv e G) q v : ℝ) := by
    constructor
    · intro H w
      obtain ⟨v,rfl⟩ := e.surjective w
      change h ≤ (friendliness (G.comap e.symm) q (e v) : ℝ)
      rw [← friendliness_relabel G e p q hp v]
      exact H v
    · intro H v
      rw [friendliness_relabel G e p q hp v]
      exact H (e v)
  exact and_congr (tr a s ea) (tr b t eb)

end Green91CutOrbit
end

section
/- Uniform graph probability formulas from the merged Green91.green_91 proof. -/
open Filter Asymptotics MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace Green91Proof

open Green91
open scoped Classical

/- ## Section 1: Bridge between `prob n` and finite counting -/

section Bridge

lemma prob_eq_card_mul (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ((Finset.univ.filter P).card : ENNReal) * ((1 / 2 : ENNReal) ^ n.choose 2) := by
  unfold prob
  set μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  have hsingle : ∀ G : SimpleGraph (Fin n), μ {G} = (1 / 2 : ENNReal) ^ n.choose 2 := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton]
    have hp : (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    have hsp : (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 - 1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    rw [hp, hsp, ← pow_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have hsub : G.edgeSet ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ :=
        SimpleGraph.edgeSet_subset_compl_diagSet G
      calc G.edgeSet.ncard ≤ ((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = Nat.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := Nat.card_coe_set_eq _
        _ = Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := (Fintype.card_eq_nat_card).symm
        _ = n.choose 2 := by
            have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
            rwa [Fintype.card_fin] at h0
    rw [Nat.add_sub_of_le hle]
  have hset : {G : SimpleGraph (Fin n) | P G} =
      ⋃ G ∈ (Finset.univ.filter P : Finset (SimpleGraph (Fin n))),
        ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hset, measure_biUnion_finset]
  · simp [hsingle]
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 hne
  · intro G _
    have h1 : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) := by
      ext H
      simp
    rw [h1]
    apply SimpleGraph.measurable_edgeSet
    have h2 : ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) =
        ⋂ e : Sym2 (Fin n), {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} := by
      ext s
      simp [Set.ext_iff]
    rw [h2]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ G.edgeSet
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s} := by ext s; simp [he]
      rw [h3]
      exact measurableSet_mem e
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s}ᶜ := by ext s; simp [he]
      rw [h3]
      exact (measurableSet_mem e).compl

lemma prob_eq_ofReal_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal
      (((Finset.univ.filter P).card : ℝ) / (2 ^ n.choose 2 : ℝ)) := by
  rw [prob_eq_card_mul]
  symm
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [← inv_pow, ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp
end Bridge
end Green91Proof
end

section
/- Exact first and second moments for balanced cuts in uniform random graphs. -/
namespace Green91CutMoments
open Finset Green91 Green91Overlap
open scoped Classical
abbrev V (m : ℕ) := Fin (2*m)
abbrev Graph (m : ℕ) := SimpleGraph (V m)

def qualifies {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : Prop :=
  ∀ v, h ≤ (friendliness G s v : ℝ)

noncomputable def count {m : ℕ} (h : ℝ) (G : Graph m) : ℕ :=
  ((cuts m).filter (qualifies h G)).card

noncomputable def joint {m : ℕ} (h : ℝ) (s t : Finset (V m)) : ℕ :=
  (univ.filter fun G : Graph m => qualifies h G s ∧ qualifies h G t).card

private theorem cuts_nonempty (m : ℕ) : (cuts m).Nonempty :=
  powersetCard_nonempty.mpr (by simp; omega)

noncomputable def base (m : ℕ) := (cuts_nonempty m).choose

theorem base_card (m : ℕ) : (base m).card = m := (mem_powersetCard.mp (cuts_nonempty m).choose_spec).2

private theorem have_mate {m k : ℕ} (hk : k ≤ m) :
    (((cuts m).filter fun t => (t ∩ base m).card = k)).Nonempty := by
  apply card_pos.mp
  rw [overlap_count _ (base_card _) k]
  exact pow_pos (Nat.choose_pos hk) _

noncomputable def mate (m k : ℕ) : Finset (V m) := if h : k ≤ m then (have_mate h).choose else base m

theorem mate_spec {m k : ℕ} (hk : k ≤ m) :
    (mate m k).card = m ∧ (mate m k ∩ base m).card = k := by
  rw [mate,dif_pos hk]
  obtain ⟨hb,hi⟩ := mem_filter.mp (have_mate hk).choose_spec
  exact ⟨(mem_powersetCard.mp hb).2,hi⟩

noncomputable def single (m : ℕ) (h : ℝ) := joint h (base m) (base m)
noncomputable def pair (m : ℕ) (h : ℝ) (k : ℕ) := joint h (mate m k) (base m)
noncomputable def weight {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : ℝ :=
  if qualifies h G s then 1 else 0

private theorem count_sum {m} (h : ℝ) (G : Graph m) :
    (count h G : ℝ) = ∑ s ∈ cuts m, weight h G s := by
  simp only [count,weight,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem weight_joint {m} (h : ℝ) (s t : Finset (V m)) :
    (∑ G : Graph m, weight h G s * weight h G t) = (joint h s t : ℝ) := by
  unfold joint
  rw [Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro G _
  by_cases a : qualifies h G s <;> by_cases b : qualifies h G t <;> simp [weight,a,b]

private theorem joint_raw {m} (h : ℝ) (s t : Finset (V m)) : joint h s t =
    (univ.filter fun G : Graph m => (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  unfold joint
  congr 1
  ext G
  constructor <;> intro hG <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩

theorem joint_eq_pair {m} (h : ℝ) {s t : Finset (V m)} (hs : s ∈ cuts m) (ht : t ∈ cuts m) :
    joint h t s = pair m h (t ∩ s).card := by
  have sm := (mem_powersetCard.mp hs).2
  have tm := (mem_powersetCard.mp ht).2
  have hk : (t ∩ s).card ≤ m := (card_le_card inter_subset_right).trans_eq sm
  obtain ⟨hm,hi⟩ := mate_spec hk
  unfold pair
  rw [joint_raw,joint_raw]
  exact Green91CutOrbit.joint_count_congr _ _ _ _ tm sm hm (base_card m) hi.symm h

theorem first_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)) = ((2*m).choose m : ℝ) * single m h := by
  simp_rw [count_sum]
  rw [Finset.sum_comm]
  have same (s : Finset (V m)) (hs : s ∈ cuts m) : (∑ G : Graph m, weight h G s) = (single m h : ℝ) := by
    have hc := (mem_powersetCard.mp hs).2
    have eq := Green91CutOrbit.joint_count_congr s s (base m) (base m) hc hc (base_card m) (base_card m)
      (by simp [hc,base_card]) h
    calc
      _ = ∑ G : Graph m, weight h G s * weight h G s := by
        apply sum_congr rfl
        intro G _
        by_cases H : qualifies h G s <;> simp [weight,H]
      _ = _ := by
        rw [weight_joint,single,joint_raw,joint_raw]
        exact_mod_cast eq
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def overlapSum (m : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * pair m h k

theorem second_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)^2) = ((2*m).choose m : ℝ) * overlapSum m h := by
  have expand (G : Graph m) : (count h G : ℝ)^2 =
      ∑ s ∈ cuts m, ∑ t ∈ cuts m, weight h G t * weight h G s := by
    rw [count_sum,pow_two,Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have block (s : Finset (V m)) (hs : s ∈ cuts m) :
      (∑ G : Graph m, ∑ t ∈ cuts m, weight h G t * weight h G s) = overlapSum m h := by
    rw [Finset.sum_comm]
    simp_rw [weight_joint]
    calc
      _ = ∑ t ∈ cuts m, (pair m h (t ∩ s).card : ℝ) :=
        sum_congr rfl fun t ht => congrArg (fun n : ℕ => (n : ℝ)) (joint_eq_pair h hs ht)
      _ = _ := sum_overlap s (mem_powersetCard.mp hs).2 fun k => (pair m h k : ℝ)
  rw [sum_congr rfl block,sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def hits (m : ℕ) (h : ℝ) : Finset (Graph m) :=
  univ.filter fun G => 0 < count h G

theorem finite_second_moment_bound (m : ℕ) (h : ℝ) :
    ((2*m).choose m : ℝ) * (single m h : ℝ)^2 ≤ ((hits m h).card : ℝ) * overlapSum m h := by
  classical
  have H := sq_sum_le_card_mul_sum_sq (s:=hits m h) (f:=fun G : Graph m => (count h G : ℝ))
  have hs₁ : (∑ G ∈ hits m h, (count h G : ℝ)) = ∑ G : Graph m, (count h G : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  have hs₂ : (∑ G ∈ hits m h, (count h G : ℝ)^2) = ∑ G : Graph m, (count h G : ℝ)^2 := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  rw [hs₁,hs₂,first_moment,second_moment] at H
  let B : ℝ := (2*m).choose m
  have bpos : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  apply le_of_mul_le_mul_left (a:=B) _ bpos
  calc
    B * (B * (single m h : ℝ)^2) = (B * single m h)^2 := by ring
    _ ≤ _ := H
    _ = _ := by ring

end Green91CutMoments
end

section
/- Finite lower bound and complement symmetry for the overlap formulation. -/
namespace Green91CutProbability
open Finset Green91 Green91Overlap Green91CutMoments
open scoped Classical

private theorem hit_event (m : ℕ) (h : ℝ) : hits m h = univ.filter (fun G : Graph m =>
    ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  classical
  ext G
  simp [hits,count,cuts,card_pos,Finset.Nonempty,qualifies]

theorem probability_of_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (hp : 0 < single m h)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h ≤
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  let D : ℝ := 2^((2*m).choose 2)
  let A : ℝ := ((2*m).choose m : ℝ) * (single m h : ℝ)^2
  have ap : 0 < A := by
    dsimp only [A]
    exact mul_pos (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))
      (pow_pos (by exact_mod_cast hp) _)
  have dp : 0 < D := by dsimp [D]; positivity
  have hb : D * overlapSum m h ≤ C * A := by simpa [D,A,mul_assoc] using bound
  have cs : A ≤ ((hits m h).card : ℝ) * overlapSum m h := finite_second_moment_bound m h
  have scaled := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (hits m h).card)
  have out : D ≤ ((hits m h).card : ℝ) * C := by
    apply le_of_mul_le_mul_right (a:=A) _ ap
    calc
      D * A ≤ D * (((hits m h).card : ℝ) * overlapSum m h) := mul_le_mul_of_nonneg_left cs dp.le
      _ = ((hits m h).card : ℝ) * (D * overlapSum m h) := by ring
      _ ≤ _ := scaled
      _ = _ := by ring
  rw [Green91Proof.prob_eq_ofReal_card_div]
  apply ENNReal.ofReal_le_ofReal
  calc
    C⁻¹ ≤ ((hits m h).card : ℝ) / D := by
      rw [le_div_iff₀ dp,← div_eq_inv_mul,div_le_iff₀ hc]
      exact out
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ dp.le
      apply Nat.cast_le.mpr
      apply card_le_card
      rw [hit_event]
      exact Eq.le (@Finset.filter_congr_decidable _ _ _ _ (fun _ => Classical.propDecidable _))

theorem probability_of_strict_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h <
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  apply probability_of_overlap_bound m h C hc _ bound.le
  by_contra hn
  have z := Nat.eq_zero_of_not_pos hn
  have nonneg : 0 ≤ (2 : ℝ)^((2*m).choose 2) * overlapSum m h := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [z,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at bound
  exact (not_lt_of_ge nonneg) bound

end Green91CutProbability
end

open Green91 Finset Green91Overlap Green91CutMoments Green91CutProbability
open scoped Classical

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1.H1 := by
  intro m h
  refine ⟨base m,mate m,base_card m,fun k hk => mate_spec hk,?_⟩
  intro C hc hb
  apply probability_of_strict_overlap_bound m h C hc
  let good := fun (G : Graph m) (u : Finset (V m)) => ∀ v, h ≤ (friendliness G u v : ℝ)
  let F : ℕ := (univ.filter fun G : Graph m => good G (base m)).card
  let J := fun k : ℕ => (univ.filter fun G : Graph m => good G (mate m k) ∧ good G (base m)).card
  have f : single m h = F := by
    unfold single joint F
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    exact and_self_iff
  have j (k : ℕ) : pair m h k = J k := by
    unfold pair joint J
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    rfl
  change (2 : ℝ)^((2*m).choose 2) * (∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * (J k : ℝ)) <
      C * ((2*m).choose m : ℝ) * (F : ℝ)^2 at hb
  unfold overlapSum
  simpa only [f,j] using hb
