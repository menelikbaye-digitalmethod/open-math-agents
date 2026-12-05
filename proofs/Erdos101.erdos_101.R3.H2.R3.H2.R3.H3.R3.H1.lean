import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import Mathlib



/-! A simultaneous transversal for any finite set of centers. The weighted greedy argument keeps a (2r+1)^(-4) share of the full four-point supports. -/



namespace SharpThin
open Finset
open scoped Classical BigOperators

variable {α γ : Type*} [DecidableEq α]

/-- The average weighted contribution of one mark cannot decrease after one
vertex is accepted and its closed neighborhood is removed. -/
lemma mark_average (V S : Finset α) (N : α → Finset α) (k d : ℕ)
    (hS : S ⊆ V) (hk : S.card ≤ k) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hind : ∀ x ∈ S, Disjoint S (N x)) :
    V.card * (d+1)^(k-S.card) ≤ ∑ v ∈ V,
      if Disjoint S (N v) then (d+1)^(k-(S.erase v).card) else 0 := by
  classical
  let G := V.filter (fun x => Disjoint S (N x))
  have hSG : S ⊆ G := fun x hx => mem_filter.mpr ⟨hS hx,hind x hx⟩
  have hbad : V \ G ⊆ S.biUnion N := by
    intro v hv
    obtain ⟨hvV,hvG⟩ := mem_sdiff.mp hv
    have hno : ¬Disjoint S (N v) := fun hd => hvG (mem_filter.mpr ⟨hvV,hd⟩)
    obtain ⟨s,hs,hsN⟩ := not_disjoint_iff.mp hno
    exact mem_biUnion.mpr ⟨s,hs,hsym v hvV s (hS hs) hsN⟩
  have hmiss : (V \ G).card ≤ S.card*d := calc
    _ ≤ ∑ s ∈ S, (N s).card := (card_le_card hbad).trans card_biUnion_le
    _ ≤ ∑ _ ∈ S,d := sum_le_sum (fun s hs => hdeg s (hS hs))
    _ = _ := by simp
  let w := (d+1)^(k-S.card)
  have hmass : V.card ≤ (G \ S).card + S.card*(d+1) := by
    have h₁ := card_sdiff_add_card_eq_card (show G ⊆ V from filter_subset _ _)
    have h₂ := card_sdiff_add_card_eq_card hSG
    nlinarith only [h₁,h₂,hmiss]
  have hkeep (s) (hs : s ∈ S) : (d+1)^(k-(S.erase s).card) = (d+1)*w := by
    rw [card_erase_of_mem hs]
    have hspos := card_pos.mpr ⟨s,hs⟩
    rw [show k-(S.card-1) = (k-S.card)+1 by omega,pow_succ']
  rw [← sum_filter]
  change V.card*w ≤ ∑ v ∈ G, (d+1)^(k-(S.erase v).card)
  rw [← sum_sdiff hSG]
  have haway : ∀ v ∈ G \ S, (d+1)^(k-(S.erase v).card)=w := by
    intro v hv
    rw [erase_eq_of_notMem (mem_sdiff.mp hv).2]
  rw [sum_const_nat haway, sum_const_nat hkeep]
  simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right w hmass

/-- Choose an independent set whose retained marks dominate their original
weighted mass. Weights depend only on the number of unsupported vertices. -/
theorem select_weighted (N : α → Finset α) (k d : ℕ) (V : Finset α) (D : Finset γ)
    (P : γ → Finset α) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hloop : ∀ x ∈ V, x ∉ N x)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hP : ∀ e ∈ D, P e ⊆ V ∧ (P e).card ≤ k ∧ ∀ x ∈ P e, Disjoint (P e) (N x)) :
    ∃ X ⊆ V, (∀ x ∈ X, ∀ y ∈ X, y ∉ N x) ∧
      (∑ e ∈ D, (d+1)^(k-(P e).card)) ≤ (d+1)^k * (D.filter (fun e => P e ⊆ X)).card := by
  classical
  induction V using Finset.strongInductionOn generalizing D P with
  | _ V ih =>
    by_cases hvne : V.Nonempty
    · let mass := ∑ e ∈ D, (d+1)^(k-(P e).card)
      let step := fun (v : α) (e : γ) => if Disjoint (P e) (N v) then (d+1)^(k-((P e).erase v).card) else 0
      have havg : (∑ _ ∈ V,mass) ≤ ∑ v ∈ V, ∑ e ∈ D, step v e := calc
        _ = ∑ e ∈ D, V.card*(d+1)^(k-(P e).card) := by simp [mass,mul_sum]
        _ ≤ ∑ e ∈ D, ∑ v ∈ V, step v e := sum_le_sum (fun e he =>
          mark_average V (P e) N k d (hP e he).1 (hP e he).2.1 hdeg hsym (hP e he).2.2)
        _ = _ := sum_comm
      obtain ⟨v,hv,hretain⟩ := exists_le_of_sum_le hvne havg
      let V' := V.erase v \ N v
      let D' := D.filter (fun e => Disjoint (P e) (N v))
      let P' := fun e => (P e).erase v
      have hlt : V' ⊂ V := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hv)
      have hsubV : V' ⊆ V := Finset.Subset.trans sdiff_subset (erase_subset _ _)
      have hP' : ∀ e ∈ D', P' e ⊆ V' ∧ (P' e).card ≤ k ∧ ∀ x ∈ P' e, Disjoint (P' e) (N x) := by
        intro e he
        obtain ⟨heD,hdis⟩ := mem_filter.mp he
        obtain ⟨hPV,hk,hind⟩ := hP e heD
        refine ⟨?_, (card_le_card (erase_subset _ _)).trans hk, ?_⟩
        · intro z hz
          obtain ⟨hne,hmem⟩ := mem_erase.mp hz
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hPV hmem⟩,disjoint_left.mp hdis hmem⟩
        · intro x hx
          exact (hind x (mem_of_mem_erase hx)).mono_left (erase_subset _ _)
      obtain ⟨X,hXV,hind,hcount⟩ := ih V' hlt D' P'
        (fun x hx => hdeg x (hsubV hx)) (fun x hx => hloop x (hsubV hx))
        (fun x hx y hy => hsym x (hsubV hx) y (hsubV hy)) hP'
      refine ⟨insert v X, insert_subset hv (hXV.trans hsubV), ?_, ?_⟩
      · intro x hx y hy
        rcases mem_insert.mp hx with hxv | hxX
        · subst x
          rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact hloop _ hv
          · exact (mem_sdiff.mp (hXV hyX)).2
        · rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact fun h => (mem_sdiff.mp (hXV hxX)).2 (hsym _ (hsubV (hXV hxX)) _ hv h)
          · exact hind _ hxX _ hyX
      · have hsums : (∑ e ∈ D, step v e) = ∑ e ∈ D', (d+1)^(k-(P' e).card) := (sum_filter ..).symm
        have hfinal : D'.filter (fun e => P' e ⊆ X) ⊆ D.filter (fun e => P e ⊆ insert v X) := by
          intro e he
          obtain ⟨heD', heX⟩ := mem_filter.mp he
          refine mem_filter.mpr ⟨(mem_filter.mp heD').1, ?_⟩
          intro z hz
          by_cases hvz : z=v
          · exact mem_insert.mpr (Or.inl hvz)
          · exact mem_insert_of_mem (heX (mem_erase.mpr ⟨hvz,hz⟩))
        exact ((hretain.trans_eq hsums).trans hcount).trans (Nat.mul_le_mul_left _ (card_le_card hfinal))
    · have heq := not_nonempty_iff_eq_empty.mp hvne
      have hzero e (he : e ∈ D) : P e = ∅ := by
        apply subset_empty.mp
        exact heq ▸ (hP e he).1
      refine ⟨∅,empty_subset _,by simp,?_⟩
      rw [filter_eq_self.mpr (fun e he => by simp [hzero e he])]
      rw [sum_const_nat (m := (d+1)^k) (fun e he => by simp [hzero e he]),mul_comm]

end SharpThin


namespace PencilGeometry
open EuclideanGeometry Finset
open scoped Classical
theorem pencil_line_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (v b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, v, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨S, hs, hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (S : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..)))
    S.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨v, b -ᵥ v, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨u, hu.symm⟩

theorem radial_injOn_line {v x y : ℝ²} (hv : v ∉ line[ℝ, x, y]) :
    Set.InjOn (fun z : ℝ² => line[ℝ, v, z]) (line[ℝ, x, y] : Set ℝ²) := by
  intro p hp q hq hrad
  by_contra hpq
  have hop := affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hpr : p ∈ line[ℝ,v,p] := right_mem_affineSpan_pair ..
  change line[ℝ,v,p] = line[ℝ,v,q] at hrad
  have hqr : q ∈ line[ℝ,v,p] := by rw [hrad]; exact right_mem_affineSpan_pair ..
  have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne hpr hqr hpq
  exact hv ((hop.symm.trans hsame) ▸ left_mem_affineSpan_pair ℝ v p)


end PencilGeometry

namespace SimultaneousPencils
open EuclideanGeometry Finset
open scoped Classical BigOperators

noncomputable def neighbors (T R : Finset ℝ²) (x : ℝ²) : Finset ℝ² :=
  R.biUnion fun v => ((T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])).erase x

lemma mem_neighbors {T R : Finset ℝ²} {x y : ℝ²} :
    y ∈ neighbors T R x ↔ y ≠ x ∧ y ∈ T \ R ∧ ∃ v ∈ R, line[ℝ,v,y] = line[ℝ,v,x] := by
  simp only [neighbors, mem_biUnion, mem_erase, mem_filter]
  aesop

lemma symmetric_on {T R : Finset ℝ²} {x y : ℝ²} (hx : x ∈ T \ R)
    (edge : y ∈ neighbors T R x) : x ∈ neighbors T R y := by
  obtain ⟨hne, _, v, hv, eq⟩ := mem_neighbors.mp edge
  exact mem_neighbors.mpr ⟨hne.symm, hx, v, hv, eq.symm⟩

lemma neighbors_card {T R : Finset ℝ²}
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (hRT : R ⊆ T) {x : ℝ²} (hx : x ∈ T \ R) :
    (neighbors T R x).card ≤ 2 * R.card := by
  let f (v : ℝ²) := (T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])
  calc
    (neighbors T R x).card ≤ ∑ v ∈ R, ((f v).erase x).card := card_biUnion_le
    _ ≤ ∑ _v ∈ R, 2 := by
      apply sum_le_sum
      intro v hv
      let P := T.filter (fun z => z ∈ line[ℝ,v,x])
      have hvP : v ∈ P := mem_filter.mpr ⟨hRT hv,left_mem_affineSpan_pair ..⟩
      have hnv : x ≠ v := fun h => (mem_sdiff.mp hx).2 (h ▸ hv)
      have hxP : x ∈ P.erase v := mem_erase.mpr ⟨hnv,mem_filter.mpr
        ⟨(mem_sdiff.mp hx).1,right_mem_affineSpan_pair ..⟩⟩
      have sub : (f v).erase x ⊆ (P.erase v).erase x := by
        intro z hz
        obtain ⟨hzx,hzF⟩ := mem_erase.mp hz
        obtain ⟨hzT,eq⟩ := mem_filter.mp hzF
        exact mem_erase.mpr ⟨hzx,mem_erase.mpr
          ⟨fun h => (mem_sdiff.mp hzT).2 (h ▸ hv),
           mem_filter.mpr ⟨(mem_sdiff.mp hzT).1,eq ▸ right_mem_affineSpan_pair ℝ v z⟩⟩⟩
      have count := card_le_card sub
      rw [card_erase_of_mem hxP,card_erase_of_mem hvP] at count
      have cap4 : P.card ≤ 4 := PencilGeometry.pencil_line_bound T cap v x
      omega
    _ = 2 * R.card := by simp [Nat.mul_comm]

lemma support_independent {T R e : Finset ℝ²} (htwo : e.card = 2)
    (hoff : ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∀ x ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)),
      ∀ y ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)), y ∉ neighbors T R x := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp htwo
  intro x hx y hy h
  obtain ⟨hyx,_,v,hv,he⟩ := mem_neighbors.mp h
  have hvL := hoff v hv
  rw [coe_pair] at hvL
  apply hyx
  apply PencilGeometry.radial_injOn_line hvL _ _ he
  · change y ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hy).2
  · change x ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hx).2

lemma direction_injective {T R X : Finset ℝ²} (hX : X ⊆ T \ R)
    (hind : ∀ x ∈ X, ∀ y ∈ X, y ∉ neighbors T R x) :
    ∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²) := by
  intro v hv x hx y hy he
  by_contra h
  exact hind y hy x hx (mem_neighbors.mpr ⟨h,hX hx,v,hv,he⟩)

theorem four_point_thinning (T R : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (hRT : R ⊆ T) (D : Finset (Finset ℝ²))
    (hD : ∀ e ∈ D, e.card = 2 ∧ (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∃ X ⊆ T \ R, (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
      D.card ≤ (2*R.card+1)^4 * (D.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by
  let P (e : Finset ℝ²) := T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  have hP : ∀ e ∈ D, P e ⊆ T \ R ∧ (P e).card ≤ 4 ∧
      ∀ x ∈ P e, Disjoint (P e) (neighbors T R x) := by
    intro e he
    obtain ⟨htwo,hfour,hoff⟩ := hD e he
    refine ⟨?_,hfour.le,?_⟩
    · intro x hx
      have hp := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hp.1,fun h => hoff x h hp.2⟩
    · intro x hx
      exact disjoint_left.mpr (fun _ hy => support_independent htwo hoff x hx _ hy)
  obtain ⟨X,hX,hi,hc⟩ := SharpThin.select_weighted (neighbors T R) 4 (2*R.card) (T \ R) D P
    (fun _ hx => neighbors_card cap hRT hx)
    (fun x _ h => (mem_neighbors.mp h).1 rfl)
    (fun _ hx _ _ => symmetric_on hx) hP
  refine ⟨X, hX, direction_injective hX hi, ?_⟩
  have unitWeight (e) (he : e ∈ D) : (2*R.card+1)^(4-(P e).card) = 1 := by
    rw [show (P e).card = 4 from (hD e he).2.1]
    simp
  simpa only [sum_const_nat unitWeight, Nat.mul_one] using hc

lemma polynomial_le_registered (r : ℕ) : (2*r+1)^4 ≤ 81^r := by
  have hp (s : ℕ) : 2*s+1 ≤ 3^s := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [pow_succ]
      omega
  calc
    (2*r+1)^4 ≤ (3^r)^4 := Nat.pow_le_pow_left (hp r) _
    _ = (3^4)^r := by rw [← pow_mul, Nat.mul_comm r 4, pow_mul]
    _ = 81^r := by norm_num

end SimultaneousPencils

open SimultaneousPencils

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 := by
  intro T R cap hRT D hD
  obtain ⟨X,hX,hi,hc⟩ := four_point_thinning T R cap hRT D hD
  exact ⟨X,hX,hi,hc.trans (Nat.mul_le_mul_right _ (polynomial_le_registered _))⟩
