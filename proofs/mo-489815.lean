import OMAStatements.S_mo_489815
import Mathlib
open OMA.S_mo_489815
private theorem zm {a b : Ordinal} : a.toZFSet ∈ b.toZFSet ↔ a < b := by
  simp [Ordinal.mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff]
theorem OMA.solution : type_of% @OMA.S_mo_489815.main := by
  classical
  rintro ⟨M,j,k,trans,into,el,below,moved,B,fix⟩
  have mem (a b : V) : a ∈ b ↔ j a ∈ j b := el 2 (.mem (.var 0) (.var 1)) ![a,b]
  let c := fun i : Ordinal => Cardinal.aleph (Cardinal.ord (max B Cardinal.aleph0) + i)
  have mono : StrictMono c := fun i t h => Cardinal.aleph_lt_aleph.mpr (by gcongr)
  have large (i) : B ≤ c i := by
    apply Cardinal.ord_le_ord.mp
    rw [Cardinal.ord_aleph]
    exact le_trans (Cardinal.ord_le_ord.mpr (le_max_left ..)) ((le_self_add ..).trans (Ordinal.omega_strictMono.id_le _))
  let G := ZFSet.range (fun i : Set.Iio k => i.val.toZFSet.pair (c i).ord.toZFSet)
  have graph {x y : V} : x.pair y ∈ G ↔ ∃ i : Set.Iio k, x = i.val.toZFSet ∧ y = (c i).ord.toZFSet := by
    simp only [G,ZFSet.mem_range,ZFSet.pair_inj, eq_comm]
  obtain ⟨x,hx,hnot⟩ : ∃ x ∈ j k.toZFSet, x ∉ k.toZFSet := by
    have sub : k.toZFSet ⊆ j k.toZFSet := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      simpa [below _ hi] using (mem _ _).mp (zm.mpr hi)
    by_contra! h
    exact moved (ZFSet.ext fun z => ⟨h z, fun hz => sub hz⟩)
  have hxM := trans _ (into _) _ hx
  have kn : Nonempty (Set.Iio k) := by
    by_contra! he
    have empty : (F.ex (.mem (.var 0) (.var 1))).holds M (j ∘ ![k.toZFSet]) := ⟨x,hxM,hx⟩
    obtain ⟨z,_,hz⟩ := (el _ _ _).mpr empty
    obtain ⟨i,hi,_⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact he.false ⟨i,hi⟩
  let C := ⨆ i : Set.Iio k, c i
  have leC (i : Set.Iio k) : c i ≤ C := le_ciSup (show BddAbove (Set.range fun l : Set.Iio k => c l) from ⟨c k, by rintro _ ⟨l,rfl⟩; exact (mono l.property).le⟩) i
  have fixC := fix C ((large _).trans (leC kn.some))
  let P : F 3 := .imp (.ex (.imp (.imp (.mem (.var 0) (.var 1)) (.ex (.imp (.imp (.mem (.pair (.var 1) (.var 0)) (.var 3)) (.imp (.mem (.var 0) (.var 4)) .bot)) .bot))) .bot)) .bot
  have hp : P.holds Set.univ ![k.toZFSet,G,C.ord.toZFSet] := by
    change ¬ ∃ z ∈ Set.univ, ¬ (z ∈ k.toZFSet → ∃ y ∈ Set.univ, ¬ (z.pair y ∈ G → y ∈ C.ord.toZFSet → False))
    rintro ⟨z,_,hn⟩; apply hn; intro hz
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    refine ⟨_,Set.mem_univ _,fun h => h (graph.mpr ⟨⟨i,hi⟩,rfl,rfl⟩) (zm.mpr ?_)⟩
    apply Cardinal.ord_lt_ord.mpr
    by_cases hnxt : Order.succ i < k
    · exact lt_of_lt_of_le (mono (Order.lt_succ i)) (leC ⟨_,hnxt⟩)
    let R : F 2 := .imp (.ex (.imp (.imp (.mem (.var 0) (.var 1)) (.imp (.imp (.mem (.var 0) (.var 2)) .bot) (.eq (.var 0) (.var 2)))) .bot)) .bot
    have hr : R.holds Set.univ ![k.toZFSet,i.toZFSet] := by
      change ¬ ∃ z ∈ Set.univ, ¬ (z ∈ k.toZFSet → (¬ z ∈ i.toZFSet) → z = i.toZFSet)
      rintro ⟨z,_,hnr⟩; apply hnr; intro hz hnz
      obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      congr 1
      exact le_antisymm (le_of_not_gt fun h => hnxt ((Order.succ_le_of_lt h).trans_lt hb)) (le_of_not_gt fun h => hnz (zm.mpr h))
    have ht := (el _ _ _).mp hr
    change ¬ ∃ z ∈ M, ¬ (z ∈ j k.toZFSet → (¬ z ∈ j i.toZFSet) → z = j i.toZFSet) at ht
    rw [below _ hi] at ht
    exfalso; apply ht; refine ⟨x,hxM,fun h => hnot ?_⟩
    by_cases hxi : x ∈ i.toZFSet
    · obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxi
      exact zm.mpr (hb.trans hi)
    · rw [h hx hxi]; exact zm.mpr hi
  have hh := (el _ _ _).mp hp
  change ¬ ∃ z ∈ M, ¬ (z ∈ j k.toZFSet → ∃ y ∈ M, ¬ (z.pair y ∈ j G → y ∈ j C.ord.toZFSet → False)) at hh
  obtain ⟨y,hy,hg,hyC⟩ : ∃ y ∈ M, x.pair y ∈ j G ∧ y ∈ j C.ord.toZFSet := by classical by_contra! hn; exact hh ⟨x,hxM,fun h => by obtain ⟨y,hy,hnn⟩ := h hx; exact hnn (hn y hy)⟩
  rw [fixC] at hyC
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyC
  obtain ⟨i,hi⟩ : ∃ i : Set.Iio k, a < (c i).ord := by
    by_contra! h
    have : C ≤ a.card := ciSup_le fun i => by simpa using Ordinal.card_le_card (h i)
    exact ha.not_ge ((Cardinal.ord_le_ord.mpr this).trans (Cardinal.ord_le.mpr le_rfl))
  let Q : F 3 := .imp (.ex (.ex (.imp (.imp (.mem (.pair (.var 1) (.var 0)) (.var 2)) (.imp (.mem (.var 0) (.var 3)) (.mem (.var 1) (.var 4)))) .bot))) .bot
  have hq : Q.holds Set.univ ![G,(c i).ord.toZFSet,i.val.toZFSet] := by
    change ¬ ∃ z ∈ Set.univ, ∃ w ∈ Set.univ, ¬ (z.pair w ∈ G → w ∈ (c i).ord.toZFSet → z ∈ i.val.toZFSet)
    rintro ⟨z,_,w,_,hn⟩; apply hn; intro g h
    obtain ⟨l,rfl,rfl⟩ := graph.mp g
    exact zm.mpr (mono.lt_iff_lt.mp (Cardinal.ord_lt_ord.mp (zm.mp h)))
  have h := (el _ _ _).mp hq
  change ¬ ∃ z ∈ M, ∃ w ∈ M, ¬ (z.pair w ∈ j G → w ∈ j (c i).ord.toZFSet → z ∈ j i.val.toZFSet) at h
  rw [fix _ (large _),below _ i.property] at h
  push_neg at h
  have hz := h x hxM _ hy hg (zm.mpr hi)
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  exact hnot (zm.mpr (hb.trans i.property))
