import OMAStatements.S_opg_a_conjecture_about_direct_product_of_funcoids
import Mathlib.Topology.Compactification.StoneCech

open Filter Set
open OMA.S_opg_a_conjecture_about_direct_product_of_funcoids

namespace PortonDirectProductProof

variable {A B C : Type*}

private theorem ov_comm (x y : Filter A) : Overlap x y ↔ Overlap y x := by
  simp only [Overlap, inf_comm]

private theorem atom_left (u : Ultrafilter A) (x : Filter A) :
    Overlap (u : Filter A) x ↔ (u : Filter A) ≤ x := Ultrafilter.inf_neBot_iff

private theorem atom_right (x : Filter A) (u : Ultrafilter A) :
    Overlap x (u : Filter A) ↔ (u : Filter A) ≤ x :=
  (ov_comm _ _).trans (atom_left _ _)

private theorem ov_iff (x y : Filter A) :
    Overlap x y ↔ ∃ u : Ultrafilter A, (u : Filter A) ≤ x ∧ (u : Filter A) ≤ y := by
  unfold Overlap
  rw [← Filter.exists_ultrafilter_iff]
  simp only [le_inf_iff]

private theorem atom_pair (f : Funcoid A B) (u : Ultrafilter A) (v : Ultrafilter B) :
    (v : Filter B) ≤ f.forward u ↔ (u : Filter A) ≤ f.reverse v :=
  (atom_right _ _).symm.trans ((f.compatible _ _).trans (atom_left _ _))

private theorem image_atom (f : Funcoid A B) (x : Filter A) (v : Ultrafilter B) :
    (v : Filter B) ≤ f.forward x ↔
      ∃ u : Ultrafilter A, (u : Filter A) ≤ x ∧ (v : Filter B) ≤ f.forward u := by
  rw [← atom_right, f.compatible, ov_iff]
  simp only [atom_pair]

private theorem below_iff (f g : Funcoid A B) :
    Below f g ↔ ∀ (u : Ultrafilter A) (v : Ultrafilter B),
      (v : Filter B) ≤ f.forward u → (v : Filter B) ≤ g.forward u := by
  constructor
  · exact fun h u v hv => hv.trans (h u)
  · intro h x
    apply Filter.le_iff_ultrafilter.mpr
    intro v hv
    obtain ⟨u, hu, huv⟩ := (image_atom f x v).mp hv
    exact (image_atom g x v).mpr ⟨u, hu, h u v huv⟩

private theorem forward_mono (f : Funcoid A B) : Monotone f.forward := by
  intro x y h
  apply Filter.le_iff_ultrafilter.mpr
  intro v hv
  obtain ⟨u, hu, huv⟩ := (image_atom f x v).mp hv
  exact (image_atom f y v).mpr ⟨u, hu.trans h, huv⟩

private theorem has_image (f : Funcoid A B) (hm : Monovalued f) (ht : Entire f)
    (u : Ultrafilter A) : ∃ v : Ultrafilter B, f.forward u = (v : Filter B) := by
  have hov := (f.compatible u (f.forward u)).mpr ((atom_left _ _).mpr (ht u))
  obtain ⟨v, hv, _⟩ := (ov_iff _ _).mp hov
  exact ⟨v, le_antisymm (((forward_mono f) ((atom_pair f u v).mp hv)).trans (hm v)) hv⟩

private def atomsOf (x : Filter A) : Set (Ultrafilter A) := {u | (u : Filter A) ≤ x}

private theorem closed_atoms (x : Filter A) : IsClosed (atomsOf x) := by
  have he : atomsOf x = ⋂ s ∈ x, {u : Ultrafilter A | s ∈ u} := by
    ext u
    simp only [atomsOf, mem_ofPred_eq, mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => ultrafilter_isClosed_basic s

private noncomputable def joinAtoms (S : Set (Ultrafilter A)) : Filter A :=
  ⨆ u ∈ S, (u : Filter A)

private theorem in_join (S : Set (Ultrafilter A)) (hS : IsClosed S) (u : Ultrafilter A) :
    (u : Filter A) ≤ joinAtoms S ↔ u ∈ S := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨_, ⟨t, rfl⟩, ht, hsub⟩ :=
      ultrafilterBasis_is_basis.isOpen_iff.mp hS.isOpen_compl u hn
    have hle : joinAtoms S ≤ Filter.principal tᶜ := by
      apply iSup_le
      intro v
      apply iSup_le
      intro hv
      apply Filter.le_principal_iff.mpr
      exact Ultrafilter.compl_mem_iff_notMem.mpr fun ht' => hsub ht' hv
    exact (Ultrafilter.compl_mem_iff_notMem.mp (Filter.le_principal_iff.mp (h.trans hle))) ht
  · intro h
    exact le_iSup_of_le u (le_iSup_of_le h le_rfl)

private theorem map_continuous (f : Funcoid A B) (h : Ultrafilter A → Ultrafilter B)
    (hh : ∀ u : Ultrafilter A, f.forward u = (h u : Filter B)) : Continuous h := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  have he : h ⁻¹' S = atomsOf (f.reverse (joinAtoms S)) := by
    ext u
    change h u ∈ S ↔ (u : Filter A) ≤ f.reverse (joinAtoms S)
    calc
      _ ↔ (h u : Filter B) ≤ joinAtoms S := (in_join S hS _).symm
      _ ↔ Overlap (f.forward u) (joinAtoms S) := by rw [hh, atom_left]
      _ ↔ Overlap (u : Filter A) (f.reverse (joinAtoms S)) := f.compatible _ _
      _ ↔ _ := atom_left _ _
  rw [he]
  exact closed_atoms _

private def graph (f : Funcoid A B) : Set (Ultrafilter A × Ultrafilter B) :=
  {p | (p.2 : Filter B) ≤ f.forward p.1}

private theorem closed_graph (f : Funcoid A B) : IsClosed (graph f) := by
  classical
  have he : graph f = ⋂ s : Set B,
      Prod.snd ⁻¹' {v : Ultrafilter B | s ∈ v}ᶜ ∪
        Prod.fst ⁻¹' atomsOf (f.reverse (Filter.principal s)) := by
    ext ⟨u, v⟩
    simp only [graph, atomsOf, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_compl_iff]
    constructor
    · intro hv s
      by_cases hs : s ∈ v
      · right
        apply (atom_left _ _).mp
        apply (f.compatible _ _).mp
        exact (ov_iff _ _).mpr ⟨v, hv, Filter.le_principal_iff.mpr hs⟩
      · exact Or.inl hs
    · intro h s hs
      by_contra hn
      have hc : sᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.mpr hn
      have hr := (h sᶜ).resolve_left (not_not_intro hc)
      obtain ⟨w, hw, hwc⟩ := (ov_iff _ _).mp ((f.compatible _ _).mpr ((atom_left _ _).mpr hr))
      exact (Ultrafilter.compl_mem_iff_notMem.mp (Filter.le_principal_iff.mp hwc)) (hw hs)
  rw [he]
  exact isClosed_iInter fun s =>
    (((ultrafilter_isOpen_basic s).isClosed_compl).preimage continuous_snd).union
      ((closed_atoms _).preimage continuous_fst)

private noncomputable def rectangle (b : Filter B) (c : Filter C) : Funcoid B C where
  forward := productAction b c
  reverse := productAction c b
  compatible x y := by
    classical
    by_cases hx : Overlap x b <;> by_cases hy : Overlap y c <;>
      simp only [productAction, hx, hy, if_true, if_false] <;>
      simp_all [Overlap, Filter.neBot_iff, inf_comm]

private theorem rect_below (v : Ultrafilter B) (w : Ultrafilter C) (r : Funcoid B C) :
    Below (rectangle (v : Filter B) w) r ↔ (v,w) ∈ graph r := by
  classical
  constructor
  · intro hr
    have hv : Overlap (v : Filter B) v := (atom_left _ _).mpr le_rfl
    simpa [rectangle,productAction,hv, graph] using hr (v : Filter B)
  · intro h y
    change productAction (v : Filter B) (w : Filter C) y ≤ r.forward y
    by_cases hy : Overlap y (v : Filter B)
    · simpa [productAction, hy] using
        (show (w : Filter C) ≤ r.forward v from h).trans (forward_mono r ((atom_right _ _).mp hy))
    · simp [productAction, hy]

private theorem meets_iff (f g : Funcoid B C) :
    MeetNonzero f g ↔ ∃ (v : Ultrafilter B) (w : Ultrafilter C),
      (v,w) ∈ graph f ∧ (v,w) ∈ graph g := by
  constructor
  · rintro ⟨k, hkf, hkg, x, hx⟩
    obtain ⟨w, hw⟩ := Filter.exists_ultrafilter_iff.mpr hx
    obtain ⟨v, _, hv⟩ := (image_atom k x w).mp hw
    exact ⟨v, w, hv.trans (hkf v), hv.trans (hkg v)⟩
  · rintro ⟨v, w, hf, hg⟩
    refine ⟨rectangle v w, (rect_below v w f).mpr hf, (rect_below v w g).mpr hg, v, ?_⟩
    have hv : Overlap (v : Filter B) v := (atom_left _ _).mpr le_rfl
    simpa [rectangle,productAction,hv] using w.neBot

/-- Restrict the two given operations to a common source filter. -/
private def spanAt (f : Funcoid A B) (g : Funcoid A C) (x : Filter A) : Funcoid B C where
  forward y := g.forward (x ⊓ f.reverse y)
  reverse z := f.forward (x ⊓ g.reverse z)
  compatible y z := by
    calc
      _ ↔ Overlap (x ⊓ f.reverse y) (g.reverse z) := g.compatible _ _
      _ ↔ Overlap (x ⊓ g.reverse z) (f.reverse y) := by simp only [Overlap, inf_right_comm]
      _ ↔ Overlap (f.forward (x ⊓ g.reverse z)) y := (f.compatible _ _).symm
      _ ↔ _ := ov_comm _ _

private theorem span_graph (f : Funcoid A B) (g : Funcoid A C) (x : Filter A)
    (v : Ultrafilter B) (w : Ultrafilter C) :
    (v,w) ∈ graph (spanAt f g x) ↔ ∃ u : Ultrafilter A, (u : Filter A) ≤ x ∧
      (u,v) ∈ graph f ∧ (u,w) ∈ graph g := by
  change (w : Filter C) ≤ g.forward (x ⊓ f.reverse v) ↔ _
  rw [image_atom]
  simp only [graph, mem_ofPred_eq, le_inf_iff, atom_pair f, and_assoc]

private theorem span_at_points (f : Funcoid A B) (g : Funcoid A C)
    (h : Ultrafilter A → Ultrafilter B) (k : Ultrafilter A → Ultrafilter C)
    (hh : ∀ u : Ultrafilter A, f.forward u = (h u : Filter B))
    (hk : ∀ u : Ultrafilter A, g.forward u = (k u : Filter C))
    (x : Filter A) (v : Ultrafilter B) (w : Ultrafilter C) :
    (v,w) ∈ graph (spanAt f g x) ↔
      ∃ u : Ultrafilter A, (u : Filter A) ≤ x ∧ v = h u ∧ w = k u := by
  rw [span_graph]
  simp only [graph, mem_ofPred_eq, hh, hk, Ultrafilter.coe_le_coe]

end PortonDirectProductProof

open PortonDirectProductProof

theorem OMA.solution : type_of% @OMA.S_opg_a_conjecture_about_direct_product_of_funcoids.main := by
  intro A B C f g hmf htf hmg htg
  classical
  choose h hh using has_image f hmf htf
  choose k hk using has_image g hmg htg
  let pair : Ultrafilter A → Ultrafilter B × Ultrafilter C := fun u => (h u, k u)
  have cont : Continuous pair := (map_continuous f h hh).prodMk (map_continuous g k hk)
  let back (r : Funcoid B C) : Filter A := joinAtoms (pair ⁻¹' graph r)
  have back_atom (r : Funcoid B C) (u : Ultrafilter A) :
      (u : Filter A) ≤ back r ↔ (h u, k u) ∈ graph r :=
    in_join _ ((closed_graph r).preimage cont) _
  have compat (x : Filter A) (r : Funcoid B C) :
      MeetNonzero (spanAt f g x) r ↔ Overlap x (back r) := by
    rw [meets_iff, ov_iff]
    constructor
    · rintro ⟨v, w, hspan, hr⟩
      obtain ⟨u, hu, rfl, rfl⟩ := (span_at_points f g h k hh hk x v w).mp hspan
      exact ⟨u, hu, (back_atom r u).mpr hr⟩
    · rintro ⟨u, hu, hr⟩
      exact ⟨h u, k u, (span_at_points f g h k hh hk x _ _).mpr ⟨u, hu, rfl, rfl⟩,
        (back_atom r u).mp hr⟩
  refine ⟨⟨spanAt f g, back, compat⟩, ?_⟩
  intro x r
  change Below (spanAt f g x) r ↔ _
  constructor
  · intro upper u hu
    rw [hh, hk]
    apply (rect_below (h u) (k u) r).mpr
    apply (below_iff _ _).mp upper
    exact (span_at_points f g h k hh hk x _ _).mpr ⟨u, hu, rfl, rfl⟩
  · intro bound
    apply (below_iff _ _).mpr
    intro v w hspan
    obtain ⟨u, hu, rfl, rfl⟩ := (span_at_points f g h k hh hk x v w).mp hspan
    apply (rect_below (h u) (k u) r).mp
    intro y
    change productAction (h u : Filter B) (k u : Filter C) y ≤ r.forward y
    simpa only [hh, hk] using bound u hu y
