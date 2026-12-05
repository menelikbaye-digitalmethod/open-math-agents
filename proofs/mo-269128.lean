import OMAStatements.S_mo_269128
import Mathlib

namespace OMA.S_mo_269128

private def xTop : TopologicalSpace (Fin 4) where
  IsOpen s := (0 ∈ s → 1 ∈ s) ∧ (2 ∈ s → 3 ∈ s)
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial⟩
  isOpen_inter _ _ h k := ⟨fun m => ⟨h.1 m.1, k.1 m.2⟩, fun m => ⟨h.2 m.1, k.2 m.2⟩⟩
  isOpen_sUnion _ h := ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, (h s hs).1 hx⟩,
    fun ⟨s, hs, hx⟩ => ⟨s, hs, (h s hs).2 hx⟩⟩

private def yTop : TopologicalSpace (Fin 3) where
  IsOpen s := (0 ∈ s → 1 ∈ s) ∧ (1 ∈ s → 2 ∈ s)
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial⟩
  isOpen_inter _ _ h k := ⟨fun m => ⟨h.1 m.1, k.1 m.2⟩, fun m => ⟨h.2 m.1, k.2 m.2⟩⟩
  isOpen_sUnion _ h := ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, (h s hs).1 hx⟩,
    fun ⟨s, hs, hx⟩ => ⟨s, hs, (h s hs).2 hx⟩⟩

private def e : Fin 4 → Fin 3 := ![0, 1, 1, 2]
private def b : Fin 2 → Fin 3 := ![0, 2]
private def f (_ : Bool) : Fin 4 := 1
private def g (_ : Bool) : Fin 4 := 2
private def r (_ : Bool) : Fin 3 := 1

private theorem ce : @Continuous (Fin 4) (Fin 3) xTop yTop e := by
  letI := xTop
  letI := yTop
  exact continuous_def.mpr fun _ hs => hs

private theorem co : @Coend Bool (Fin 4) (Fin 3) ⊥ xTop yTop f g e := by
  letI := xTop
  letI := yTop
  letI : TopologicalSpace Bool := ⊥
  refine ⟨ce, rfl, ?_⟩
  intro Z _ h hc hh
  have hh' : h 1 = h 2 := congrFun hh false
  let k : Fin 3 → Z := ![h 0, h 1, h 3]
  have hk : k ∘ e = h := by
    funext i
    fin_cases i <;> simp [k, e, hh']
  refine ⟨k, ⟨?_, hk⟩, ?_⟩
  · apply continuous_def.mpr
    intro s hs
    have h₀ := (continuous_def.mp hc) s hs
    change (h 0 ∈ s → h 1 ∈ s) ∧ (h 2 ∈ s → h 3 ∈ s) at h₀
    change (h 0 ∈ s → h 1 ∈ s) ∧ (h 1 ∈ s → h 3 ∈ s)
    simpa only [hh'] using h₀
  · intro k' hk'
    have he : Function.Surjective e := by
      intro j
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    funext j
    obtain ⟨i, rfl⟩ := he j
    exact (congrFun hk'.2 i).trans (congrFun hk i).symm

private theorem openLeft : @IsOpen (Fin 4) xTop {0, 1} := by
  change (0 ∈ ({0, 1} : Set (Fin 4)) → 1 ∈ ({0, 1} : Set (Fin 4))) ∧
    (2 ∈ ({0, 1} : Set (Fin 4)) → 3 ∈ ({0, 1} : Set (Fin 4)))
  decide

private theorem openRight : @IsOpen (Fin 4) xTop {2, 3} := by
  change (0 ∈ ({2, 3} : Set (Fin 4)) → 1 ∈ ({2, 3} : Set (Fin 4))) ∧
    (2 ∈ ({2, 3} : Set (Fin 4)) → 3 ∈ ({2, 3} : Set (Fin 4)))
  decide

private def h (z : Restrict b e) : Bool := decide (z.1.1 = 0)

private def reprPoint : Bool → Restrict b e
  | true => ⟨(0, 0), rfl⟩
  | false => ⟨(1, 3), rfl⟩

private theorem leftInv : Function.LeftInverse reprPoint h := by
  intro z
  obtain ⟨⟨i,j⟩, hj⟩ := z
  change b i = e j at hj
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact (by decide : ¬ (_ = _)) hj)

private theorem rightInv : Function.RightInverse reprPoint h := by
  intro t
  cases t <;> rfl

private theorem fibers (z : Restrict b e) :
    (h z = true ↔ z.1.2 ∈ ({0, 1} : Set (Fin 4))) ∧
    (h z = false ↔ z.1.2 ∈ ({2, 3} : Set (Fin 4))) := by
  obtain ⟨t, rfl⟩ := leftInv.surjective z
  cases t
  · change (false = true ↔ (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4))) ∧
      (false = false ↔ (3 : Fin 4) ∈ ({2, 3} : Set (Fin 4)))
    decide
  · change (true = true ↔ (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4))) ∧
      (true = false ↔ (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)))
    decide

end OMA.S_mo_269128

open OMA.S_mo_269128 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269128.main) := by
  intro H
  letI : TopologicalSpace (Fin 3) := yTop
  letI : TopologicalSpace (Fin 4) := xTop
  letI : TopologicalSpace Bool := ⊥
  letI : TopologicalSpace (Fin 2) := TopologicalSpace.induced b yTop
  let w : Bool → Fin 2 := fun t => (reprPoint t).1.1
  have hw : Continuous w := continuous_bot
  have hb : Continuous b := continuous_induced_dom
  have hh : Continuous h := by
    have hc : Continuous (fun z : Restrict b e => z.1.2) := continuous_snd.comp continuous_subtype_val
    have aux : ∀ i : Bool, IsOpen (h ⁻¹' {i}) := by
      intro i
      cases i
      · convert openRight.preimage hc using 1
        ext z
        exact (fibers z).2
      · convert openLeft.preimage hc using 1
        ext z
        exact (fibers z).1
    rw [continuous_def]
    intro u _
    rw [show h ⁻¹' u = ⋃ i : u, h ⁻¹' {i.1} by ext z; simp]
    exact isOpen_iUnion fun i => aux i.1
  have co' : Coend (restrictMap (b := b) f (show e ∘ f = r from rfl))
      (restrictMap (b := b) g (show e ∘ g = r from rfl)) h := by
    refine ⟨hh, rfl, ?_⟩
    intro Z _ l _ _
    refine ⟨l ∘ reprPoint, ⟨continuous_bot, ?_⟩, ?_⟩
    · funext z
      exact congrArg l (leftInv z)
    · intro m hm
      funext t
      exact (congrArg m (rightInv t).symm).trans (congrFun hm.2 (reprPoint t))
  have hwh : w ∘ h = (fun z => z.1.1) := by
    funext z
    exact congrArg (fun u : Restrict b e => u.1.1) (leftInv z)
  obtain ⟨k, kc, _, ke⟩ := H (Fin 2) (Fin 3) Bool (Fin 4) (Fin 3) Bool b e id r w f g e h
    hb ce continuous_id continuous_const hw continuous_const continuous_const rfl rfl rfl co co' hwh
  let s : Fin 2 → Restrict b (id : Fin 3 → Fin 3) := fun i => ⟨(i,b i), rfl⟩
  have sc : Continuous s := (continuous_id.prodMk hb).subtype_mk _
  have hc := kc.comp sc
  have eq : k ∘ s = (fun i : Fin 2 => decide (i = 0)) := by
    funext i
    fin_cases i
    · exact congrFun ke ⟨(0,0), rfl⟩
    · exact congrFun ke ⟨(1,3), rfl⟩
  rw [eq, continuous_def] at hc
  have op := hc ({true} : Set Bool) (by trivial)
  change ∃ v : Set (Fin 3), IsOpen v ∧ b ⁻¹' v = (fun i : Fin 2 => decide (i = 0)) ⁻¹' {true} at op
  obtain ⟨v, hv, he⟩ := op
  have hz : (0 : Fin 3) ∈ v := by
    change (0 : Fin 2) ∈ b ⁻¹' v
    rw [he]
    rfl
  have ht : (2 : Fin 3) ∈ v := hv.2 (hv.1 hz)
  change (1 : Fin 2) ∈ b ⁻¹' v at ht
  rw [he] at ht
  change false = true at ht
  cases ht
