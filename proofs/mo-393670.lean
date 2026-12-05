import OMAStatements.S_mo_393670
import Mathlib

open OMA.S_mo_393670

private theorem bits_inj {n m : ℕ} : Function.Injective (@bits n m) := by
  intro A B h
  have e := List.ofFn_injective h
  funext i j
  simpa using congrFun e (finProdFinEquiv (i,j))

private theorem reflS {n m} (s : Bool) (A : Diagram n m) : Same s A A := by
  refine ⟨1, 1, fun _ => false, ?_, ?_⟩
  · simp
  · funext i j
    simp [transform]

private theorem transS {n m} {s : Bool} {A B C : Diagram n m}
    (h : Same s A B) (k : Same s B C) : Same s A C := by
  obtain ⟨p,q,f,hf,rfl⟩ := h
  obtain ⟨r,t,g,hg,rfl⟩ := k
  refine ⟨r.trans p, t.trans q, fun j => (f (t j)).xor (g j), ?_, ?_⟩
  · intro j hj
    by_cases e : f (t j) = true
    · exact hf _ e
    · by_cases d : g j = true
      · exact hg _ d
      · simp_all
  · funext i j
    simp [transform, Bool.xor_assoc]

private theorem symmS {n m} {s : Bool} {A B : Diagram n m}
    (h : Same s A B) : Same s B A := by
  obtain ⟨p,q,f,hf,rfl⟩ := h
  refine ⟨p.symm, q.symm, fun j => f (q.symm j), fun j => hf _, ?_⟩
  funext i j
  simp only [transform, Equiv.apply_symm_apply]
  cases A i j <;> cases f (q.symm j) <;> rfl

private theorem memP {n m} {s : Bool} {A : Diagram n m} {w : List Bool} :
    w ∈ presentations s A ↔ ∃ C : Diagram n m, Same s A C ∧ bits C = w := by
  simp only [presentations, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p,q,f⟩, hf, hw⟩
    exact ⟨_, ⟨p,q,f,hf,rfl⟩, hw⟩
  · rintro ⟨C, ⟨p,q,f,hf,rfl⟩, hw⟩
    exact ⟨⟨p,q,f⟩,hf,hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_393670.main := by
  intro n m s A B
  constructor
  · intro h
    have hne : (presentations s A).Nonempty := ⟨bits A, memP.mpr ⟨A,reflS s A,rfl⟩⟩
    let w := (presentations s A).min' hne
    have ha : w ∈ presentations s A := Finset.min'_mem _ _
    have hh : (presentations s A).min = ↑w := (Finset.coe_min' hne).symm
    have hb : w ∈ presentations s B := Finset.mem_of_min (h.symm.trans hh)
    obtain ⟨C,hAC,eC⟩ := memP.mp ha
    obtain ⟨D,hBD,eD⟩ := memP.mp hb
    have e : C = D := bits_inj (eC.trans eD.symm)
    subst D
    exact transS hAC (symmS hBD)
  · intro h
    congr 1
    ext w
    constructor <;> intro hw <;> obtain ⟨C,hC,e⟩ := memP.mp hw
    · exact memP.mpr ⟨C,transS (symmS h) hC,e⟩
    · exact memP.mpr ⟨C,transS h hC,e⟩
