import OMAStatements.S_arxiv_2402_02199
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-! A reduction of the two-neighborly box conjecture to its published lower
construction and a covering question about pairs with exactly one conflict.
Prepared by Kiyan1929 with Codex. The two hypotheses are separate open Lean steps. -/
namespace OMA.R_arxiv_2402_02199_R1
open OMA.S_arxiv_2402_02199

private theorem self_zero {d : ℕ} (u : Word d) : distance u u = 0 := by
  classical
  simp only [distance, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  cases h : u j with
  | none => simp
  | some b => cases b <;> simp

private theorem cube_bound {d : ℕ} (S : Finset (Word d))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2) :
    S.card ≤ 2^d := by
  classical
  let fill : Word d → (Fin d → Bool) := fun u j => (u j).getD false
  have hinj : Set.InjOn fill (↑S : Set (Word d)) := by
    intro u hu v hv h
    by_contra hne
    have hpos : 0 < (Finset.univ.filter (fun j =>
      (u j = some false ∧ v j = some true) ∨ (u j = some true ∧ v j = some false))).card :=
      (hS u hu v hv hne).1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have heq := congrFun h j
    rcases (Finset.mem_filter.mp hj).2 with ⟨hu',hv'⟩ | ⟨hu',hv'⟩ <;>
      simp [fill, hu', hv'] at heq
  calc
    S.card = (S.image fill).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin d → Bool) := Finset.card_le_univ _
    _ = 2^d := by simp

private theorem project_clear {d : ℕ} (A : Finset (Word (d+1))) (i : Fin (d+1))
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2)
    (clear : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → distance u v = 1 →
      ¬ ((u i = some false ∧ v i = some true) ∨ (u i = some true ∧ v i = some false))) :
    A.card ∈ codeSizes d := by
  classical
  let drop (u : Word (d+1)) : Word d := fun j => u (i.succAbove j)
  let conflicts (u v : Word (d+1)) := Finset.univ.filter (fun j =>
    (u j = some false ∧ v j = some true) ∨ (u j = some true ∧ v j = some false))
  have proj (u v : Word (d+1)) : distance (drop u) (drop v) = ((conflicts u v).erase i).card := by
    unfold distance
    apply Finset.card_bij (fun j _ => i.succAbove j)
    · intro j hj
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩⟩
    · intro j hj k hk h
      exact Fin.succAbove_right_injective h
    · intro j hj
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq_iff.mpr hn
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩
      simpa only [drop,hk] using (Finset.mem_filter.mp hm).2
  have pair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      1 ≤ distance (drop u) (drop v) ∧ distance (drop u) (drop v) ≤ 2 := by
    intro u hu v hv hn
    obtain ⟨hl,hh⟩ := hA u hu v hv hn
    change 1 ≤ (conflicts u v).card at hl
    change (conflicts u v).card ≤ 2 at hh
    rw [proj]
    by_cases h : i ∈ conflicts u v
    · have hc := Finset.card_erase_add_one h
      have hm : (conflicts u v).card ≠ 1 := fun eq =>
        clear u hu v hv hn eq (Finset.mem_filter.mp h).2
      omega
    · simpa only [Finset.erase_eq_of_notMem h] using And.intro hl hh
  have hi : Set.InjOn drop (↑A : Set (Word (d+1))) := by
    intro u hu v hv h
    by_contra hn
    have pos := (pair u hu v hv hn).1
    rw [h,self_zero] at pos
    omega
  refine ⟨A.image drop, Finset.card_image_of_injOn hi, ?_⟩
  intro u hu v hv hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  exact pair x hx y hy (fun eq => hn (congrArg drop eq))

private theorem projected_bound {d : ℕ} (S C : Finset (Word (d+1))) (i : Fin (d+1))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2)
    (sub : C ⊆ S)
    (cover : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → distance u v = 1 →
      ((u i = some false ∧ v i = some true) ∨ (u i = some true ∧ v i = some false)) →
      u ∈ C ∨ v ∈ C)
    (upper : ∀ m ∈ codeSizes d, m ≤ proposedMaximum d) :
    S.card ≤ C.card + proposedMaximum d := by
  classical
  have mem := project_clear (S \ C) i
    (fun u hu v hv hn => hS u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hn)
    (by
      intro u hu v hv hn he ho
      rcases cover u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hn he ho with hc|hc
      · exact (Finset.mem_sdiff.mp hu).2 hc
      · exact (Finset.mem_sdiff.mp hv).2 hc)
  have hle := upper _ mem
  have heq := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- Attainment by the construction of Grytczuk, Kisielewicz and Przeslawski. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → proposedMaximum d ∈ codeSizes d

/-- In a candidate exceeding the prediction by one, consider only the coordinates
whose two sides are both large. If every coordinate is of that kind, one of its
graphs of sole conflicts still has a small vertex cover. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Finset (Word (d+1)),
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2) →
    S.card = proposedMaximum (d+1) + 1 →
    (∀ (i : Fin (d+1)) (b : Bool),
      proposedMaximum (d+1) < (S.filter (fun u => u i = some b)).card + proposedMaximum d) →
    ∃ (i : Fin (d+1)) (C : Finset (Word (d+1))),
      C ⊆ S ∧ C.card + proposedMaximum d ≤ proposedMaximum (d+1) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → distance u v = 1 →
        ((u i = some false ∧ v i = some true) ∨ (u i = some true ∧ v i = some false)) →
        u ∈ C ∨ v ∈ C

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_02199.main := by
  classical
  intro lower obstruction d hd
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨lower 2 (by decide), ?_⟩
    intro n hn
    obtain ⟨S, hs, hp⟩ := hn
    rw [← hs]
    simpa [proposedMaximum] using cube_bound S hp
  | succ d hd ih =>
    refine ⟨lower (d+1) (by omega), ?_⟩
    intro n hn
    obtain ⟨T,ht,htp⟩ := hn
    by_contra! hlt
    obtain ⟨S, hST, hcard⟩ := Finset.exists_subset_card_eq
      (show proposedMaximum (d+1) + 1 ≤ T.card by omega)
    have hp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2 :=
      fun u hu v hv huv => htp u (hST hu) v (hST hv) huv
    by_cases balanced : ∀ (i : Fin (d+1)) (b : Bool),
        proposedMaximum (d+1) < (S.filter (fun u => u i = some b)).card + proposedMaximum d
    · obtain ⟨i,C,hsub,hsize,hcov⟩ := obstruction d hd S hp hcard balanced
      have hb := projected_bound S C i hp hsub hcov ih.2
      omega
    · push Not at balanced
      obtain ⟨i,b,hb⟩ := balanced
      let C := S.filter (fun u => u i = some b)
      have hc := projected_bound S C i hp (Finset.filter_subset _ _) (by
        intro u hu v hv hn he ho
        rcases ho with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;> cases b <;>
          simp_all [C]) ih.2
      change S.card ≤ (S.filter (fun u => u i = some b)).card + proposedMaximum d at hc
      omega

end OMA.R_arxiv_2402_02199_R1
