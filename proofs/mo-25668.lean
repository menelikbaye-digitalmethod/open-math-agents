import OMAStatements.S_mo_25668
import Mathlib
open OMA.S_mo_25668
private def positions : Finset Idx := {(true,0,0),(true,1,0),(true,2,0),(false,0,0),(false,0,1),(false,0,2)}
private theorem invol (c : Chart) (t : Idx) : change c (change c t) = t := by
  rcases c with ⟨a,b⟩; rcases t with ⟨d,i,j⟩; cases a <;> cases b <;> cases d <;> simp [change]
private def chartEquiv (c : Chart) : Idx ≃ Idx := ⟨change c,change c,invol c,invol c⟩
private theorem allowed (t : Idx) : t ∈ positions ↔ ∀ c, regular (change c t) := by
  rcases t with ⟨d,i,j⟩; cases d <;> simp [positions, Prod.forall, Bool.forall_bool, regular, change] <;> omega
private def restrict0 (k : Type*) [Field k] : tangentSections k →ₗ[k] Finsupp.supported k k (positions : Set Idx) where
  toFun f := ⟨f.val (false,false), by
    apply (Finsupp.mem_supported' k _).2
    intro t ht
    obtain ⟨c,hc⟩ := not_forall.mp (fun h => ht ((allowed t).2 h))
    rw [← invol c t, ← f.property.2 c (change c t)]
    exact f.property.1 c _ hc⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
private theorem bij (k : Type*) [Field k] : Function.Bijective (restrict0 k) := by
  constructor
  · intro f g h
    have h0 : f.val (false,false) = g.val (false,false) := congrArg Subtype.val h
    apply Subtype.ext
    funext c
    ext t
    exact (f.property.2 c t).trans ((congrArg (fun p : Idx →₀ k => p (change c t)) h0).trans (g.property.2 c t).symm)
  · intro p
    let f (c : Chart) := Finsupp.equivMapDomain (chartEquiv c) p.val
    have hf (c : Chart) (t : Idx) : f c t = p.val (change c t) := Finsupp.equivMapDomain_apply _ _ _
    have h0 (t : Idx) : change (false,false) t = t := by rfl
    refine ⟨⟨f, ?_⟩, ?_⟩
    · constructor
      · intro c t ht
        rw [hf]; apply (Finsupp.mem_supported' k _).1 p.property
        intro hm; exact ht (invol c t ▸ (allowed _).1 hm c)
      · intro c t; simp only [hf, h0]
    · apply Subtype.ext; ext t; exact (hf _ _).trans (congrArg _ (h0 t))

theorem OMA.solution : type_of% @OMA.S_mo_25668.main := by
  intro k _ _
  let e := LinearEquiv.ofBijective (restrict0 k) (bij k)
  let d := Finsupp.supportedEquivFinsupp (R := k) (M := k) (positions : Set Idx)
  rw [e.finrank_eq,d.finrank_eq,Module.finrank_finsupp_self]
  exact (Fintype.card_coe positions).trans (by decide)
