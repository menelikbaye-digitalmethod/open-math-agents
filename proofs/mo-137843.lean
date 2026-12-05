import OMAStatements.S_mo_137843
import Mathlib
open OMA.S_mo_137843
namespace GroundProof
variable {n : ℕ}
private noncomputable def interp {D : Type} [Nonempty D] (r : D → D → Prop) (s : Fin n → D) : Label n → D
| .init i => s i
| .wit x a e => by
  classical
  let f := fun i => interp r s (e i)
  exact if h : ∃ d, ¬ Holds r (Function.update f x d) a then h.choose else Classical.arbitrary D
private noncomputable def modelVal {D : Type} [Nonempty D] (r : D → D → Prop) (s : Fin n → D) : Atom n → Bool := by
 classical
 exact fun t => match t with
 | .edge u v => decide (r (interp r s u) (interp r s v))
 | .box x a e => decide (Holds r (fun i => interp r s (e i)) (.all x a))
private theorem groundVal {D : Type} [Nonempty D] (r : D → D → Prop) (s : Fin n → D) (e : Fin n → Label n) (a : F n) : Val (modelVal r s) (ground e a) ↔ Holds r (fun i => interp r s (e i)) a := by
 induction a with
 | rel => simp [ground, Val, modelVal, Holds]
 | bot => rfl
 | imp a b ha hb => simp only [ground, Val, Holds, ha, hb]
 | all => simp [ground, Val, modelVal]
private theorem upd {D : Type} (f : Label n → D) (e : Fin n → Label n) (x : Fin n) (t : Label n) : (fun i => f (Function.update e x t i)) = Function.update (fun i => f (e i)) x (f t) := by
 funext i
 by_cases h : i = x <;> simp [Function.update, h]
private theorem sound {Γ : Set (F n)} {a} (h : Derives Γ a) : Entails Γ a := by
 classical
 intro D inst r s hs
 obtain ⟨l,hl,hv⟩ := h
 have hh := hv (modelVal r s)
 apply (groundVal r s Label.init a).mp
 apply hh
 intro p hp
 cases hl p hp with
 | hyp hb => exact (groundVal r s _ _).mpr (hs _ hb)
 | spec e x b t =>
   simp only [Val, groundVal, Holds, upd]
   intro h; exact h _
 | witness e x b =>
   simp only [Val, groundVal, Holds, upd]
   intro hw d
   by_contra hd
   have hex : ∃ d, ¬ Holds r (Function.update (fun i => interp r s (e i)) x d) b := ⟨d, hd⟩
   rw [interp, dif_pos hex] at hw
   exact hex.choose_spec hw
private theorem closedVal (p : P n) : IsClopen {v : Atom n → Bool | Val v p} := by
 induction p with
 | atom t => exact (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply t)
 | bot => exact isClopen_empty
 | imp a b ha hb =>
   convert ha.compl.union hb using 1
   ext v
   simp [Val, imp_iff_not_or]
private theorem finiteTest {Γ : Set (F n)} {a : F n} (h : ∀ v, (∀ p, Rule Γ p → Val v p) → Val v (ground Label.init a)) : Derives Γ a := by
 classical
 let C := {v : Atom n → Bool | ¬ Val v (ground Label.init a)}
 have hc : IsCompact C := (closedVal (ground Label.init a)).compl.isClosed.isCompact
 let U := fun p : {p // Rule Γ p} => {v : Atom n → Bool | ¬ Val v p.val}
 have cov : C ⊆ ⋃ p, U p := by
   intro v hv
   by_contra hh
   apply hv
   apply h
   intro p hp
   by_contra hn
   exact hh (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hn⟩)
 obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun p => (closedVal p.val).compl.isOpen) cov
 refine ⟨s.toList.map Subtype.val, ?_, ?_⟩
 · intro p hp
   obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
   exact q.property
 · intro v hv
   by_contra hn
   obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hs hn)
   obtain ⟨hm,hu⟩ := Set.mem_iUnion.mp hq
   exact hu (hv _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hm,rfl⟩))
private theorem complete {Γ : Set (F n)} {a} (hn : 0 < n) (h : Entails Γ a) : Derives Γ a := by
 apply finiteTest
 intro v hv
 let r := fun s t => v (.edge s t) = true
 have truth (b : F n) (e : Fin n → Label n) : Val v (ground e b) ↔ Holds r e b := by
   induction b generalizing e with
   | rel => rfl
   | bot => rfl
   | imp a b ha hb => simp only [ground, Val, Holds, ha, hb]
   | all x b ih =>
     constructor
     · intro hall d
       exact (ih _).mp (hv _ (.spec e x b d) hall)
     · intro hall
       exact hv _ (.witness e x b) ((ih _).mpr (hall _))
 exact (truth _ _).mpr (h _ ⟨Label.init ⟨0,hn⟩⟩ r Label.init (fun b hb => (truth _ _).mp (hv _ (.hyp hb))))
end GroundProof
open GroundProof
theorem OMA.solution : type_of% @OMA.S_mo_137843.main := by
 intro n hn Γ a
 have eqv (G : Set (F n)) (b : F n) : Derives G b ↔ Entails G b := ⟨sound,complete hn⟩
 refine ⟨eqv _ _, ?_⟩
 intro b
 rw [eqv, eqv]
 constructor
 · intro h D i r e he ha
   apply h D i r e
   intro c hc
   rcases hc with hca | hc
   · simpa [hca] using ha
   · exact he _ hc
 · intro h D i r e he
   exact h D i r e (fun c hc => he c (Set.mem_insert_of_mem _ hc)) (he a (Set.mem_insert _ _))
