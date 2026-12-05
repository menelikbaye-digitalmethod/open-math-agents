import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- Isolate the uniform matrix decoder on nonempty, distinct-index XOR instances from its use on languages. OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6; see LICENSE.openai. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Turing

def H1 : Prop :=
  ∀ τ : ℚ, 0 < τ → ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1/100 ∧
  ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)),
  let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
  let D := {x : X // x.2 ≠ [] ∧ ∀ e ∈ x.2, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1}
  let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
  let unary := fun (ns : List ℕ) => ns.flatMap (fun n => List.replicate n true ++ [false])
  ∃ g : D → I, (∃ M : TM2ComputableInPolyTime (fun x : D => unary ([x.val.1,x.val.2.length] ++ x.val.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0]))) (fun p : I => unary ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val)))) g, ∀ k, Finite (M.tm.Γ k)) ∧
  ∀ x, let src := fun (a : Fin x.val.1 → Bool) => ((x.val.2.countP (fun (i,j,k,r) => (xor (xor (a i) (a j)) (a k)) == r)) : ℚ) / x.val.2.length
       let es := (g x).2
       let dst := fun (l : Fin (g x).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
       es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
       ((∃ a, 1-ξ ≤ src a) → ∃ l, 1-(τ : ℝ) ≤ dst l) ∧ ((∀ a, src a ≤ 4/5) → ∀ l, dst l ≤ 99/100)

def H2 : Prop :=
  ∀ (α β γ : Type) (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (f : α → β) (g : β → γ),
    (∃ M : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M.tm.Γ k)) →
    (∃ M : TM2ComputableInPolyTime eb ec g, ∀ k, Finite (M.tm.Γ k)) →
    ∃ M : TM2ComputableInPolyTime ea ec (fun a => g (f a)), ∀ k, Finite (M.tm.Γ k)


theorem main : H1 → H2 → OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro dec comp L hx τ hp
  obtain ⟨ξ,hξ,hs,q,s,hq,hs',φ,g,hg,spec⟩ := dec τ hp
  obtain ⟨f,⟨M,hM⟩,h⟩ := hx ξ hξ hs
  let f' := fun w => (⟨f w,(h w).1,(h w).2.1⟩ : {x : Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool) // x.2 ≠ [] ∧ ∀ e ∈ x.2, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1})
  refine ⟨q,s,hq,hs',φ,fun w => g (f' w),comp _ _ _ id _ _ f' g ?_ hg,fun w => ?_⟩
  · exact ⟨⟨M.toTM2ComputableAux,M.time,M.outputsFun⟩,hM⟩
  · exact ⟨(spec _).1,(spec _).2.1,fun yes => (spec _).2.2.1 ((h w).2.2.1 yes),fun no => (spec _).2.2.2 ((h w).2.2.2 no)⟩
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
