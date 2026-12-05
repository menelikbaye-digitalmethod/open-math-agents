import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
/- Separate 3SAT normalization, PCP gap amplification, the Håstad parity test and machine composition.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  ∃ g : List Bool → F, (∃ M : TM2ComputableInPolyTime id enc g, ∀ k, Finite (M.tm.Γ k)) ∧ ∀ w,
    (∃ a : Fin (g w).1 → Bool, ∀ c ∈ (g w).2, ∃ t : Fin 3, a (c t).1 = (c t).2) ↔
    ∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2

def H2 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  let sat := fun f : F => ∃ a : Fin f.1 → Bool, ∀ c ∈ f.2, ∃ t : Fin 3, a (c t).1 = (c t).2
  let bad := fun (f : F) (a : Fin f.1 → Bool) => f.2.countP (fun c => (List.finRange 3).all (fun t => a (c t).1 != (c t).2))
  ∃ η : ℚ, 0 < η ∧ η ≤ 1 ∧ ∃ h : F → F, (∃ M : TM2ComputableInPolyTime enc enc h, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ f, (h f).2 ≠ [] ∧ (sat f → sat (h f)) ∧ (¬ sat f → ∀ a, (η : ℝ) * (h f).2.length ≤ bad (h f) a)

def H3 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  let bad := fun (f : F) (a : Fin f.1 → Bool) => f.2.countP (fun c => (List.finRange 3).all (fun t => a (c t).1 != (c t).2))
  ∀ η ξ : ℚ, 0 < η → η ≤ 1 → 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ t : {f : F // f.2 ≠ []} → X, (∃ M : TM2ComputableInPolyTime (fun f => enc f.val) (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) t, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ f, let es := (t f).2
         let score := fun (l : Fin (t f).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧
         ((∃ a : Fin f.val.1 → Bool, ∀ c ∈ f.val.2, ∃ i : Fin 3, a (c i).1 = (c i).2) → ∃ l, 1-ξ ≤ score l) ∧
         ((∀ a, (η : ℝ) * f.val.2.length ≤ bad f.val a) → ∀ l, score l ≤ (1+ξ)/2)

def H4 : Prop :=
  ∀ (α β γ : Type) (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (f : α → β) (g : β → γ),
    (∃ M : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M.tm.Γ k)) →
    (∃ M : TM2ComputableInPolyTime eb ec g, ∀ k, Finite (M.tm.Γ k)) →
    ∃ M : TM2ComputableInPolyTime ea ec (fun a => g (f a)), ∀ k, Finite (M.tm.Γ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 ξ hp hs
  obtain ⟨g, hg, hgs⟩ := h1
  obtain ⟨η, hη, hη1, h, ⟨M, hM⟩, hh⟩ := h2
  obtain ⟨t, ht, hts⟩ := h3 η ξ hη hη1 hp hs
  let h' := fun f => (⟨h f, (hh f).1⟩ : {f : Σ n : ℕ, List (Fin 3 → Fin n × Bool) // f.2 ≠ []})
  have hh' := h4 _ _ _ _ _ (fun f => ([f.val.1,f.val.2.length] ++ f.val.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap
      (fun n => List.replicate n true ++ [false])) g h' hg ⟨⟨M.toTM2ComputableAux, M.time, M.outputsFun⟩, hM⟩
  refine ⟨fun w => t (h' (g w)), h4 _ _ _ _ _ _ _ t hh' ht, fun w => ?_⟩
  refine ⟨(hts _).1, fun yes => (hts _).2.1 ((hh _).2.1 ((hgs w).2 yes)), fun no => (hts _).2.2 ((hh _).2.2 (fun s => no ((hgs w).1 s)))⟩
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
