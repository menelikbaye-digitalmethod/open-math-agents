import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1
/- Factor 3-XOR decoding from gap amplification at almost satisfiable translation games.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ L : List Bool → Prop, (∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧ (∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1) ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 4/5)) → ∀ τ : ℚ, 0 < τ → ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 99/100)

def H2 : Prop :=
  ∀ L : List Bool → Prop, (∀ τ : ℚ, 0 < τ → ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 99/100)) → ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)
theorem main : H1 → H2 → OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a b L p; exact b L (a L p)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
