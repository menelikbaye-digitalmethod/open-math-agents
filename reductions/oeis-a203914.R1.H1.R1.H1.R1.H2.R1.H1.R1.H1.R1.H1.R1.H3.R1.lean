import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
/- Isolate Holenstein's parallel repetition theorem (explicit constant 6000) from the Håstad 3XOR test.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
    (w : Q₁ × Q₂ → ℝ) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool) (n : ℕ) (v l : ℝ), (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
    (∀ (s : Q₁ → A₁) (t : Q₂ → A₂), ∑ q, (if acc q.1 q.2 (s q.1) (t q.2) then w q else 0) ≤ v) →
    v < 1 → 1 ≤ l → Real.log ((Fintype.card A₁ : ℝ) * Fintype.card A₂) / Real.log 2 ≤ l →
    ∀ (s : (Fin n → Q₁) → Fin n → A₁) (t : (Fin n → Q₂) → Fin n → A₂),
      ∑ q : (Fin n → Q₁) × (Fin n → Q₂), (if ∀ i, acc (q.1 i) (q.2 i) (s q.1 i) (t q.2 i) = true
        then ∏ i, w (q.1 i, q.2 i) else 0) ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / l)

def H2 : Prop :=
  (∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
    (w : Q₁ × Q₂ → ℝ) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool) (n : ℕ) (v l : ℝ), (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
    (∀ (s : Q₁ → A₁) (t : Q₂ → A₂), ∑ q, (if acc q.1 q.2 (s q.1) (t q.2) then w q else 0) ≤ v) →
    v < 1 → 1 ≤ l → Real.log ((Fintype.card A₁ : ℝ) * Fintype.card A₂) / Real.log 2 ≤ l →
    ∀ (s : (Fin n → Q₁) → Fin n → A₁) (t : (Fin n → Q₂) → Fin n → A₂),
      ∑ q : (Fin n → Q₁) × (Fin n → Q₂), (if ∀ i, acc (q.1 i) (q.2 i) (s q.1 i) (t q.2 i) = true
        then ∏ i, w (q.1 i, q.2 i) else 0) ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / l)) →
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

theorem main : H1 → H2 → OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := fun h1 h2 => h2 h1
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
