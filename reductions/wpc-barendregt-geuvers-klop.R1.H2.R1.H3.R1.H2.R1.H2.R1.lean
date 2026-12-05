import OMAReductions.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
namespace OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1_H2_R1
open OMA.S_wpc_barendregt_geuvers_klop
def H1 : Prop := ∀ (V : Type) (F : V → Prop) (sub : V → V → Prop) (T : V → V → V → Prop),
  let E := fun (i k : V) (p : Bool) => if p then ∃ j, T i j k else (F i ∧ F k ∧ sub k i) ∨ ∃ j, T j i k
  let Path := fun (e : V → V → Bool → Prop) (i j : V) (b : Bool) =>
    ∀ R : V → V → Bool → Prop, (∀ x, R x x false) → (∀ x y z p q, e x y p → R y z q → R x z (p.xor q)) → R i j b
  let Cmp := fun e (C : Set V) => ∃ r ∈ C, ∀ v, v ∈ C ↔ (∃ b, Path e r v b) ∧ ∃ b, Path e v r b
  ∀ C, Cmp E C → (∃ i ∈ C, Path E i i true) → ∀ i ∈ C, ∀ j ∈ C, ∀ b : Bool, ∃ w : List (Bool × V),
    ∀ R : V → Bool → List (Bool × V) → Prop, R i false [] →
    (∀ x y p u, x ∈ C → y ∈ C → F x → F y → sub y x → R x p u → R y p u) →
    (∀ a x y p u, x ∈ C → y ∈ C → T a x y → R x p u → R y p ((false,a)::u)) →
    (∀ x a y p u, x ∈ C → y ∈ C → T x a y → R x p u → R y (!p) ((true,a)::u)) → R j b w
def H2 : Prop := ∀ n (P : Specification (Fin n)), SystemWeaklyNormalizing P →
  let V := Set (Fin n)
  let F := fun (i : V) => i.Nonempty ∧ ∃ Γ t, ValidContext P Γ ∧ Normal t ∧ i = {s | HasType P Γ t (.sort s)}
  (∃ Γ, ValidContext P Γ ∧ ∀ i, F i → ∃ t e, Normal t ∧ (∀ s ∈ i, HasType P Γ t (.sort s)) ∧ HasType P Γ e t) →
  let T := fun (i j k : V) => F i ∧ F j ∧ F k ∧ k = {c | ∃ a ∈ i, ∃ b ∈ j, P.rule a b c}
  let E := fun (i k : V) (p : Bool) => if p then ∃ j, T i j k else (F i ∧ F k ∧ k ⊂ i) ∨ ∃ j, T j i k
  let Path := fun (e : V → V → Bool → Prop) (i j : V) (b : Bool) =>
    ∀ R : V → V → Bool → Prop, (∀ x, R x x false) → (∀ x y z p q, e x y p → R y z q → R x z (p.xor q)) → R i j b
  let Cmp := fun e (C : Set V) => ∃ r ∈ C, ∀ v, v ∈ C ↔ (∃ b, Path e r v b) ∧ ∃ b, Path e v r b
  let A := fun s => {t | P.sortAxioms s t}
  let Pos := Relation.ReflTransGen (fun i j => E i j false)
  let L := fun (C : Set V) i => ∃ s, {s} ∈ C ∧ (A s).Nonempty ∧ Pos (A s) i
  let G := fun C i k (b : Bool) => L C i ∧ L C k ∧ (if b then ∃ j, L C j ∧ T i j k else E i k false)
  let D := fun (C : Set V) i => L C i ∧ ∃ j ∈ C, ∃ k ∈ C, T i j k
  (∃ C, Cmp E C ∧ (∃ i ∈ C, Path E i i true) ∧ (∀ i ∈ C, ∀ j ∈ C, ∀ b : Bool, ∃ w : List (Bool × V),
    ∀ R : V → Bool → List (Bool × V) → Prop, R i false [] →
    (∀ x y p u, x ∈ C → y ∈ C → F x → F y → y ⊂ x → R x p u → R y p u) →
    (∀ a x y p u, x ∈ C → y ∈ C → T a x y → R x p u → R y p ((false,a)::u)) →
    (∀ x a y p u, x ∈ C → y ∈ C → T x a y → R x p u → R y (!p) ((true,a)::u)) → R j b w) ∧ (∃ i ∈ C, ∃ j ∈ C, ∃ k ∈ C, T i j k) ∧
    ∃ U, Cmp (G C) U ∧ (∀ i ∈ U, ∀ b, ∃ d, D C d ∧ Path (G C) i d b) ∧
    (∃ i ∈ U, ∃ k ∈ U, G C i k true) ∧ ∃ i j k s, T i j k ∧ j ∈ U ∧ k ∈ U ∧ {s} ∈ U ∧ (A s).Nonempty ∧ Pos (A s) i) →
  ∃ (I : Type) (s : I → I) (a d e : I → Prop) (n : I) (q : Prop),
    (∀ i, a i → a (s i)) ∧ (∀ i, d i ↔ a (s i)) ∧ (∀ i, a i → d i → e i) ∧
    ((∀ i, d i → e (s i)) → q) ∧ a n ∧ (e n → ¬ q)
theorem main : H1 → H2 → OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro compiler real n P hw V F wit T E Path Cmp A Pos L G D config
  obtain ⟨C,hC,ho,h⟩ := config
  exact real n P hw wit ⟨C,hC,ho,compiler V F (· ⊂ ·) T C hC ho,h⟩
end OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1_H2_R1
