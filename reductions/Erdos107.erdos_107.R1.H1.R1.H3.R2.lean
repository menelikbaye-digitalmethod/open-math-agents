import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Nat.Choose.Basic

/-!
# Three consecutive hull vertices in a maximum counterexample

An exposed vertex can be split in any generic outward direction. At a
largest polygon-free rational point set this forces two rooted almost-full
polygons with separated angular intervals. Choose one hull vertex and its
two neighbors. Their strict supporting edges and all six certificate
polygons persist after restricting to a chosen critical-size subset because
the three certificates use at most `3 * (2*k-3)` points.

The finite first step asks for a heptagon at 33 points. The second treats
the higher thresholds. Both conditions concern the selected subset of a
largest configuration; its initial witness can be a different point set.

The cardinality bound used to choose a maximum is the transitive
cups-and-caps theorem from this project's HMPT bound. The terminal
integer-coordinate sign comparison follows the rational four-point
formulation used by the supporting-edge reduction.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2
open Finset
open scoped Classical

/-- At 33 points, rule out a heptagon-free configuration with two separated
rooted convex hexagons at each of three consecutive hull vertices. -/
def H1 : Prop := let P := ℚ × ℚ
  let area (a b c : P) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  let polygon (U : Finset P) := ∀ a∈U, ∀ b∈U, ∀ c∈U, ∀ d∈U,
    0≤ area a b c * area a b d * area a c d * area b c d
  let edge (T : Finset P) (a b : P) := a∈T ∧ b∈T ∧ a≠b ∧
    ∀ z∈T, z≠a → z≠b → 0< area a b z
  let normal (v r z : P) := v.1*(z.1-r.1)+v.2*(z.2-r.2)
  let angle (v r z : P) := (v.1*(z.2-r.2)-v.2*(z.1-r.1))/normal v r z
  let rooted (T : Finset P) (r : P) (U : Finset P) :=
    U⊆T ∧ U.card+1=7 ∧ r∈U ∧ polygon U
  let witness (T : Finset P) (r : P) := ∃ v : P,
    (0< v.1^2+v.2^2 ∧ r∈T ∧ ∀ z∈T, z≠r → 0< normal v r z) ∧
    ∃ U V : Finset P, rooted T r U ∧ rooted T r V ∧
      ∀ x∈U, x≠r → ∀ y∈V, y≠r → angle v r x≤ angle v r y
  ∀ T : Finset P,
    (∀ p∈T, ∀ q∈T, ∀ r∈T, p≠q → p≠r → q≠r → area p q r≠0) →
    T.card=33 →
    (∃ a b c : P, (a≠c ∧ edge T a b ∧ edge T b c) ∧
      witness T a ∧ witness T b ∧ witness T c) →
    ∃ V⊆T, V.card=7 ∧ polygon V

/-- The same angular certificate problem above the heptagon threshold. -/
def H2 : Prop := ∀ k : ℕ, 8≤ k →
  let P := ℚ × ℚ
  let area (a b c : P) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  let polygon (U : Finset P) := ∀ a∈U, ∀ b∈U, ∀ c∈U, ∀ d∈U,
    0≤ area a b c * area a b d * area a c d * area b c d
  let edge (T : Finset P) (a b : P) := a∈T ∧ b∈T ∧ a≠b ∧
    ∀ z∈T, z≠a → z≠b → 0< area a b z
  let normal (v r z : P) := v.1*(z.1-r.1)+v.2*(z.2-r.2)
  let angle (v r z : P) := (v.1*(z.2-r.2)-v.2*(z.1-r.1))/normal v r z
  let rooted (T : Finset P) (r : P) (U : Finset P) :=
    U⊆T ∧ U.card+1=k ∧ r∈U ∧ polygon U
  let witness (T : Finset P) (r : P) := ∃ v : P,
    (0< v.1^2+v.2^2 ∧ r∈T ∧ ∀ z∈T, z≠r → 0< normal v r z) ∧
    ∃ U V : Finset P, rooted T r U ∧ rooted T r V ∧
      ∀ x∈U, x≠r → ∀ y∈V, y≠r → angle v r x≤ angle v r y
  ∀ T : Finset P,
    (∀ p∈T, ∀ q∈T, ∀ r∈T, p≠q → p≠r → q≠r → area p q r≠0) →
    T.card=2^(k-2)+1 →
    (∃ a b c : P, (a≠c ∧ edge T a b ∧ edge T b c) ∧
      witness T a ∧ witness T b ∧ witness T c) →
    ∃ V⊆T, V.card=k ∧ polygon V

section

private theorem budget {k:Nat} (h:7≤ k) : 3*(2*k-3)≤ 2^(k-2)+1 := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have inc:2^(t+1-2)=2*2^(t-2):=by rw [show t+1-2=t-2+1 by omega,pow_succ,Nat.mul_comm]
    omega

private theorem finite_bound {β:Type*} (S:Finset β) (f:β→ℚ) :
    ∃M:ℚ,0< M ∧ ∀i∈S,|f i|< M := by
  classical
  let v:=∑ i∈S,|f i|
  have vn:0≤ v:=Finset.sum_nonneg (fun i _=>abs_nonneg (f i))
  refine ⟨v+1,by linarith,?_⟩
  intro i hi
  have le:|f i|≤ v:=Finset.single_le_sum (fun j _=>abs_nonneg (f j)) hi
  linarith

private theorem transitive_cup_cap {α : Type*} [LinearOrder α] (C : α → α → α → Prop)
    (hT1 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      C a b c → C b c d → C a b d ∧ C a c d)
    (hT2 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      ¬ C a b c → ¬ C b c d → ¬ C a b d ∧ ¬ C a c d) :
    ∀ (s : ℕ) (a b : ℕ), a + b = s → 2 ≤ a → 2 ≤ b →
      ∀ S : Finset α, Nat.choose (a + b - 4) (a - 2) < S.card →
        (∃ A ⊆ S, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z) ∨
        (∃ B ⊆ S, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z → ¬ C x y z) := by
  intro s
  induction s with
  | zero => intro a b h ha _; omega
  | succ s ih =>
    intro a b hab ha hb S hS
    by_cases ha2 : a = 2
    · subst ha2
      have h1 : 1 < S.card := by
        simpa [show 2 + b - 4 = b - 2 by omega] using hS
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
      left
      refine ⟨A, hAS, hAcard, fun x hx y hy z hz hxy hyz => ?_⟩
      exfalso
      have hsub : ({x, y, z} : Finset α) ⊆ A := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
        simp [hxy.ne, (hxy.trans hyz).ne]
      have := Finset.card_le_card hsub; omega
    · by_cases hb2 : b = 2
      · subst hb2
        have h1 : 1 < S.card := by
          have : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
            rw [show a + 2 - 4 = a - 2 by omega, Nat.choose_self]
          omega
        obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
        right
        refine ⟨B, hBS, hBcard, fun x hx y hy z hz hxy hyz => ?_⟩
        exfalso
        have hsub : ({x, y, z} : Finset α) ⊆ B := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have h3 : ({x, y, z} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
          simp [hxy.ne, (hxy.trans hyz).ne]
        have := Finset.card_le_card hsub; omega
      · 
        have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        let E := S.filter fun m =>
          ∃ A ⊆ S, A.card = a - 1 ∧ m ∈ A ∧ (∀ x ∈ A, x ≤ m) ∧
            ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z
        by_cases hE : Nat.choose (a + (b - 1) - 4) (a - 2) < E.card
        · rcases ih a (b - 1) (by omega) ha (by omega) E hE with ⟨A, hAE, hAc, hAC⟩ | ⟨B, hBE, hBc, hBC⟩
          · exact Or.inl ⟨A, hAE.trans (Finset.filter_subset _ _), hAc, hAC⟩
          · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
            let y₁ := B.min' hBne
            have hy₁B : y₁ ∈ B := Finset.min'_mem B hBne
            have hy₁E : y₁ ∈ E := hBE hy₁B
            obtain ⟨_, A, hAS, hAc, hy₁A, hy₁max, hAC⟩ := Finset.mem_filter.mp hy₁E
            
            have hA'ne : (A.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁A]; omega
            let u := (A.erase y₁).max' hA'ne
            have huA' : u ∈ A.erase y₁ := Finset.max'_mem _ hA'ne
            have huA : u ∈ A := Finset.mem_of_mem_erase huA'
            have hu_lt : u < y₁ := lt_of_le_of_ne (hy₁max u huA) (Finset.ne_of_mem_erase huA')
            
            have hB'ne : (B.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁B]; omega
            let y₂ := (B.erase y₁).min' hB'ne
            have hy₂B' : y₂ ∈ B.erase y₁ := Finset.min'_mem _ hB'ne
            have hy₂B : y₂ ∈ B := Finset.mem_of_mem_erase hy₂B'
            have hy₁_lt_y₂ : y₁ < y₂ :=
              lt_of_le_of_ne (Finset.min'_le B y₂ hy₂B) (Ne.symm (Finset.ne_of_mem_erase hy₂B'))
            by_cases hC : C u y₁ y₂
            · 
              left
              have hy₂_notA : y₂ ∉ A := fun hm => (lt_irrefl y₁) (lt_of_lt_of_le hy₁_lt_y₂ (hy₁max y₂ hm))
              refine ⟨insert y₂ A, Finset.insert_subset (Finset.filter_subset _ _ (hBE hy₂B)) hAS,
                by rw [Finset.card_insert_of_notMem hy₂_notA, hAc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hz with rfl | hzA
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (lt_irrefl y₂ hyz).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (lt_irrefl y₂ (hxy.trans hyz)).elim
                  · 
                    by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hx_eq : x = u
                      · rwa [hx_eq]
                      · have hxu : x < u := lt_of_le_of_ne
                          (Finset.le_max' _ x (Finset.mem_erase.mpr ⟨hxy.ne, hxA⟩)) hx_eq
                        exact (hT1 hxu hu_lt hy₁_lt_y₂ (hAC x hxA u huA y₁ hy₁A hxu hu_lt) hC).2
                    · have hy_lt : y < y₁ := lt_of_le_of_ne (hy₁max y hyA) hy_eq
                      have hyu : y ≤ u := Finset.le_max' _ y (Finset.mem_erase.mpr ⟨hy_eq, hyA⟩)
                      have hCy : C y y₁ y₂ := by
                        rcases lt_or_eq_of_le hyu with hlt | rfl
                        · exact (hT1 hlt hu_lt hy₁_lt_y₂ (hAC y hyA u huA y₁ hy₁A hlt hu_lt) hC).2
                        · exact hC
                      exact (hT1 hxy hy_lt hy₁_lt_y₂ (hAC x hxA y hyA y₁ hy₁A hxy hy_lt) hCy).1
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans hyz)).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans (hxy.trans hyz))).elim
                  · exact hAC x hxA y hyA z hzA hxy hyz
            · 
              right
              have hu_notB : u ∉ B := fun hm => (lt_irrefl u) (lt_of_lt_of_le hu_lt (Finset.min'_le B u hm))
              refine ⟨insert u B, Finset.insert_subset (hAS huA) (hBE.trans (Finset.filter_subset _ _)),
                by rw [Finset.card_insert_of_notMem hu_notB, hBc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (lt_irrefl u hxy).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (lt_irrefl u (hxy.trans hyz)).elim
                  · by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hz_eq : z = y₂
                      · rwa [hz_eq]
                      · have hy₂z : y₂ < z := lt_of_le_of_ne
                          (Finset.min'_le _ z (Finset.mem_erase.mpr ⟨hyz.ne.symm, hzB⟩)) (Ne.symm hz_eq)
                        exact (hT2 hu_lt hy₁_lt_y₂ hy₂z hC (hBC y₁ hy₁B y₂ hy₂B z hzB hy₁_lt_y₂ hy₂z)).1
                    · have hy₁_lt_y : y₁ < y :=
                        lt_of_le_of_ne (Finset.min'_le B y hyB) (Ne.symm hy_eq)
                      have hy₂_le_y : y₂ ≤ y :=
                        Finset.min'_le _ y (Finset.mem_erase.mpr ⟨hy_eq, hyB⟩)
                      have hCy : ¬ C u y₁ y := by
                        rcases lt_or_eq_of_le hy₂_le_y with hlt | rfl
                        · exact (hT2 hu_lt hy₁_lt_y₂ hlt hC (hBC y₁ hy₁B y₂ hy₂B y hyB hy₁_lt_y₂ hlt)).1
                        · exact hC
                      exact (hT2 hu_lt hy₁_lt_y hyz hCy (hBC y₁ hy₁B y hyB z hzB hy₁_lt_y hyz)).2
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (not_lt_of_ge (Finset.min'_le B x hxB) (hxy.trans hu_lt)).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (not_lt_of_ge (Finset.min'_le B x hxB) ((hxy.trans hyz).trans hu_lt)).elim
                  · exact hBC x hxB y hyB z hzB hxy hyz
        · 
          push Not at hE
          have hpascal : Nat.choose (a + b - 4) (a - 2) =
              Nat.choose (a + (b - 1) - 4) (a - 2) + Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) := by
            have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
            have h2 : a - 2 = (a - 3) + 1 := by omega
            have h3 : a + (b - 1) - 4 = a + b - 5 := by omega
            have h4 : (a - 1) + b - 4 = a + b - 5 := by omega
            have h5 : (a - 1) - 2 = a - 3 := by omega
            rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
          have hSE_card : Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) < (S \ E).card := by
            have hsub : E ⊆ S := Finset.filter_subset _ _
            have hdiff := Finset.card_sdiff_add_card_eq_card hsub
            omega
          rcases ih (a - 1) b (by omega) (by omega) hb (S \ E) hSE_card with
            ⟨A, hASE, hAc, hAC⟩ | ⟨B, hBSE, hBc, hBC⟩
          · 
            have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
            let m := A.max' hAne
            have hmA : m ∈ A := Finset.max'_mem A hAne
            have hmSE : m ∈ S \ E := hASE hmA
            have hmE : m ∈ E := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmSE).1,
              A, hASE.trans Finset.sdiff_subset, hAc, hmA, fun x hx => Finset.le_max' A x hx, hAC⟩
            exact ((Finset.mem_sdiff.mp hmSE).2 hmE).elim
          · exact Or.inr ⟨B, hBSE.trans Finset.sdiff_subset, hBc, hBC⟩

private theorem sorted_three {α : Type*} [LinearOrder α] (R : α → α → α → Prop)
    (s12 : ∀ a b c, R b a c → R a b c) (s23 : ∀ a b c, R a c b → R a b c)
    (ord : ∀ a b c, a ≤ b → b ≤ c → R a b c) (a b c : α) : R a b c := by
  have first (i j k : α) (ij : i ≤ j) : R i j k := by
    rcases le_total j k with jk | kj
    · exact ord _ _ _ ij jk
    apply s23
    rcases le_total i k with ik | ki
    · exact ord _ _ _ ik kj
    exact s12 _ _ _ (ord _ _ _ ki ij)
  rcases le_total a b with ab | ba
  · exact first _ _ _ ab
  exact s12 _ _ _ (first _ _ _ ba)

private theorem sorted_four {α : Type*} [LinearOrder α] (R : α → α → α → α → Prop)
    (s12 : ∀ a b c d, R b a c d → R a b c d) (s23 : ∀ a b c d, R a c b d → R a b c d)
    (s34 : ∀ a b c d, R a b d c → R a b c d)
    (ord : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → R a b c d) (a b c d : α) : R a b c d := by
  have first (i j k l : α) (ij : i ≤ j) (jk : j ≤ k) : R i j k l := by
    rcases le_total k l with kl | lk
    · exact ord _ _ _ _ ij jk kl
    apply s34
    rcases le_total j l with jl | lj
    · exact ord _ _ _ _ ij jl lk
    apply s23
    rcases le_total i l with il | li
    · exact ord _ _ _ _ il lj jk
    exact s12 _ _ _ _ (ord _ _ _ _ li ij jk)
  exact sorted_three (fun i j k => R i j k d) (fun i j k => s12 i j k d)
    (fun i j k => s23 i j k d) (fun i j k => first i j k d) a b c

private theorem paired_products (a b c u v w d : ℚ) :
    (a*u)*(b*v)*(c*w)*d^2=(a*b*c*d)*(u*v*w*d) := by ring

end


private theorem support :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness k S r v
  classical
  obtain ⟨n,exp,U,V,u,w,sep⟩:=v
  have cp:=card_union_add_card_inter U V
  have nz:=card_pos.mpr (show (U∩V).Nonempty from ⟨r,mem_inter.mpr ⟨u.2.2.1,w.2.2.1⟩⟩)
  have m:=u.2.1
  have j:=w.2.1
  refine ⟨U∪V,union_subset u.1 w.1,mem_union_left _ u.2.2.1,by omega,?_⟩
  intro T inT sub
  have uu:U⊆T:=(subset_union_left (s₂:=V)).trans inT
  have vv:V⊆T:=(subset_union_right (s₁:=U)).trans inT
  exact ⟨n,⟨exp.1,uu u.2.2.1,fun z hz nz=>exp.2.2 z (sub hz) nz⟩,U,V,⟨uu,u.2⟩,⟨vv,w.2⟩,sep⟩

private theorem keep_edge :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  ∀ {S T : Finset Point} {a b : Point} (_edge : Edge S a b) (_sub : T⊆S) (_aT : a∈T) (_bT : b∈T), Edge T a b := by
  classical
  intro Point det Edge S T a b edge sub aT bT
  exact ⟨aT,bT,edge.2.2.1,fun z hz=>edge.2.2.2 z (sub hz)⟩

private theorem extract :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_many : 2^(k-2)+1≤ S.card) {a b c : Point} (_hull : Ears S a b c) (_fa : Witness k S a) (_fb : Witness k S b) (_fc : Witness k S c), ∃ T⊆S,T.card=2^(k-2)+1 ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := by
  classical
  intro Point det quad Poly Edge Ears along cross norm2 Exposes angle Rooted Apart Witness k ks S many a b c hull fa fb fc
  have support : ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.support
  have keep_edge : ∀ {S T : Finset Point} {a b : Point} (_edge : Edge S a b) (_sub : T⊆S) (_aT : a∈T) (_bT : b∈T), Edge T a b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.keep_edge
  classical
  obtain ⟨A,aS,aa,ca,pa⟩:=support fa
  obtain ⟨B,bS,bb,cb,pb⟩:=support fb
  obtain ⟨C,cS,cc,ce,pc⟩:=support fc
  let W:=A∪B∪C
  have ws:W⊆S:=union_subset (union_subset aS bS) cS
  have wa:A⊆W:=(subset_union_left (s₂:=B)).trans subset_union_left
  have wb:B⊆W:=(subset_union_right (s₁:=A)).trans subset_union_left
  have wc:C⊆W:=subset_union_right
  have num:W.card≤ 2^(k-2)+1:=by
    have p:=card_union_le A B
    have q:=card_union_le (A∪B) C
    have h:=budget ks
    dsimp [W]
    omega
  obtain ⟨T,wt,ts,sz⟩:=exists_subsuperset_card_eq ws num many
  have aT:=wt (wa aa)
  have bT:=wt (wb bb)
  have cT:=wt (wc cc)
  exact ⟨T,ts,sz,⟨hull.1,keep_edge hull.2.1 ts aT bT,keep_edge hull.2.2 ts bT cT⟩,
    pa T (wa.trans wt) ts,pb T (wb.trans wt) ts,pc T (wc.trans wt) ts⟩

private theorem det_flip :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (a b c : Point), det b a c = -det a b c := by
  classical
  intro Point det a b c
  unfold det;ring

private theorem det_rotate :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (a b c : Point), det c a b = det a b c := by
  classical
  intro Point det a b c
  unfold det;ring

private theorem positive_norm :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  ∀ {n r z : Point} (_pos : 0< along n r z), 0< norm2 n := by
  classical
  intro Point along norm2 n r z pos
  change 0< n.1^2+n.2^2
  by_contra! ne
  have x:n.1=0:=by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn,sq_nonneg n.2]
  have y:n.2=0:=by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn,sq_nonneg n.1]
  simp [along,x,y] at pos

private theorem perturb_exposes :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  ∀ {S : Finset Point} {r : Point} (_hr : r∈S) (_other : ∃z∈S,z≠r) (n t : Point) (_weak : ∀z∈S,0≤ along n r z) (_face : ∀z∈S,z≠r → along n r z=0 → 0< along t r z), ∃m,Exposes m S r := by
  classical
  intro Point along norm2 Exposes S r hr other n t weak face
  have positive_norm : ∀ {n r z : Point} (_pos : 0< along n r z), 0< norm2 n := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.positive_norm
  obtain ⟨M,_,big⟩:=finite_bound S (fun z=>along t r z/along n r z)
  let m:Point:=(M*n.1+t.1,M*n.2+t.2)
  have all (z:Point) (hz:z∈S) (nz:z≠r) : 0< along m r z := by
    have eq:along m r z=M*along n r z+along t r z:=by dsimp [m,along];ring
    rw [eq]
    rcases eq_or_lt_of_le (weak z hz) with toZero|pos
    · rw [←toZero, mul_zero, zero_add]
      exact face z hz nz toZero.symm
    · have val: -(along t r z/along n r z)< M := (neg_le_abs _).trans_lt (big z hz)
      have mul: -along t r z< M*along n r z := (div_lt_iff₀ pos).mp (by simpa only [neg_div] using val)
      linarith
  obtain ⟨z,hz,nz⟩:=other
  exact ⟨m,positive_norm (all z hz nz),hr,all⟩

private theorem edge_exposes :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := by
  classical
  intro Point det Edge along norm2 Exposes S a b edge
  have perturb_exposes : ∀ {S : Finset Point} {r : Point} (_hr : r∈S) (_other : ∃z∈S,z≠r) (n t : Point) (_weak : ∀z∈S,0≤ along n r z) (_face : ∀z∈S,z≠r → along n r z=0 → 0< along t r z), ∃m,Exposes m S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.perturb_exposes
  rcases edge with ⟨ha,hb,ab,above⟩
  let n:Point:=(-(b.2-a.2),b.1-a.1)
  let t:Point:=(b.1-a.1,b.2-a.2)
  have na (z:Point):along n a z=det a b z:=by dsimp [n,along,det];ring
  have nb (z:Point):along n b z=det a b z:=by dsimp [n,along,det];ring
  have common (z:Point) (hz:z∈S) : 0≤ det a b z := by
    rcases eq_or_ne z a with rfl|ne
    · simp [det]
    rcases eq_or_ne z b with rfl|ne'
    · simp [det,mul_comm]
    exact (above z hz ne ne').le
  have pos:0<(b.1-a.1)^2+(b.2-a.2)^2:=by
    by_cases x:b.1-a.1=0
    · have y:b.2-a.2≠0:=fun z=>ab (Prod.ext (sub_eq_zero.mp x).symm (sub_eq_zero.mp z).symm)
      positivity
    · positivity
  constructor
  · apply perturb_exposes ha ⟨b,hb,ab.symm⟩ n t (fun z hz=>(na z) ▸ common z hz)
    intro z hz notA zero
    have zb:z=b:=by
      by_contra ne
      have p:=above z hz notA ne
      rw [na] at zero
      linarith
    subst z
    dsimp [along,t]
    nlinarith
  · apply perturb_exposes hb ⟨a,ha,ab⟩ n (-t.1,-t.2) (fun z hz=>(nb z) ▸ common z hz)
    intro z hz notB zero
    have za:z=a:=by
      by_contra ne
      have p:=above z hz ne notB
      rw [nb] at zero
      linarith
    subst z
    dsimp [along,t]
    nlinarith

private theorem consecutive :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  ∀ {S : Finset Point} (_sz : 3≤ S.card) (_gp : GP S) (_distinct : Set.InjOn Prod.fst (S:Set Point)), ∃a b c:Point,Ears S a b c := by
  classical
  intro Point det GP Edge Ears S sz gp distinct
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_flip
  classical
  obtain ⟨r,hr,left⟩:=S.exists_min_image Prod.fst (card_pos.mp (by omega))
  let R:=S.erase r
  have n:R.Nonempty:=by apply card_pos.mp;dsimp [R];rw [card_erase_of_mem hr];omega
  have dx (z:Point) (hz:z∈R):0< z.1-r.1:=by
    have m:=mem_erase.mp hz
    exact sub_pos.mpr (lt_of_le_of_ne (left z m.2) (fun e=>m.1 (distinct hr m.2 e).symm))
  let ray:=fun z:Point => (z.2-r.2)/(z.1-r.1)
  obtain ⟨b,hb,lo⟩:=R.exists_min_image ray n
  obtain ⟨a,ha,hi⟩:=R.exists_max_image ray n
  have low (z:Point) (hz:z∈R) (neq:z≠b):0< det r b z:=by
    have atb:=(mem_erase.mp hb);have atz:=(mem_erase.mp hz)
    have h:=(div_le_div_iff₀ (dx b hb) (dx z hz)).mp (lo z hz)
    have nz:=gp r hr b atb.2 z atz.2 atb.1.symm atz.1.symm neq.symm
    apply lt_of_le_of_ne _ nz.symm
    dsimp [det]
    linarith
  have high (z:Point) (hz:z∈R) (neq:z≠a):0< det a r z:=by
    have ata:=mem_erase.mp ha
    have atz:=mem_erase.mp hz
    have h:=(div_le_div_iff₀ (dx z hz) (dx a ha)).mp (hi z hz)
    have nz:=gp a ata.2 r hr z atz.2 ata.1 neq.symm atz.1.symm
    apply lt_of_le_of_ne _ nz.symm
    rw [det_flip]
    dsimp [det]
    linarith
  have ab:a≠b:=by
    intro eq
    subst b
    have sub:R⊆{a}:=by
      intro z hz
      by_contra no
      have ne:z≠a:=by simpa using no
      have l:=low z hz ne
      have u:=high z hz ne
      rw [det_flip] at u
      linarith
    have bound:=card_le_card sub
    simp only [card_singleton] at bound
    dsimp [R] at bound
    rw [card_erase_of_mem hr] at bound
    omega
  exact ⟨a,r,b,ab,⟨(mem_erase.mp ha).2,hr,(mem_erase.mp ha).1,
    fun z hz nz na=>high z (mem_erase.mpr ⟨na,hz⟩) nz⟩,
    ⟨hr,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,
    fun z hz na nb=>low z (mem_erase.mpr ⟨na,hz⟩) nb⟩⟩

private theorem det_swap12 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (p q r : Point), det q p r = -det p q r := by
  classical
  intro Point det p q r
  unfold det
  ring

private theorem det_swap23 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (p q r : Point), det p r q = -det p q r := by
  classical
  intro Point det p q r
  unfold det
  ring

private theorem quad_swap12 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad q p r s = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap12
  unfold quad
  rw [det_swap12 p q r, det_swap12 p q s]
  ring

private theorem quad_swap23 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad p r q s = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap12
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap23
  unfold quad
  rw [det_swap23 p q r, det_swap12 q r s]
  ring

private theorem quad_swap34 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad p q s r = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap23
  unfold quad
  rw [det_swap23 p r s, det_swap23 q r s]
  ring

private theorem faces_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Pairs (p q : Point) (S : Finset Point) : Prop :=
    ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  ∀ (p q : Point) (S : Finset Point), Faces p (insert q S) ↔ Faces p S ∧ Pairs p q S := by
  classical
  intro Point det quad Faces Pairs p q S
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap34
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc),
      fun _ ha _ hb => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨three, two⟩ a ha b hb c hc
    rcases Finset.mem_insert.mp ha with ea | haS
    · subst a
      rcases Finset.mem_insert.mp hb with eb | hbS
      · subst b
        simp [quad, det, mul_comm]
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [quad, det, mul_comm]
      exact two _ hbS _ hcS
    rcases Finset.mem_insert.mp hb with eb | hbS
    · subst b
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [quad, det, mul_comm]
      rw [quad_swap23 p q a c]
      exact two _ haS _ hcS
    rcases Finset.mem_insert.mp hc with ec | hcS
    · subst c
      rw [quad_swap34 p a q b, quad_swap23 p q a b]
      exact two _ haS _ hbS
    exact three _ haS _ hbS _ hcS

private theorem poly_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := by
  classical
  intro Point det quad Poly Faces p S
  let Pairs (p q : Point) (S : Finset Point) : Prop :=
    ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  have quad_swap12 : ∀ (p q r s : Point), quad q p r s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap12
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap34
  have faces_insert : ∀ (p q : Point) (S : Finset Point), Faces p (insert q S) ↔ Faces p S ∧ Pairs p q S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.faces_insert
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc _ hd => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)
        _ (Finset.mem_insert_of_mem hd),
      fun _ ha _ hb _ hc => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨four, three⟩ a ha b hb c hc d hd
    have face : Faces p (insert p S) := (faces_insert p p S).mpr
      ⟨three, fun r _ s _ => by simp [quad, det]⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact face _ hb _ hc _ hd
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [quad_swap12 b a c d]
      exact face _ ha _ hc _ hd
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [quad_swap23 a c b d, quad_swap12 c a b d]
      exact face _ ha _ hb _ hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rw [quad_swap34 a b d c, quad_swap23 a d b c, quad_swap12 d a b c]
      exact face _ ha _ hb _ hc
    exact four _ ha' _ hb' _ hc' _ hd'

private theorem gp_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := by
  classical
  intro Point det GP S q gp new_
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_flip
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_rotate
  intro a ha b hb c hc ab ac bc
  rcases mem_insert.mp ha with rfl|ao
  · have bo: b∈S:=(mem_insert.mp hb).resolve_left ab.symm
    have co: c∈S:=(mem_insert.mp hc).resolve_left ac.symm
    rw [det_rotate]
    exact new_ b bo c co bc
  rcases mem_insert.mp hb with rfl|bo
  · have co: c∈S:=(mem_insert.mp hc).resolve_left bc.symm
    rw [det_flip,det_rotate]
    exact neg_ne_zero.mpr (new_ a ao c co ac)
  rcases mem_insert.mp hc with rfl|co
  · exact new_ a ao b bo ab
  · exact gp a ao b bo c co ab ac bc

private theorem realize_split :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S : Finset Point} {r n : Point} (_gp : GP S) (_exp : Exposes n S r) {t : ℚ} (_off : ∀z∈S,z≠r → angle n r z≠t), ∃q,Near S r n t q := by
  classical
  intro Point det GP along cross norm2 Exposes angle Near S r n gp exp t off
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_flip
  have gp_insert : ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.gp_insert
  let d:Point:=(-n.1+t*n.2,-n.2-t*n.1)
  let err:=fun p:Point×Point=>(p.2.1-p.1.1)*d.2-(p.2.2-p.1.2)*d.1
  obtain ⟨M,mp,big⟩:=finite_bound (S×ˢS) (fun p=>err p/det p.1 p.2 r)
  let δ:ℚ:=1/(M+1)
  let q:Point:=(r.1+δ*d.1,r.2+δ*d.2)
  have mp':0< M+1:=by linarith
  have dp:0<δ:=one_div_pos.mpr mp'
  have outside:along n r q< 0:=by
    have eq:along n r q= -(δ*norm2 n):=by dsimp [along,q,d,norm2];ring
    rw [eq]
    exact neg_lt_zero.mpr (mul_pos dp exp.1)
  have fresh:q∉S:=by
    intro h
    by_cases eq:q=r
    · rw [eq] at outside
      simp [along] at outside
    · exact (exp.2.2 q h eq).not_gt outside
  have fixed (a:Point) (ha:a∈S) (b:Point) (hb:b∈S) (ab:a≠b) (ar:a≠r) (br:b≠r) :
      0< det a b r*det a b q := by
    let D:=det a b r
    let E:=err (a,b)
    have dn:D≠0:=gp a ha b hb r exp.2.1 ab ar br
    have small:|E/D|< M:=big (a,b) (mem_product.mpr ⟨ha,hb⟩)
    have low:= (neg_le_abs (E/D)).trans_lt small
    have bump:0<((M+1)+E/D)/(M+1):=div_pos (by linarith) mp'
    have eq:det a b r*det a b q=D^2*(((M+1)+E/D)/(M+1)):=by
      change D*det a b q=_
      have part:det a b q=D+δ*E:=by dsimp [det,q,D,E,err];ring
      rw [part]
      dsimp [δ]
      field_simp [dn,mp'.ne']
    rw [eq]
    exact mul_pos (sq_pos_of_ne_zero dn) bump
  have turn (z:Point) (hz:z∈S) (zr:z≠r) :
      det r z q=δ*along n r z*(angle n r z-t) := by
    have pos:=exp.2.2 z hz zr
    unfold angle
    field_simp [pos.ne']
    dsimp [det,along,cross,q,d]
    ring
  have newNz (z:Point) (hz:z∈S) (zr:z≠r):det r z q≠0:=by
    rw [turn z hz zr]
    exact mul_ne_zero (mul_pos dp (exp.2.2 z hz zr)).ne' (sub_ne_zero.mpr (off z hz zr))
  have newGP:GP (insert q S):=gp_insert gp (by
    intro a ha b hb ab
    by_cases eq:a=r
    · exact eq ▸ newNz b hb (fun e=>ab (eq.trans e.symm))
    by_cases be:b=r
    · subst b
      rw [det_flip]
      exact neg_ne_zero.mpr (newNz a ha eq)
    · exact fun zero=>(fixed a ha b hb ab eq be).ne' (by rw [zero,mul_zero]))
  refine ⟨q,fresh,newGP,fixed,?_,newNz⟩
  intro z hz zr
  rw [turn z hz zr,mul_pos_iff_of_pos_left (mul_pos dp (exp.2.2 z hz zr)),sub_pos]

private theorem poly_subset :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := by
  classical
  intro Point det quad Poly A B poly sub
  exact fun a ha b hb c hc d hd=>poly a (sub ha) b (sub hb) c (sub hc) d (sub hd)

private theorem transfer_face :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := by
  classical
  intro Point det quad GP along cross angle Faces Near S U r n q t gp sub nr near upper
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_rotate
  intro a ha b hb c hc
  rcases eq_or_ne a b with rfl|ab
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a c with rfl|ac
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b c with rfl|bc
  · simp [quad,det,mul_comm]
  have na:a≠r:=fun h=>nr (h ▸ ha)
  have nb:b≠r:=fun h=>nr (h ▸ hb)
  have nc:c≠r:=fun h=>nr (h ▸ hc)
  have gab:=near.2.2.1 a (sub ha) b (sub hb) ab na nb
  have gac:=near.2.2.1 a (sub ha) c (sub hc) ac na nc
  have gbc:=near.2.2.1 b (sub hb) c (sub hc) bc nb nc
  have nd:=gp a (sub ha) b (sub hb) c (sub hc) ab ac bc
  have both:0< quad r a b c*quad q a b c:=by
    calc
      0 < (det a b r*det a b q)*(det a c r*det a c q)*(det b c r*det b c q)*(det a b c)^2 :=
        mul_pos (mul_pos (mul_pos gab gac) gbc) (sq_pos_of_ne_zero nd)
      _ = _ := by
        unfold quad
        rw [det_rotate a b r,det_rotate a c r,det_rotate b c r,
          det_rotate a b q,det_rotate a c q,det_rotate b c q]
        exact paired_products _ _ _ _ _ _ _
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg bad.le (upper a ha b hb c hc))) both

private theorem forced_uniform :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := by
  classical
  intro Point det quad Poly GP along cross angle Near S U r n q t near sub rU poly a ha ar b hb br
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_rotate
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap23
  rcases eq_or_ne a b with rfl|ab
  · rfl
  have test:=poly r (mem_insert_of_mem rU) q (mem_insert_self ..) a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
  have f:=near.2.2.1 a (sub ha) b (sub hb) ab ar br
  have factor : quad r q a b=(det r a q*det r b q)*(det a b r*det a b q) := by
    unfold quad
    rw [det_swap23 r q a,det_swap23 r q b,det_rotate a b r,det_rotate a b q]
    ring
  rw [factor] at test
  have ok:=(mul_nonneg_iff_of_pos_right f).mp test
  rw [←near.2.2.2.1 a (sub ha) ar,←near.2.2.2.1 b (sub hb) br]
  have na:=near.2.2.2.2 a (sub ha) ar
  have nb:=near.2.2.2.2 b (sub hb) br
  rcases lt_or_gt_of_ne na with an|ap <;> rcases lt_or_gt_of_ne nb with bn|bp
  · simp [an.not_gt,bn.not_gt]
  · exact False.elim ((mul_neg_of_neg_of_pos an bp).not_ge ok)
  · exact False.elim ((mul_neg_of_pos_of_neg ap bn).not_ge ok)
  · simp [ap,bp]

private theorem every_split :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  ∀ {S : Finset Point} {r n : Point} {t : ℚ} {k : Nat} (_maximal : Largest k S) (_expose : Exposes n S r) (_off : ∀z∈S,z≠r → angle n r z≠t), ∃U:Finset Point, Rooted k S r U ∧ ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b) := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted S r n t k maximal expose off
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  have poly_insert : ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.poly_insert
  have realize_split : ∀ {S : Finset Point} {r n : Point} (_gp : GP S) (_exp : Exposes n S r) {t : ℚ} (_off : ∀z∈S,z≠r → angle n r z≠t), ∃q,Near S r n t q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.realize_split
  have poly_subset : ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.poly_subset
  have transfer_face : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.transfer_face
  have forced_uniform : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.forced_uniform
  classical
  obtain ⟨q,near⟩:=realize_split maximal.1 expose off
  have fails:¬Avoid k (insert q S):=by
    intro yes
    have bound:=maximal.2.2 (insert q S) near.2.1 yes
    rw [card_insert_of_notMem near.1] at bound
    omega
  unfold Avoid at fails
  push Not at fails
  obtain ⟨T,ts,card,poly⟩:=fails
  have member:q∈T:=by
    by_contra absent
    apply maximal.2.1 T _ card poly
    intro x hx
    exact (mem_insert.mp (ts hx)).resolve_left (fun e=>absent (e ▸ hx))
  let U:=T.erase q
  have sub:U⊆S:=fun x hx=>(mem_insert.mp (ts (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  have re:insert q U=T:=insert_erase member
  have c:U.card+1=k:=by
    dsimp [U]
    have h:=card_erase_add_one member
    omega
  have pin:Poly (insert q U):=re ▸ poly
  have old:=poly_subset poly (erase_subset q T)
  have rU:r∈U:=by
    by_contra absent
    apply maximal.2.1 (insert r U) (insert_subset expose.2.1 sub) (by rw [card_insert_of_notMem absent,c])
    exact (poly_insert r U).mpr ⟨old,transfer_face maximal.1 sub absent near
      ((poly_insert q U).mp pin).2⟩
  exact ⟨U,⟨sub,c,rU,old⟩,forced_uniform near sub rU pin⟩

private theorem direction :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {l u : ℚ} (_lt : l< u) (S : Finset Point) (r n : Point), ∃t:ℚ,l< t ∧ t< u ∧ ∀z∈S,z≠r → angle n r z≠t := by
  classical
  intro Point along cross angle l u lt S r n
  classical
  obtain ⟨t,within,off⟩:=(Set.Ioo_infinite lt).exists_notMem_finset (S.image (angle n r))
  refine ⟨t,within.1,within.2,?_⟩
  intro z hz _ eq
  exact off (mem_image.mpr ⟨z,hz,eq⟩)

private theorem other :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  ∀ {k : Nat} (_ks : 3≤ k) {r : Point} {S U : Finset Point} (_u : Rooted k S r U), (U.erase r).Nonempty := by
  classical
  intro Point det quad Poly Rooted k ks r S U u
  apply card_pos.mp
  rw [card_erase_of_mem u.2.2.1]
  have :=u.2.1
  omega

private theorem low_at :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let low (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).inf' ne (angle n r) else 0
  ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=low r n U := by
  classical
  intro Point along cross angle low r n U ne
  obtain ⟨x,xu,eq⟩:=(U.erase r).exists_mem_eq_inf' ne (angle n r)
  have m:=mem_erase.mp xu
  exact ⟨x,m.2,m.1,by simpa [low,ne] using eq.symm⟩

private theorem high_at :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let high (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).sup' ne (angle n r) else 0
  ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=high r n U := by
  classical
  intro Point along cross angle high r n U ne
  obtain ⟨x,xu,eq⟩:=(U.erase r).exists_mem_eq_sup' ne (angle n r)
  have m:=mem_erase.mp xu
  exact ⟨x,m.2,m.1,by simpa [high,ne] using eq.symm⟩

private theorem witness_at_exposed :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 3≤ k) {S : Finset Point} (_m : Largest k S) {n r : Point} (_exp : Exposes n S r), Witness k S r := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted Apart Witness k ks S m n r exp
  let low (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).inf' ne (angle n r) else 0
  let high (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).sup' ne (angle n r) else 0
  have every_split : ∀ {S : Finset Point} {r n : Point} {t : ℚ} {k : Nat} (_maximal : Largest k S) (_expose : Exposes n S r) (_off : ∀z∈S,z≠r → angle n r z≠t), ∃U:Finset Point, Rooted k S r U ∧ ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.every_split
  have direction : ∀ {l u : ℚ} (_lt : l< u) (S : Finset Point) (r n : Point), ∃t:ℚ,l< t ∧ t< u ∧ ∀z∈S,z≠r → angle n r z≠t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.direction
  have other : ∀ {k : Nat} (_ks : 3≤ k) {r : Point} {S U : Finset Point} (_u : Rooted k S r U), (U.erase r).Nonempty := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.other
  have low_at : ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=low r n U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.low_at
  have high_at : ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=high r n U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.high_at
  classical
  let family:=S.powerset.filter (Rooted k S r)
  have mem {W:Finset Point}:W∈family ↔ Rooted k S r W:=by
    constructor
    · intro hw;exact (mem_filter.mp hw).2
    · intro hw;exact mem_filter.mpr ⟨mem_powerset.mpr hw.1,hw⟩
  obtain ⟨t,_,_,off⟩:=direction (l:=0) (u:=1) (by decide) S r n
  obtain ⟨X,rx,_⟩:=every_split m exp off
  have nonempty:family.Nonempty:=⟨X,mem.mpr rx⟩
  obtain ⟨V,vm,lower⟩:=family.exists_max_image (low r n) nonempty
  obtain ⟨U,um,upper⟩:=family.exists_min_image (high r n) nonempty
  have ur:=mem.mp um
  have vr:=mem.mp vm
  refine ⟨n,exp,U,V,ur,vr,?_⟩
  have gap:high r n U≤ low r n V:=by
    by_contra! apart
    obtain ⟨cut,lowCut,cutHigh,clear⟩:=direction apart S r n
    obtain ⟨W,w,flat⟩:=every_split m exp clear
    obtain ⟨i,iw,ir,small⟩:=low_at r n W (other ks w)
    obtain ⟨j,jw,jr,big⟩:=high_at r n W (other ks w)
    have below:angle n r i< cut:=small ▸ (lower W (mem.mpr w)).trans_lt lowCut
    have above:cut< angle n r j:=big ▸ cutHigh.trans_le (upper W (mem.mpr w))
    exact below.not_gt ((flat i iw ir j jw jr).mpr above)
  intro x xu xr y yv yr
  have xx:x∈U.erase r:=mem_erase.mpr ⟨xr,xu⟩
  have yy:y∈V.erase r:=mem_erase.mpr ⟨yr,yv⟩
  have first:angle n r x≤ high r n U:=by
    simp only [high,dif_pos (other ks ur)]
    exact le_sup' _ xx
  have last:low r n V≤ angle n r y:=by
    simp only [low,dif_pos (other ks vr)]
    exact inf'_le _ yy
  exact first.trans (gap.trans last)

private theorem shear_inj :
  let Point:=ℚ×ℚ
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (tangent : ℚ), Function.Injective (shear tangent) := by
  classical
  intro Point shear tangent a b eq
  have x:=congrArg Prod.fst eq
  have y:=congrArg Prod.snd eq
  dsimp [shear] at x y
  exact Prod.ext (by rw [y] at x;linarith) y

private theorem shear_det :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := by
  classical
  intro Point det shear tangent a b c
  unfold det shear;dsimp;ring

private theorem shear_gp :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ {S : Finset Point} (tangent : ℚ) (_gp : GP S), GP (S.image (shear tangent)) := by
  classical
  intro Point det GP shear S tangent gp
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_det
  intro a ha b hb c hc ab ac bc
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
  obtain ⟨l,hl,rfl⟩:=mem_image.mp hc
  rw [shear_det]
  exact gp i hi j hj l hl (fun e=>ab (congrArg _ e)) (fun e=>ac (congrArg _ e)) (fun e=>bc (congrArg _ e))

private theorem choose_shear :
  let Point:=ℚ×ℚ
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := by
  classical
  intro Point shear S
  classical
  let bad:=fun z:Point×Point => (z.2.1-z.1.1)/(z.1.2-z.2.2)
  obtain ⟨t,_,fresh⟩:=(Set.Ioo_infinite (show (0:ℚ)< 1 by decide)).exists_notMem_finset ((S×ˢS).image bad)
  refine ⟨t,?_⟩
  intro a ha b hb same
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
  apply congrArg
  change i.1+t*i.2=j.1+t*j.2 at same
  by_cases y:i.2=j.2
  · exact Prod.ext (by rw [y] at same;linarith) y
  · exfalso
    apply fresh
    refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr y)).mpr
    nlinarith [same]

private theorem pull_edge :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ {S : Finset Point} {a b : Point} {tangent : ℚ} (_ha : a∈S) (_hb : b∈S) (_e : Edge (S.image (shear tangent)) (shear tangent a) (shear tangent b)), Edge S a b := by
  classical
  intro Point det Edge shear S a b tangent ha hb e
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_inj
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_det
  refine ⟨ha,hb,fun z=>e.2.2.1 (congrArg _ z),?_⟩
  intro z hz za zb
  simpa only [shear_det] using e.2.2.2 (shear tangent z) (mem_image_of_mem _ hz)
    ((shear_inj tangent).ne za) ((shear_inj tangent).ne zb)

private theorem consecutive_general :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  ∀ {S : Finset Point} (_n : 3≤ S.card) (_gp : GP S), ∃a b c:Point,Ears S a b c := by
  classical
  intro Point det GP Edge Ears S n gp
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  have consecutive : ∀ {S : Finset Point} (_sz : 3≤ S.card) (_gp : GP S) (_distinct : Set.InjOn Prod.fst (S:Set Point)), ∃a b c:Point,Ears S a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.consecutive
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_inj
  have shear_gp : ∀ {S : Finset Point} (tangent : ℚ) (_gp : GP S), GP (S.image (shear tangent)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_gp
  have choose_shear : ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.choose_shear
  have pull_edge : ∀ {S : Finset Point} {a b : Point} {tangent : ℚ} (_ha : a∈S) (_hb : b∈S) (_e : Edge (S.image (shear tangent)) (shear tangent a) (shear tangent b)), Edge S a b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.pull_edge
  obtain ⟨t,distinct⟩:=choose_shear S
  have size:(S.image (shear t)).card=S.card:=card_image_of_injective _ (shear_inj t)
  obtain ⟨a,b,c,non,ab,bc⟩:=consecutive (size ▸ n) (shear_gp t gp) distinct
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ab.1
  obtain ⟨j,hj,rfl⟩:=mem_image.mp bc.1
  obtain ⟨l,hl,rfl⟩:=mem_image.mp bc.2.1
  exact ⟨i,j,l,fun eq=>non (congrArg _ eq),pull_edge hi hj ab,pull_edge hj hl bc⟩

private theorem maximum_selection :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_maximal : Largest k S) (_many : 2^(k-2)+1≤ S.card), ∃ T⊆S,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧ ∃ a b c:Point,
      Ears S a b c ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Ears along cross norm2 Exposes angle Rooted Apart Witness k ks S maximal many
  have extract : ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_many : 2^(k-2)+1≤ S.card) {a b c : Point} (_hull : Ears S a b c) (_fa : Witness k S a) (_fb : Witness k S b) (_fc : Witness k S c), ∃ T⊆S,T.card=2^(k-2)+1 ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.extract
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.edge_exposes
  have witness_at_exposed : ∀ {k : Nat} (_ks : 3≤ k) {S : Finset Point} (_m : Largest k S) {n r : Point} (_exp : Exposes n S r), Witness k S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.witness_at_exposed
  have consecutive_general : ∀ {S : Finset Point} (_n : 3≤ S.card) (_gp : GP S), ∃a b c:Point,Ears S a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.consecutive_general
  have cap:=budget ks
  obtain ⟨a,b,c,hull⟩:=consecutive_general (by omega) maximal.1
  obtain ⟨⟨na,ea⟩,⟨nb,eb⟩⟩:=edge_exposes hull.2.1
  obtain ⟨nc,ec⟩:=(edge_exposes hull.2.2).2
  obtain ⟨T,ts,ct,edges,wa,wb,wc⟩:=extract ks many hull (witness_at_exposed (by omega) maximal ea)
    (witness_at_exposed (by omega) maximal eb) (witness_at_exposed (by omega) maximal ec)
  exact ⟨T,ts,ct,(fun i hi j hj q hq=>maximal.1 i (ts hi) j (ts hj) q (ts hq)),
    (fun W sub=>maximal.2.1 W (sub.trans ts)),a,b,c,hull,edges,wa,wb,wc⟩

private theorem rationalTurns :
  let rationalDet (x y : ℚ → ℚ) (a b c : ℚ) : ℚ :=
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  ∀ (x y : ℚ → ℚ) {a b c d : ℚ} (_hab : x a < x b) (_hbc : x b < x c) (_hcd : x c < x d), (0 < rationalDet x y a b c → 0 < rationalDet x y b c d →
      0 < rationalDet x y a b d ∧ 0 < rationalDet x y a c d) ∧
    (¬ 0 < rationalDet x y a b c → ¬ 0 < rationalDet x y b c d →
      ¬ 0 < rationalDet x y a b d ∧ ¬ 0 < rationalDet x y a c d) := by
  classical
  intro rationalDet x y a b c d hab hbc hcd
  have id₁ : (x c - x b) * rationalDet x y a b d =
      (x d - x b) * rationalDet x y a b c + (x b - x a) * rationalDet x y b c d := by
    unfold rationalDet
    ring
  have id₂ : (x c - x b) * rationalDet x y a c d =
      (x d - x c) * rationalDet x y a b c + (x c - x a) * rationalDet x y b c d := by
    unfold rationalDet
    ring
  have hba := sub_pos.mpr hab
  have hcb := sub_pos.mpr hbc
  have hdc := sub_pos.mpr hcd
  have hdb := sub_pos.mpr (hbc.trans hcd)
  have hca := sub_pos.mpr (hab.trans hbc)
  constructor
  · intro hp hq
    constructor
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₁]
      exact add_pos (mul_pos hdb hp) (mul_pos hba hq)
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₂]
      exact add_pos (mul_pos hdc hp) (mul_pos hca hq)
  · intro hp hq
    have nonpos₁ : (x c - x b) * rationalDet x y a b d ≤ 0 := by
      rw [id₁]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdb.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hba.le (le_of_not_gt hq))
    have nonpos₂ : (x c - x b) * rationalDet x y a c d ≤ 0 := by
      rw [id₂]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdc.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hca.le (le_of_not_gt hq))
    exact ⟨fun h => (not_lt_of_ge nonpos₁) (mul_pos hcb h),
      fun h => (not_lt_of_ge nonpos₂) (mul_pos hcb h)⟩

private theorem homogeneous_poly :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  ∀ (p : ℚ→ Point) (A : Finset ℚ) (side : Bool) (_all : ∀i∈A,∀j∈A,∀l∈A,i< j → j< l → if side then 0≤ det (p i) (p j) (p l) else det (p i) (p j) (p l)≤ 0), Poly (A.image p) := by
  classical
  intro Point det quad Poly p A side all
  have quad_swap12 : ∀ (p q r s : Point), quad q p r s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap12
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.quad_swap34
  classical
  let Q:=fun a b c d : ↥A => 0≤ quad (p a) (p b) (p c) (p d)
  have ordered (a b c d:↥A) (ab:a≤ b) (bc:b≤ c) (cd:c≤ d) : Q a b c d:=by
    rcases eq_or_lt_of_le ab with rfl|ab
    · simp [Q,quad,det,mul_comm]
    rcases eq_or_lt_of_le bc with rfl|bc
    · simp [Q,quad,det,mul_comm]
    rcases eq_or_lt_of_le cd with rfl|cd
    · simp [Q,quad,det,mul_comm]
    have x:=all a a.2 b b.2 c c.2 ab bc
    have y:=all a a.2 b b.2 d d.2 ab (bc.trans cd)
    have z:=all a a.2 c c.2 d d.2 (ab.trans bc) cd
    have t:=all b b.2 c c.2 d d.2 bc cd
    dsimp [Q,quad]
    cases side
    · simp only [Bool.false_eq_true,if_false] at x y z t
      rw [mul_assoc (_ * _) _ _]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos x y) (mul_nonneg_of_nonpos_of_nonpos z t)
    · simp only [if_true] at x y z t
      exact mul_nonneg (mul_nonneg (mul_nonneg x y) z) t
  have total:=sorted_four Q
    (fun a b c d e=> by simpa only [Q,quad_swap12 (p a) (p b)] using e)
    (fun a b c d e=> by simpa only [Q,quad_swap23 (p a) (p b) (p c)] using e)
    (fun a b c d e=> by simpa only [Q,quad_swap34 (p a) (p b) (p c) (p d)] using e)
    ordered
  intro a ha b hb c hc d hd
  obtain ⟨i,im,rfl⟩:=mem_image.mp ha
  obtain ⟨j,jm,rfl⟩:=mem_image.mp hb
  obtain ⟨k,km,rfl⟩:=mem_image.mp hc
  obtain ⟨l,lm,rfl⟩:=mem_image.mp hd
  exact total ⟨i,im⟩ ⟨j,jm⟩ ⟨k,km⟩ ⟨l,lm⟩

private theorem crude_bound :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  ∀ {k : Nat} (_ks : 2≤ k) (S : Finset Point) (_avoids : Avoid k S), S.card≤(k+k-4).choose (k-2) := by
  classical
  intro Point det quad Poly Avoid k ks S avoids
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  let rationalDet (x y : ℚ → ℚ) (a b c : ℚ) : ℚ :=
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_inj
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.shear_det
  have choose_shear : ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.choose_shear
  have rationalTurns : ∀ (x y : ℚ → ℚ) {a b c d : ℚ} (_hab : x a < x b) (_hbc : x b < x c) (_hcd : x c < x d), (0 < rationalDet x y a b c → 0 < rationalDet x y b c d →
      0 < rationalDet x y a b d ∧ 0 < rationalDet x y a c d) ∧
    (¬ 0 < rationalDet x y a b c → ¬ 0 < rationalDet x y b c d →
      ¬ 0 < rationalDet x y a b d ∧ ¬ 0 < rationalDet x y a c d) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.rationalTurns
  have homogeneous_poly : ∀ (p : ℚ→ Point) (A : Finset ℚ) (side : Bool) (_all : ∀i∈A,∀j∈A,∀l∈A,i< j → j< l → if side then 0≤ det (p i) (p j) (p l) else det (p i) (p j) (p l)≤ 0), Poly (A.image p) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.homogeneous_poly
  classical
  obtain ⟨t,distinct⟩:=choose_shear S
  let xx:=fun p:Point=>(shear t p).1
  let I:=S.image xx
  have xs:Set.InjOn xx (S:Set Point):=fun _ ha _ hb eq=>shear_inj t
    (distinct (mem_image_of_mem (shear t) ha) (mem_image_of_mem (shear t) hb) eq)
  have count:I.card=S.card:=card_image_of_injOn xs
  let pt:=fun z:ℚ=>if hz:z∈I then Classical.choose (mem_image.mp hz) else (0,0)
  have loc (z:ℚ) (hz:z∈I):pt z∈S ∧ xx (pt z)=z:=by
    rw [show pt z=Classical.choose (mem_image.mp hz) by simp only [pt,dif_pos hz]]
    exact Classical.choose_spec (mem_image.mp hz)
  let yy:=fun u:ℚ=>(shear t (pt u)).2
  let C:=fun a b c:ℚ=>0< rationalDet id yy a b c
  have atP (z:ℚ) (hz:z∈I) : shear t (pt z)=(z,yy z):=Prod.ext (loc z hz).2 rfl
  have cmap (a b c:ℚ) (ha:a∈I) (hb:b∈I) (hc:c∈I) : C a b c ↔ 0< det (pt a) (pt b) (pt c) := by
    change 0< det (a,yy a) (b,yy b) (c,yy c) ↔ _
    rw [←atP a ha,←atP b hb,←atP c hc,shear_det]
  by_contra! excess
  have sz: (k+k-4).choose (k-2)< I.card:=by rw [count];exact excess
  have forbid (T:Finset ℚ) (sub:T⊆I) (size:T.card=k) (side:Bool) (co:
      ∀i∈T,∀j∈T,∀l∈T,i< j → j< l → if side then 0≤ det (pt i) (pt j) (pt l) else det (pt i) (pt j) (pt l)≤ 0) : False := by
    have inj:Set.InjOn pt (T:Set ℚ):=by
      intro i hi j hj eq
      rw [←(loc i (sub hi)).2,←(loc j (sub hj)).2,eq]
    exact avoids (T.image pt) (by intro z hz;obtain ⟨i,hi,rfl⟩:=mem_image.mp hz;exact (loc i (sub hi)).1)
      ((card_image_of_injOn inj).trans size) (homogeneous_poly pt T side co)
  rcases transitive_cup_cap C (fun ⦃a b c d⦄ ab bc cd=>(rationalTurns id yy ab bc cd).1)
    (fun ⦃a b c d⦄ ab bc cd=>(rationalTurns id yy ab bc cd).2)
    (k+k) k k rfl ks ks I sz with ⟨A,sA,ca,pa⟩|⟨B,sB,cb,pb⟩
  · exact forbid A sA ca true (fun i hi j hj l hl ij jl=>
      ((cmap i j l (sA hi) (sA hj) (sA hl)).mp (pa i hi j hj l hl ij jl)).le)
  · exact forbid B sB cb false (fun i hi j hj l hl ij jl=>le_of_not_gt (fun pos=>
      pb i hi j hj l hl ij jl ((cmap i j l (sB hi) (sB hj) (sB hl)).mpr pos)))

private theorem maximum_exists :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  ∀ {k : Nat} (_ks : 2≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S), ∃M:Finset Point,Largest k M ∧ S.card≤ M.card := by
  classical
  intro Point det quad Poly GP Avoid Largest k ks S gp avoid
  have crude_bound : ∀ {k : Nat} (_ks : 2≤ k) (S : Finset Point) (_avoids : Avoid k S), S.card≤(k+k-4).choose (k-2) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.crude_bound
  classical
  let nums:=(range ((k+k-4).choose (k-2)+1)).filter (fun n=>∃T:Finset Point,GP T ∧ Avoid k T ∧ T.card=n)
  have listed (T:Finset Point) (g:GP T) (a:Avoid k T) : T.card∈nums:=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (crude_bound ks T a)),⟨T,g,a,rfl⟩⟩
  have ne:nums.Nonempty:=⟨_,listed S gp avoid⟩
  let n:=nums.max' ne
  obtain ⟨M,mG,mA,sz⟩ := (mem_filter.mp (max'_mem nums ne)).2
  refine ⟨M,⟨mG,mA,?_⟩,?_⟩
  · intro T tG tA
    rw [sz]
    exact le_max' nums _ (listed T tG tA)
  · rw [sz]
    exact le_max' nums _ (listed S gp avoid)

private theorem counterexample_selection :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S) (_many : 2^(k-2)+1≤ S.card), ∃M:Finset Point,Largest k M ∧ ∃ T⊆M,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧
      ∃ a b c:Point,Ears M a b c ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Ears along cross norm2 Exposes angle Rooted Apart Witness k ks S gp avoid many
  have maximum_selection : ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_maximal : Largest k S) (_many : 2^(k-2)+1≤ S.card), ∃ T⊆S,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧ ∃ a b c:Point,
      Ears S a b c ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.maximum_selection
  have maximum_exists : ∀ {k : Nat} (_ks : 2≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S), ∃M:Finset Point,Largest k M ∧ S.card≤ M.card := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.maximum_exists
  obtain ⟨M,maximal,limit⟩:=maximum_exists (by omega) gp avoid
  exact ⟨M,maximal,maximum_selection ks maximal (many.trans limit)⟩

private theorem pt_det :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := by
  classical
  intro Point det iDet pt N x y i j k
  simp [det,pt,iDet]

private theorem gp_image :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  ∀ {N : ℕ} (x y : Fin N → ℤ) (_nz : ∀ i j k, i< j → j< k → iDet x y i j k≠0), GP (univ.image (pt x y)) := by
  classical
  intro Point det GP iDet pt N x y nz
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap12
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.det_swap23
  have pt_det : ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.pt_det
  let P := pt x y
  let R := fun i j k : Fin N => i ≠ j → i ≠ k → j ≠ k → det (P i) (P j) (P k) ≠ 0
  have sorted (i j k : Fin N) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    intro neij _ nejk
    rw [show det (P i) (P j) (P k) = ↑(iDet x y i j k) from pt_det ..]
    exact_mod_cast nz _ _ _ (lt_of_le_of_ne ij neij) (lt_of_le_of_ne jk nejk)
  have all (i j k : Fin N) : R i j k := by
    apply sorted_three R _ _ sorted
    · intro a b c h neab neac nebc he
      exact h neab.symm nebc neac (by rw [det_swap12 (P a) (P b) (P c),he,neg_zero])
    · intro a b c h neab neac nebc he
      exact h neac neab nebc.symm (by rw [det_swap23 (P a) (P b) (P c),he,neg_zero])
  intro p hp q hq r hr pq pr qr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hr
  exact all i j k (fun e=>pq (congrArg P e)) (fun e=>pr (congrArg P e)) (fun e=>qr (congrArg P e))

private theorem agrees :
  ∀ (a b : ℚ) (_na : a ≠ 0) (_nb : b ≠ 0), (decide (0< a) = decide (0< b)) ↔ 0< a*b := by
  classical
  intro a b na nb
  rw [decide_eq_decide,mul_pos_iff]
  constructor
  · intro h
    by_cases z : 0< a
    · exact Or.inl ⟨z,h.mp z⟩
    exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt z) na, lt_of_le_of_ne
      (le_of_not_gt (fun t => z (h.mpr t))) nb⟩
  · rintro (⟨p,q⟩ | ⟨p,q⟩)
    · exact ⟨fun _ => q,fun _ => p⟩
    exact ⟨fun z => (p.asymm z).elim,fun z => (q.asymm z).elim⟩

private theorem paired_iff_product :
  ∀ (a b c d : ℚ) (_na : a≠0) (_nb : b≠0) (_nc : c≠0) (_nd : d≠0) (_word : decide (0< a)=decide (0< b) ∨ decide (0< c)=decide (0< d)), (decide (0< a)=decide (0< b) ∧ decide (0< c)=decide (0< d)) ↔ 0≤ a*b*c*d := by
  classical
  intro a b c d na nb nc nd word
  have agrees : ∀ (a b : ℚ) (_na : a ≠ 0) (_nb : b ≠ 0), (decide (0< a) = decide (0< b)) ↔ 0< a*b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.agrees
  rw [agrees a b na nb,agrees c d nc nd] at word ⊢
  rw [show a*b*c*d = (a*b)*(c*d) by ring]
  constructor
  · rintro ⟨p,q⟩
    exact (mul_pos p q).le
  · intro h
    have z := lt_of_le_of_ne h (mul_ne_zero (mul_ne_zero na nb) (mul_ne_zero nc nd)).symm
    rcases word with p | q
    · exact ⟨p,(mul_pos_iff_of_pos_left p).mp z⟩
    exact ⟨(mul_pos_iff_of_pos_right q).mp z,q⟩

private theorem target_of_three :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let ThreeAnchorBound : Prop := ∀k:Nat, 7≤ k → ∀T:Finset Point,GP T → T.card=2^(k-2)+1 →
    (∃a b c:Point,Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c) →
    ∃V⊆T,V.card=k ∧ Poly V
  ∀ (_bound : ThreeAnchorBound), OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  classical
  intro Point det quad Poly GP Edge Ears along cross norm2 Exposes angle Rooted Apart Witness ThreeAnchorBound bound
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  have counterexample_selection : ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S) (_many : 2^(k-2)+1≤ S.card), ∃M:Finset Point,Largest k M ∧ ∃ T⊆M,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧
      ∃ a b c:Point,Ears M a b c ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.counterexample_selection
  have pt_det : ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.pt_det
  have gp_image : ∀ {N : ℕ} (x y : Fin N → ℤ) (_nz : ∀ i j k, i< j → j< k → iDet x y i j k≠0), GP (univ.image (pt x y)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.gp_image
  have paired_iff_product : ∀ (a b c d : ℚ) (_na : a≠0) (_nb : b≠0) (_nc : c≠0) (_nd : d≠0) (_word : decide (0< a)=decide (0< b) ∨ decide (0< c)=decide (0< d)), (decide (0< a)=decide (0< b) ∧ decide (0< c)=decide (0< d)) ↔ 0≤ a*b*c*d := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2.paired_iff_product
  classical
  intro k ks
  dsimp only
  intro col legal realized _
  obtain ⟨x,y,mono,saved⟩:=realized
  let p:=pt x y
  let S:=univ.image p
  have inj:Function.Injective p:=by
    intro a b h
    apply mono.injective
    have e:=congrArg Prod.fst h
    change (x a:ℚ)=(x b:ℚ) at e
    exact_mod_cast e
  have size:S.card=2^(k-2)+1:=by simp [S,card_image_of_injective _ inj]
  have gp:GP S:=gp_image x y (fun i j l ab bc=>(saved i j l ab bc).1)
  have valid (i j l:Fin (2^(k-2)+1)) (ij:i< j) (jl:j< l) :
      det (p i) (p j) (p l)≠0 ∧ col i j l=decide (0< det (p i) (p j) (p l)) := by
    have f:=saved i j l ij jl
    change iDet x y i j l≠0 ∧ col i j l=decide (0< iDet x y i j l) at f
    change det (pt x y i) (pt x y j) (pt x y l)≠0 ∧ _
    simpa only [p,pt_det,Int.cast_ne_zero,Int.cast_pos] using f
  by_contra no
  have avoid:Avoid k S:=by
    intro V vs ct convex
    let A:=univ.filter (fun i=>p i∈V)
    have point {i}:i∈A ↔ p i∈V:=by simp [A]
    have image:A.image p=V:=by
      ext z
      constructor
      · rintro hz
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
        exact point.mp hi
      · intro hz
        obtain ⟨i,_,rfl⟩:=mem_image.mp (vs hz)
        exact mem_image_of_mem _ (point.mpr hz)
    apply no
    refine ⟨A,?_,?_⟩
    · rw [←(card_image_of_injective A inj),image,ct]
    · intro a ha b hb c hc d hd ab bc cd
      obtain ⟨nx,e₁⟩:=valid _ _ _ ab bc
      obtain ⟨ny,e₂⟩:=valid _ _ _ ab (bc.trans cd)
      obtain ⟨nz,e₃⟩:=valid _ _ _ (ab.trans bc) cd
      obtain ⟨nt,e₄⟩:=valid _ _ _ bc cd
      have one : col a b c=col a b d ∨ col a c d=col b c d := by
        rcases legal a b c d ab bc cd with s|s|s
        · exact Or.inl s.1
        · exact Or.inl s.1
        · exact Or.inr s.2
      rw [e₁,e₂,e₃,e₄] at one ⊢
      exact (paired_iff_product _ _ _ _ nx ny nz nt one).mpr
        (convex _ (point.mp ha) _ (point.mp hb) _ (point.mp hc) _ (point.mp hd))
  obtain ⟨M,_,T,_,ct,tG,tA,a,b,c,_,ears,wa,wb,wc⟩:=counterexample_selection ks gp avoid size.ge
  obtain ⟨W,sub,sz,shape⟩:=bound k ks T tG ct ⟨a,b,c,ears,wa,wb,wc⟩
  exact tA W sub sz shape

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  intro seven higher
  apply target_of_three
  intro k large T general size corners
  rcases eq_or_lt_of_le large with rfl|more
  · exact seven T general size corners
  · exact higher k more T general size corners

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R2
