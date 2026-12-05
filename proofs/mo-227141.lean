import OMAStatements.S_mo_227141
import Mathlib

/-!
# Disproof of MathOverflow #227141

We disprove the claim that for all finite connected vertex-transitive simple graphs `H₁` and `H₂`
with `H₁` non-complete and `|V(H₂)| ≥ 2`, every atomic part of `G = H₁ ∘ H₂` is isomorphic to
`H₂`.

## Counterexample

Take `H₁ = C₅ ∘ K₂` on `Fin 5 × Bool` (10 vertices, 5-regular, connected, vertex-transitive,
non-complete, with `κ(H₁) = 4 < 5 = δ(H₁)`) and `H₂ = K₂` on `Bool` (2 vertices, connected,
vertex-transitive). Then `G = H₁ ∘ H₂` on `(Fin 5 × Bool) × Bool` has 20 vertices and is
11-regular.

1. The 8-vertex subset `C₀ = {((i, a), b) | i = 0 ∨ i = 2}` disconnects `G`, separating
   `((1, false), false)` from `((3, false), false)`. Hence every minimum cutset `C` of `G`
   satisfies `|C| ≤ 8`.
2. Since `G` admits a cutset, `G` admits a minimum cutset, a part, and therefore an atomic
   part `A` (a connected component of `G - C` for some minimum cutset `C`).
3. For any vertex `u ∈ A`, every neighbor `w` of `u` in `G` belongs to `(A \ {u}) ∪ C`,
   because any neighbor outside `C` lies in the same connected component of `G - C` as `u`.
   Since `deg_G(u) = 11` and `|C| ≤ 8`, we obtain `11 ≤ (|A| - 1) + 8`, so `|A| ≥ 4`.
4. Thus `G.induce A` cannot be isomorphic to `H₂ = K₂` (which has cardinality `2`).
-/

namespace Mo227141Disproof

open OMA.S_mo_227141

private def C5 : SimpleGraph (Fin 5) where
  Adj i j := j - i = 1 ∨ i - j = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by
    rcases h with h | h <;> simp at h⟩

private def K2 : SimpleGraph Bool where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def H1 : SimpleGraph (Fin 5 × Bool) := lexProd C5 K2

private def G0 : SimpleGraph ((Fin 5 × Bool) × Bool) := lexProd H1 K2

private def adjG0Bool (x y : (Fin 5 × Bool) × Bool) : Bool :=
  (decide (y.1.1 - x.1.1 = 1) || decide (x.1.1 - y.1.1 = 1)) ||
  (decide (x.1.1 = y.1.1) && decide (x.1.2 ≠ y.1.2)) ||
  (decide (x.1 = y.1) && decide (x.2 ≠ y.2))

private lemma adjG0Bool_iff (x y : (Fin 5 × Bool) × Bool) :
    adjG0Bool x y = true ↔ G0.Adj x y := by
  simp only [adjG0Bool, G0, H1, C5, K2, lexProd, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

private lemma adjG0Bool_deg (v : (Fin 5 × Bool) × Bool) :
    (Finset.univ.filter (fun w => adjG0Bool v w = true)).card = 11 := by
  revert v
  decide

private lemma H1_connected : H1.Connected := by
  refine ⟨fun u v => ?_⟩
  have hstep : ∀ i : Fin 5, H1.Adj (i, false) (i + 1, false) := fun i =>
    Or.inl (Or.inl (by simp))
  have hzero : ∀ p : Fin 5 × Bool, H1.Reachable (0, false) p := by
    rintro ⟨i, b⟩
    have hi : H1.Reachable (0, false) (i, false) := by
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact (hstep 0).reachable
      · exact (hstep 0).reachable.trans (hstep 1).reachable
      · exact (hstep 0).reachable.trans ((hstep 1).reachable.trans (hstep 2).reachable)
      · exact (hstep 0).reachable.trans
          ((hstep 1).reachable.trans ((hstep 2).reachable.trans (hstep 3).reachable))
    cases b
    · exact hi
    · exact hi.trans (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, Bool.false_ne_true⟩))
  exact (hzero u).symm.trans (hzero v)

private lemma K2_connected : K2.Connected := by
  refine ⟨fun a b => ?_⟩
  cases a <;> cases b
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable Bool.false_ne_true
  · exact SimpleGraph.Adj.reachable Bool.false_ne_true.symm
  · exact SimpleGraph.Reachable.refl _

private lemma H1_vertexTransitive : IsVertexTransitive H1 := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  let d : Fin 5 := j - i
  let c : Bool := xor a b
  have hxor_inv : ∀ x : Bool, xor (xor x c) c = x := by
    intro x
    cases x <;> cases c <;> rfl
  have hxor_ne : ∀ x y : Bool, (xor x c ≠ xor y c) ↔ x ≠ y := by
    intro x y
    cases x <;> cases y <;> cases c <;> decide
  refine ⟨{
    toFun := fun p => (p.1 + d, xor p.2 c)
    invFun := fun p => (p.1 - d, xor p.2 c)
    left_inv := fun ⟨x, y⟩ => Prod.ext (add_sub_cancel_right x d) (hxor_inv y)
    right_inv := fun ⟨x, y⟩ => Prod.ext (sub_add_cancel x d) (hxor_inv y)
    map_rel_iff' := by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      change (C5.Adj (x₁ + d) (y₁ + d) ∨ (x₁ + d = y₁ + d ∧ K2.Adj (xor x₂ c) (xor y₂ c))) ↔
        (C5.Adj x₁ y₁ ∨ (x₁ = y₁ ∧ K2.Adj x₂ y₂))
      simp only [C5, K2, add_sub_add_right_eq_sub, add_left_inj, hxor_ne] }, ?_⟩
  apply Prod.ext
  · change i + (j - i) = j
    exact add_sub_cancel i j
  · change xor a (xor a b) = b
    cases a <;> cases b <;> rfl

private lemma K2_vertexTransitive : IsVertexTransitive K2 := by
  intro a b
  let c : Bool := xor a b
  have hxor_inv : ∀ x : Bool, xor (xor x c) c = x := by
    intro x
    cases x <;> cases c <;> rfl
  have hxor_ne : ∀ x y : Bool, (xor x c ≠ xor y c) ↔ x ≠ y := by
    intro x y
    cases x <;> cases y <;> cases c <;> decide
  refine ⟨{
    toFun := fun x => xor x c
    invFun := fun x => xor x c
    left_inv := hxor_inv
    right_inv := hxor_inv
    map_rel_iff' := fun {x y} => hxor_ne x y }, ?_⟩
  change xor a (xor a b) = b
  cases a <;> cases b <;> rfl

private lemma H1_ne_top : H1 ≠ ⊤ := by
  intro h
  have hadj : H1.Adj ((0 : Fin 5), false) ((2 : Fin 5), false) := by
    rw [h]
    decide
  have hfalse : ¬ H1.Adj ((0 : Fin 5), false) ((2 : Fin 5), false) := by
    simp only [H1, C5, K2, lexProd]
    decide
  exact hfalse hadj

private def C0 : Finset ((Fin 5 × Bool) × Bool) :=
  Finset.univ.filter (fun p => decide (p.1.1 = 0 ∨ p.1.1 = 2) = true)

private lemma C0_card : C0.card = 8 := by decide

private lemma C0_isCutset : IsCutset G0 C0 := by
  intro hpre
  let v1 : {p : (Fin 5 × Bool) × Bool // p ∈ (C0 : Set ((Fin 5 × Bool) × Bool))ᶜ} :=
    ⟨((1, false), false), by simp [C0]⟩
  let v3 : {p : (Fin 5 × Bool) × Bool // p ∈ (C0 : Set ((Fin 5 × Bool) × Bool))ᶜ} :=
    ⟨((3, false), false), by simp [C0]⟩
  obtain ⟨w⟩ := hpre v1 v3
  have hstep_stay : ∀ k : Fin 5, (k - 1 = 1 ∨ 1 - k = 1 ∨ 1 = k) →
      ¬ (k = 0 ∨ k = 2) → k = 1 := by decide
  have hwalk : ∀ {x y : {p : (Fin 5 × Bool) × Bool // p ∈ (C0 : Set ((Fin 5 × Bool) × Bool))ᶜ}},
      (G0.induce (C0 : Set ((Fin 5 × Bool) × Bool))ᶜ).Walk x y →
      x.1.1.1 = 1 → y.1.1.1 = 1 := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons u z t hadj _ ih =>
      intro hu
      apply ih
      have hzC : ¬ (z.1.1.1 = 0 ∨ z.1.1.1 = 2) := by
        have hz := z.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, C0, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        exact hz
      have hrel : z.1.1.1 - 1 = 1 ∨ 1 - z.1.1.1 = 1 ∨ 1 = z.1.1.1 := by
        have hG : G0.Adj u.1 z.1 := hadj
        rcases hG with (hC5 | ⟨heq, _⟩) | ⟨heq, _⟩
        · rcases hC5 with h1 | h2
          · rw [hu] at h1
            exact Or.inl h1
          · rw [hu] at h2
            exact Or.inr (Or.inl h2)
        · rw [hu] at heq
          exact Or.inr (Or.inr heq)
        · have heq1 : u.1.1.1 = z.1.1.1 := congrArg Prod.fst heq
          rw [hu] at heq1
          exact Or.inr (Or.inr heq1)
      exact hstep_stay z.1.1.1 hrel hzC
  have h31 : (3 : Fin 5) = 1 := hwalk w rfl
  exact (by decide : (3 : Fin 5) ≠ 1) h31

end Mo227141Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227141.main) := by
  intro hmain
  classical
  let V := (Fin 5 × Bool) × Bool
  -- Step 1: Obtain a minimum cutset `Cmin` of `G0`.
  have hex_cut : ∃ n : ℕ, ∃ C : Finset V,
      OMA.S_mo_227141.IsCutset Mo227141Disproof.G0 C ∧ C.card = n :=
    ⟨Mo227141Disproof.C0.card, Mo227141Disproof.C0, Mo227141Disproof.C0_isCutset, rfl⟩
  obtain ⟨Cmin, hCmin_cut, hCmin_card⟩ := Nat.find_spec hex_cut
  have hCmin_min : OMA.S_mo_227141.IsMinCutset Mo227141Disproof.G0 Cmin := by
    refine ⟨hCmin_cut, fun C' hC' => ?_⟩
    rw [hCmin_card]
    exact Nat.find_min' hex_cut ⟨C', hC', rfl⟩
  -- Step 2: Obtain a part `A0` of `G0` from `Cmin`.
  have hcompl_ne : Nonempty {p : V // p ∈ (Cmin : Set V)ᶜ} := by
    by_contra hne
    apply hCmin_cut
    intro u
    exact (hne ⟨u⟩).elim
  obtain ⟨x0⟩ := hcompl_ne
  let K0 := (Mo227141Disproof.G0.induce (Cmin : Set V)ᶜ).connectedComponentMk x0
  let A0 : Set V := Subtype.val '' K0.supp
  have hA0_part : OMA.S_mo_227141.IsPart Mo227141Disproof.G0 A0 :=
    ⟨Cmin, K0, hCmin_min, rfl⟩
  -- Step 3: Obtain an atomic part `A` of `G0`.
  have hex_part : ∃ n : ℕ, ∃ A : Set V,
      OMA.S_mo_227141.IsPart Mo227141Disproof.G0 A ∧ Nat.card A = n :=
    ⟨Nat.card A0, A0, hA0_part, rfl⟩
  obtain ⟨A, hA_part, hA_card⟩ := Nat.find_spec hex_part
  have hA_atomic : OMA.S_mo_227141.IsAtomicPart Mo227141Disproof.G0 A := by
    refine ⟨hA_part, fun B hB => ?_⟩
    rw [hA_card]
    exact Nat.find_min' hex_part ⟨B, hB, rfl⟩
  -- Step 4: Apply `hmain` to `H1`, `K2`, and `A` to obtain `G0.induce A ≃g K2`.
  have hiso : Nonempty (Mo227141Disproof.G0.induce A ≃g Mo227141Disproof.K2) :=
    hmain (Fin 5 × Bool) Bool Mo227141Disproof.H1 Mo227141Disproof.K2
      Mo227141Disproof.H1_connected Mo227141Disproof.K2_connected
      Mo227141Disproof.H1_vertexTransitive Mo227141Disproof.K2_vertexTransitive
      Mo227141Disproof.H1_ne_top (by decide) A hA_atomic
  obtain ⟨e⟩ := hiso
  -- Step 5: Derive `|A| = 2` and pick a vertex `u ∈ A`.
  let Afin : Finset V := A.toFinset
  have hAfin_card : Afin.card = 2 := by
    have h1 : Afin.card = Fintype.card A := by
      simp [Afin, Set.toFinset_card]
    have h2 : Fintype.card A = Fintype.card Bool := Fintype.card_congr e.toEquiv
    rw [h1, h2]
    decide
  have hu0_memA : (e.symm false).1 ∈ A := (e.symm false).2
  -- Step 6: Unpack `IsPart G0 A` and bound `deg(u) ≤ (|A| - 1) + |C|`.
  obtain ⟨C, K, hC_min, hA_eq⟩ := hA_part
  have hC_le : C.card ≤ 8 := by
    calc
      C.card ≤ Mo227141Disproof.C0.card := hC_min.2 Mo227141Disproof.C0 Mo227141Disproof.C0_isCutset
      _ = 8 := Mo227141Disproof.C0_card
  have hu0_memK : (e.symm false).1 ∈ Subtype.val '' K.supp := by
    rwa [← hA_eq]
  obtain ⟨u, huK, _⟩ := hu0_memK
  have hu_in_Afin : u.1 ∈ Afin := by
    simp only [Afin, Set.mem_toFinset, hA_eq]
    exact ⟨u, huK, rfl⟩
  have hsub : Finset.univ.filter (fun w => Mo227141Disproof.adjG0Bool u.1 w = true) ⊆
      Afin.erase u.1 ∪ C := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hadj : Mo227141Disproof.G0.Adj u.1 w := (Mo227141Disproof.adjG0Bool_iff u.1 w).mp hw
    by_cases hwC : w ∈ C
    · exact Finset.mem_union_right _ hwC
    · apply Finset.mem_union_left
      rw [Finset.mem_erase]
      refine ⟨(Mo227141Disproof.G0.ne_of_adj hadj).symm, ?_⟩
      simp only [Afin, Set.mem_toFinset, hA_eq]
      let w' : {p : V // p ∈ (C : Set V)ᶜ} := ⟨w, hwC⟩
      have hadj_ind : (Mo227141Disproof.G0.induce (C : Set V)ᶜ).Adj u w' := hadj
      have hcomp_eq : (Mo227141Disproof.G0.induce (C : Set V)ᶜ).connectedComponentMk u =
          (Mo227141Disproof.G0.induce (C : Set V)ᶜ).connectedComponentMk w' :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj_ind.reachable
      have hwK : w' ∈ K.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huK ⊢
        rw [← hcomp_eq, huK]
      exact ⟨w', hwK, rfl⟩
  have hdeg : (Finset.univ.filter (fun w => Mo227141Disproof.adjG0Bool u.1 w = true)).card = 11 :=
    Mo227141Disproof.adjG0Bool_deg u.1
  have hle : (Finset.univ.filter (fun w => Mo227141Disproof.adjG0Bool u.1 w = true)).card ≤
      (Afin.erase u.1 ∪ C).card := Finset.card_le_card hsub
  have hunion : (Afin.erase u.1 ∪ C).card ≤ (Afin.erase u.1).card + C.card :=
    Finset.card_union_le _ _
  have herase : (Afin.erase u.1).card = Afin.card - 1 := Finset.card_erase_of_mem hu_in_Afin
  omega
