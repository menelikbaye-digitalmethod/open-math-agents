import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
Exact proof of the selected 53-vertex H3 obligation of Erdős151's K4-free variant.
Star and square anchor certificates are strengthened to retain two nonadjacent
vertices of the dense subgraph. A two-root coloring of the residual, together
with R(3,6)<=18, gives the eight additional vertices needed for tau(G)<=41.
This proves the named reduction node, not the full Erdős151 conjecture.

Structural lemmas are adapted from the existing parent reduction H4's parent R1.
Bikov's link lemma reuses SanskarX10's merged PR10981, with its finite template
certificate checked against explicit witnesses to reduce peak kernel memory.
The R(3,6) proof follows Cariolaro; its original authors and sources are credited
in the preserved source comments below.
-/


/- Pure-kernel proof of Bikov's 7-vertex link-extension lemma (R1.H1.R1.H1.R1.H1.R1.H4). -/
-- Step: Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H4
-- Credit: @SanskarX10

-- === BEGIN HELPERS ===
private abbrev V := Fin 7

private def TF (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

private def Saturated (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

private def Bip (G : SimpleGraph V) : Prop :=
  ∃ d : V → Bool, ∀ x y, G.Adj x y → d x ≠ d y

private def HasC5 (G : SimpleGraph V) (a : Equiv.Perm V) : Prop :=
  G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
    G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

private def onCycle (i : Fin 5) : V :=
  Fin.castLE (show 5 ≤ 7 by decide) i

private def OutsideTwo (G : SimpleGraph V) (a : Equiv.Perm V) : Prop :=
  ∀ u : V, (u = a 5 ∨ u = a 6) →
    ∃ i j : Fin 5, i ≠ j ∧
      ∀ l : Fin 5, G.Adj u (a (onCycle l)) ↔ l = i ∨ l = j

private lemma exists_maximal_tf (k : ℕ) (L : SimpleGraph (Fin k))
    (hk : k ≤ 7) (ht : L.CliqueFree 3) :
    ∃ (f : Fin k ↪ V) (M : SimpleGraph V),
      TF M ∧ Saturated M ∧ ∀ x y, L.Adj x y → M.Adj (f x) (f y) := by
  classical
    let f : Fin k ↪ V :=
      ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    let B : V → V → Prop :=
      fun x y => ∃ i j, f i = x ∧ f j = y ∧ L.Adj i j
    have hBsym : ∀ x y, B x y → B y x := by
      intro x y h
      rcases h with ⟨i, j, hix, hjy, hij⟩
      exact ⟨j, i, hjy, hix, L.symm.symm i j hij⟩
    have hBloopy : ∀ x, ¬ B x x := by
      intro x h
      rcases h with ⟨i, j, hix, hjx, hij⟩
      have heq : i = j := f.injective (hix.trans hjx.symm)
      subst j
      exact L.loopless.irrefl i hij
    have hBtf : ∀ x y z, B x y → B y z → B z x → False := by
      intro x y z hxy hyz hzx
      rcases hxy with ⟨i, j, hix, hjy, hij⟩
      rcases hyz with ⟨j', l, hj'y, hlz, hjl⟩
      rcases hzx with ⟨l', i', hl'z, hix', hli⟩
      have hj : j = j' := f.injective (hjy.trans hj'y.symm)
      have hl : l = l' := f.injective (hlz.trans hl'z.symm)
      have hi : i' = i := f.injective (hix'.trans hix.symm)
      subst j'
      subst l'
      subst i'
      have hneij : i ≠ j := by
        intro heq
        subst j
        exact L.loopless.irrefl i hij
      have hnejl : j ≠ l := by
        intro heq
        subst l
        exact L.loopless.irrefl j hjl
      have hneil : i ≠ l := by
        intro heq
        subst l
        exact L.loopless.irrefl i hli
      have hji : L.Adj j i := L.symm.symm i j hij
      have hlj : L.Adj l j := L.symm.symm j l hjl
      have hil : L.Adj i l := L.symm.symm l i hli
      have hClique : L.IsClique (↑({i, j, l} : Finset (Fin k))) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          first
          | exact False.elim (hab rfl)
          | exact hij
          | exact hji
          | exact hjl
          | exact hlj
          | exact hli
          | exact hil
      have hcard : ({i, j, l} : Finset (Fin k)).card = 3 := by
        simp [hneij, hnejl, hneil, ne_comm]
      have hNC : L.IsNClique 3 ({i, j, l} : Finset (Fin k)) :=
        ⟨hClique, hcard⟩
      exact (ht {i, j, l}) hNC
    let S₀ : Finset (V × V) := Finset.univ.filter fun p => B p.1 p.2
    have hS₀sym : ∀ x y, (x, y) ∈ S₀ → (y, x) ∈ S₀ := by
      intro x y h
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hBsym x y (Finset.mem_filter.mp h).2⟩
    have hS₀loop : ∀ x, (x, x) ∉ S₀ := by
      intro x h
      exact hBloopy x (Finset.mem_filter.mp h).2
    have hS₀tf : ∀ x y z, (x, y) ∈ S₀ → (y, z) ∈ S₀ → (z, x) ∈ S₀ → False := by
      intro x y z hxy hyz hzx
      exact hBtf x y z
        (Finset.mem_filter.mp hxy).2
        (Finset.mem_filter.mp hyz).2
        (Finset.mem_filter.mp hzx).2
    have hS₀base : ∀ i j, L.Adj i j → (f i, f j) ∈ S₀ := by
      intro i j hij
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨i, j, rfl, rfl, hij⟩⟩
    let Good (s : Finset (V × V)) : Prop :=
      (∀ x y, (x, y) ∈ s → (y, x) ∈ s) ∧
      (∀ x, (x, x) ∉ s) ∧
      (∀ x y z, (x, y) ∈ s → (y, z) ∈ s → (z, x) ∈ s → False) ∧
      (∀ i j, L.Adj i j → (f i, f j) ∈ s)
    let C : Finset (Finset (V × V)) := Finset.univ.powerset.filter Good
    have hC : C.Nonempty := by
      refine ⟨S₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p)
      · exact ⟨hS₀sym, hS₀loop, hS₀tf, hS₀base⟩
    have hnset : (C.image Finset.card).Nonempty := by
      rcases hC with ⟨s, hs⟩
      exact ⟨s.card, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
    let n : ℕ := (C.image Finset.card).max' hnset
    have hnmem : n ∈ C.image Finset.card := Finset.max'_mem _ _
    obtain ⟨S, hSC, hSn⟩ := Finset.mem_image.mp hnmem
    have hSgood : Good S := (Finset.mem_filter.mp hSC).2
    have hSmax (T : Finset (V × V)) (hT : Good T) : T.card ≤ S.card := by
      have hTm : T ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p), hT⟩
      have hcard : T.card ∈ C.image Finset.card :=
        Finset.mem_image.mpr ⟨T, hTm, rfl⟩
      calc
        T.card ≤ n := Finset.le_max' _ _ hcard
        _ = S.card := hSn.symm
    let M : SimpleGraph V :=
      { Adj := fun x y => (x, y) ∈ S
        symm := ⟨by
          intro x y h
          exact hSgood.1 x y h⟩
        loopless := ⟨by
          intro x h
          exact hSgood.2.1 x h⟩ }
    refine ⟨f, M, ?_, ?_, ?_⟩
    · intro x y z hxy hyz hzx
      exact hSgood.2.2.1 x y z hxy hyz hzx
    · intro x y hxy hnot
      by_contra hsat
      have hNoCommon : ∀ z, ¬ ((x, z) ∈ S ∧ (y, z) ∈ S) := by
        intro z hz
        apply hsat
        exact ⟨z, by simpa [M] using hz.1, by simpa [M] using hz.2⟩
      let T : Finset (V × V) := S ∪ {(x, y), (y, x)}
      let Extra (a b : V) : Prop :=
        (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      have memT (a b : V) :
          (a, b) ∈ T ↔ (a, b) ∈ S ∨ Extra a b := by
        simp [T, Extra, Prod.mk.injEq] <;> tauto
      have hextra (a b : V) : Extra a b → Extra b a := by
        intro h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
      have hTloop : ∀ a, (a, a) ∉ T := by
        intro a ha
        rcases (memT a a).mp ha with hs | he
        · exact hSgood.2.1 a hs
        · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hxy (ha.symm.trans hb)
          · exact hxy.symm (ha.symm.trans hb)
      have htwoNew : ∀ a b c, Extra a b → Extra b c → c = a := by
        intro a b c hab hbc
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a
          subst b
          rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact False.elim (hxy.symm hbx)
          · exact hcx
        · subst a
          subst b
          rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact hcy
          · exact False.elim (hxy hby)
      have hsingleNew : ∀ a b c, Extra a b →
          (b, c) ∈ S → (c, a) ∈ S → False := by
        intro a b c hab hbc hca
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a
          subst b
          exact hNoCommon c ⟨hSgood.1 c x hca, hbc⟩
        · subst a
          subst b
          exact hNoCommon c ⟨hbc, hSgood.1 c y hca⟩
      have hExtraLoop : ∀ a, ¬ Extra a a := by
        intro a he
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hxy (ha.symm.trans hb)
        · exact hxy.symm (ha.symm.trans hb)
      have hTgood : Good T := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b hab
          rcases (memT a b).mp hab with hs | he
          · exact (memT b a).mpr (Or.inl (hSgood.1 a b hs))
          · exact (memT b a).mpr (Or.inr (hextra a b he))
        · exact hTloop
        · intro a b c hab hbc hca
          rcases (memT a b).mp hab with habS | habE
          · rcases (memT b c).mp hbc with hbcS | hbcE
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hSgood.2.2.1 a b c habS hbcS hcaS
              · exact hsingleNew c a b hcaE habS hbcS
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hsingleNew b c a hbcE hcaS habS
              · have heq : a = b := htwoNew b c a hbcE hcaE
                subst a
                exact hSgood.2.1 b habS
          · rcases (memT b c).mp hbc with hbcS | hbcE
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hsingleNew a b c habE hbcS hcaS
              · have heq : b = c := htwoNew c a b hcaE habE
                subst c
                exact hSgood.2.1 b hbcS
            · rcases (memT c a).mp hca with hcaS | hcaE
              · have heq : c = a := htwoNew a b c habE hbcE
                subst c
                exact hSgood.2.1 a hcaS
              · have heq : c = a := htwoNew a b c habE hbcE
                subst c
                exact hExtraLoop a hcaE
        · intro i j hij
          exact (memT (f i) (f j)).mpr
            (Or.inl (hSgood.2.2.2 i j hij))
      have hnew : (x, y) ∉ S := by
        simpa [M] using hnot
      have hstrict : S ⊂ T := by
        refine ⟨Finset.subset_union_left, ?_⟩
        intro hTS
        have hxyT : (x, y) ∈ T :=
          (memT x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact hnew (hTS hxyT)
      have hcard : S.card < T.card := Finset.card_lt_card hstrict
      exact (not_le_of_gt hcard) (hSmax T hTgood)
    · intro i j hij
      exact hSgood.2.2.2 i j hij

private lemma exists_c5_of_not_bipartite (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (hb : ¬ Bip M) :
    ∃ a : Equiv.Perm V, HasC5 M a := by
  classical
    by_contra hno
    have swapAt (p : Equiv.Perm V) (i b : V) :
        (Equiv.swap (p i) b * p) i = b := by
      simp
    have swapKeep (p : Equiv.Perm V) (i j b : V) (hij : i ≠ j)
        (hb : b ≠ p j) :
        (Equiv.swap (p i) b * p) j = p j := by
      have hp : p j ≠ p i := by
        intro h
        exact hij (p.injective h).symm
      change Equiv.swap (p i) b (p j) = p j
      simp [Equiv.swap_apply_def, hp, hp.symm, hb, hb.symm]
    let d : V → Bool := fun x => if M.Adj 0 x then true else false
    have hB : Bip M := by
      refine ⟨d, ?_⟩
      intro x y hxy
      by_cases hx : M.Adj 0 x
      · by_cases hy : M.Adj 0 y
        · have htri : False := ht 0 x y hx hxy (M.symm.symm 0 y hy)
          exact False.elim htri
        · simp [d, hx, hy]
      · by_cases hy : M.Adj 0 y
        · simp [d, hx, hy]
        · have hx0 : x ≠ 0 := by
            intro h
            subst x
            exact hy hxy
          have hy0 : y ≠ 0 := by
            intro h
            subst y
            exact hx (M.symm.symm x 0 hxy)
          have hxy' : x ≠ y := by
            intro h
            subst y
            exact M.loopless.irrefl x hxy
          obtain ⟨z, h0z, hxz⟩ := hs 0 x hx0.symm hx
          obtain ⟨w, h0w, hyw⟩ := hs 0 y hy0.symm hy
          have hz0 : z ≠ 0 := by
            intro h
            subst z
            exact M.loopless.irrefl 0 h0z
          have hzx : z ≠ x := by
            intro h
            subst z
            exact M.loopless.irrefl x hxz
          have hzy : z ≠ y := by
            intro h
            subst z
            exact hy h0z
          have hw0 : w ≠ 0 := by
            intro h
            subst w
            exact M.loopless.irrefl 0 h0w
          have hwx : w ≠ x := by
            intro h
            subst w
            exact hx h0w
          have hwy : w ≠ y := by
            intro h
            subst w
            exact M.loopless.irrefl y hyw
          have hzw : z ≠ w := by
            intro h
            subst w
            exact ht x y z hxy hyw (M.symm.symm x z hxz)
          let p0 : Equiv.Perm V := 1
          have hp00 : p0 0 = 0 := by simp [p0]
          let p1 : Equiv.Perm V := Equiv.swap (p0 1) z * p0
          have hp10 : p1 0 = 0 := by
            change (Equiv.swap (p0 1) z * p0) 0 = 0
            rw [swapKeep p0 1 0 z (by decide) (by simpa [hp00] using hz0)]
            exact hp00
          have hp11 : p1 1 = z := by
            change (Equiv.swap (p0 1) z * p0) 1 = z
            exact swapAt p0 1 z
          let p2 : Equiv.Perm V := Equiv.swap (p1 2) x * p1
          have hp20 : p2 0 = 0 := by
            change (Equiv.swap (p1 2) x * p1) 0 = 0
            rw [swapKeep p1 2 0 x (by decide) (by simpa [hp10] using hx0)]
            exact hp10
          have hp21 : p2 1 = z := by
            change (Equiv.swap (p1 2) x * p1) 1 = z
            rw [swapKeep p1 2 1 x (by decide) (by simpa [hp11] using hzx.symm)]
            exact hp11
          have hp22 : p2 2 = x := by
            change (Equiv.swap (p1 2) x * p1) 2 = x
            exact swapAt p1 2 x
          let p3 : Equiv.Perm V := Equiv.swap (p2 3) y * p2
          have hp30 : p3 0 = 0 := by
            change (Equiv.swap (p2 3) y * p2) 0 = 0
            rw [swapKeep p2 3 0 y (by decide) (by simpa [hp20] using hy0)]
            exact hp20
          have hp31 : p3 1 = z := by
            change (Equiv.swap (p2 3) y * p2) 1 = z
            rw [swapKeep p2 3 1 y (by decide) (by simpa [hp21] using hzy.symm)]
            exact hp21
          have hp32 : p3 2 = x := by
            change (Equiv.swap (p2 3) y * p2) 2 = x
            rw [swapKeep p2 3 2 y (by decide) (by simpa [hp22] using hxy'.symm)]
            exact hp22
          have hp33 : p3 3 = y := by
            change (Equiv.swap (p2 3) y * p2) 3 = y
            exact swapAt p2 3 y
          let p4 : Equiv.Perm V := Equiv.swap (p3 4) w * p3
          have hp40 : p4 0 = 0 := by
            change (Equiv.swap (p3 4) w * p3) 0 = 0
            rw [swapKeep p3 4 0 w (by decide) (by simpa [hp30] using hw0)]
            exact hp30
          have hp41 : p4 1 = z := by
            change (Equiv.swap (p3 4) w * p3) 1 = z
            rw [swapKeep p3 4 1 w (by decide) (by simpa [hp31] using hzw.symm)]
            exact hp31
          have hp42 : p4 2 = x := by
            change (Equiv.swap (p3 4) w * p3) 2 = x
            rw [swapKeep p3 4 2 w (by decide) (by simpa [hp32] using hwx)]
            exact hp32
          have hp43 : p4 3 = y := by
            change (Equiv.swap (p3 4) w * p3) 3 = y
            rw [swapKeep p3 4 3 w (by decide) (by simpa [hp33] using hwy)]
            exact hp33
          have hp44 : p4 4 = w := by
            change (Equiv.swap (p3 4) w * p3) 4 = w
            exact swapAt p3 4 w
          have hcycle : HasC5 M p4 := by
            change M.Adj (p4 0) (p4 1) ∧ M.Adj (p4 1) (p4 2) ∧
              M.Adj (p4 2) (p4 3) ∧ M.Adj (p4 3) (p4 4) ∧
              M.Adj (p4 4) (p4 0)
            rw [hp40, hp41, hp42, hp43, hp44]
            exact ⟨h0z, M.symm.symm x z hxz, hxy, hyw,
              M.symm.symm 0 w h0w⟩
          exact False.elim (hno ⟨p4, hcycle⟩)
    exact hb hB

private lemma outside_deg_two_in_c5 (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (a : Equiv.Perm V) (ha : HasC5 M a) :
    OutsideTwo M a := by
  intro u hu
  let x : Fin 5 → V := fun i => a (onCycle i)
  let P : Fin 5 → Prop := fun i => M.Adj u (x i)
  have five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have hi : i.val < 5 := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  have idx (r : Fin 5) :
      (r + 1) + 1 = r + 2 ∧ (r + 2) + 1 = r + 3 ∧
      (r + 3) + 2 = r ∧ (r + 4) + 1 = r ∧
      r + 2 ≠ r ∧ r + 3 ≠ r := by
    rcases five r with rfl | rfl | rfl | rfl | rfl <;> decide
  have offsets (r l : Fin 5) :
      l = r ∨ l = r + 1 ∨ l = r + 2 ∨ l = r + 3 ∨ l = r + 4 := by
    rcases five r with rfl | rfl | rfl | rfl | rfl <;>
      rcases five l with rfl | rfl | rfl | rfl | rfl <;> decide
  have rev {b c : V} (h : M.Adj b c) : M.Adj c b := M.symm.symm b c h
  obtain ⟨h01, h12, h23, h34, h40⟩ := ha
  have edge (r : Fin 5) : M.Adj (x r) (x (r + 1)) := by
    rcases five r with rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
  have edge23 (r : Fin 5) : M.Adj (x (r + 2)) (x (r + 3)) := by
    rw [← (idx r).2.1]
    exact edge (r + 2)
  have edge40 (r : Fin 5) : M.Adj (x (r + 4)) (x r) := by
    have h := edge (r + 4)
    rw [(idx r).2.2.2.1] at h
    exact h
  have chord (r : Fin 5) : ¬ M.Adj (x r) (x (r + 2)) := by
    intro h
    have hnext := edge (r + 1)
    rw [(idx r).1] at hnext
    exact ht (x r) (x (r + 1)) (x (r + 2)) (edge r) hnext (rev h)
  have ind (i j : Fin 5) (e : M.Adj (x i) (x j)) (hi : P i) (hj : P j) : False :=
    ht u (x i) (x j) hi e (rev (show M.Adj u (x j) from hj))
  have cover (z : V) : (∃ i : Fin 5, z = x i) ∨ z = a 5 ∨ z = a 6 := by
    let w : V := a.symm z
    have hw : a w = z := a.apply_symm_apply z
    have hwlt : w.val < 7 := w.isLt
    by_cases h : w.val < 5
    · let i : Fin 5 := ⟨w.val, h⟩
      have he : w = onCycle i := Fin.ext rfl
      exact Or.inl ⟨i, hw.symm.trans (congrArg (fun b : V => a b) he)⟩
    · have hv : w.val = 5 ∨ w.val = 6 := by omega
      rcases hv with h5 | h6
      · have he : w = 5 := Fin.ext h5
        exact Or.inr (Or.inl (hw.symm.trans (congrArg (fun b : V => a b) he)))
      · have he : w = 6 := Fin.ext h6
        exact Or.inr (Or.inr (hw.symm.trans (congrArg (fun b : V => a b) he)))
  have une (i : Fin 5) : u ≠ x i := by
    intro he
    have hi : i.val < 5 := i.isLt
    rcases hu with h | h
    · have hv := congrArg (fun b : V => b.val) (a.injective (h.symm.trans he))
      change 5 = i.val at hv
      omega
    · have hv := congrArg (fun b : V => b.val) (a.injective (h.symm.trans he))
      change 6 = i.val at hv
      omega
  obtain ⟨v, hv⟩ : ∃ v : V, ∀ z : V,
      (z = a 5 ∨ z = a 6) → z ≠ u → z = v := by
    rcases hu with h | h
    · refine ⟨a 6, ?_⟩
      intro z hz hn
      exact hz.elim (fun hz5 => False.elim (hn (hz5.trans h.symm))) id
    · refine ⟨a 5, ?_⟩
      intro z hz hn
      exact hz.elim id (fun hz6 => False.elim (hn (hz6.trans h.symm)))
  have force (i : Fin 5) (hi : ¬ P i)
      (hn : ∀ j : Fin 5, P j → ¬ M.Adj (x i) (x j)) : M.Adj v (x i) := by
    obtain ⟨z, huz, hiz⟩ := hs u (x i) (une i) hi
    rcases cover z with ⟨j, hj⟩ | hz
    · rw [hj] at huz hiz
      exact False.elim (hn j huz hiz)
    · have hzu : z ≠ u := by
        intro he
        rw [he] at huz
        exact M.loopless.irrefl u huz
      rw [hv z hz hzu] at hiz
      exact rev hiz
  have pair : ∃ i j : Fin 5, i ≠ j ∧ P i ∧ P j := by
    classical
    apply Classical.byContradiction
    intro hn
    by_cases hex : ∃ r : Fin 5, P r
    · obtain ⟨r, hr⟩ := hex
      have unique (j : Fin 5) (hj : P j) : j = r := by
        apply Classical.byContradiction
        intro hne
        exact hn ⟨j, r, hne, hj, hr⟩
      have nv2 : ¬ P (r + 2) := fun h => (idx r).2.2.2.2.1 (unique _ h)
      have nv3 : ¬ P (r + 3) := fun h => (idx r).2.2.2.2.2 (unique _ h)
      have e2 := force (r + 2) nv2 (by
        intro j hj he
        rw [unique j hj] at he
        exact chord r (rev he))
      have e3 := force (r + 3) nv3 (by
        intro j hj he
        rw [unique j hj] at he
        apply chord (r + 3)
        rw [(idx r).2.2.1]
        exact he)
      exact ht v (x (r + 2)) (x (r + 3)) e2 (edge23 r) (rev e3)
    · have empty (i : Fin 5) : ¬ P i := fun hi => hex ⟨i, hi⟩
      have e0 := force 0 (empty 0) (fun j hj => False.elim (empty j hj))
      have e1 := force 1 (empty 1) (fun j hj => False.elim (empty j hj))
      exact ht v (x 0) (x 1) e0 h01 (rev e1)
  have pack (r : Fin 5) (hr : P r) (hr2 : P (r + 2)) :
      ∃ i j : Fin 5, i ≠ j ∧ ∀ l : Fin 5, P l ↔ l = i ∨ l = j := by
    refine ⟨r, r + 2, (idx r).2.2.2.2.1.symm, ?_⟩
    intro l
    constructor
    · intro hl
      rcases offsets r l with h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hl
        exact False.elim (ind r (r + 1) (edge r) hr hl)
      · exact Or.inr h
      · rw [h] at hl
        exact False.elim (ind (r + 2) (r + 3) (edge23 r) hr2 hl)
      · rw [h] at hl
        exact False.elim (ind (r + 4) r (edge40 r) hl hr)
    · intro hl
      exact hl.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ hr2)
  obtain ⟨i, j, hij, hi, hj⟩ := pair
  rcases offsets i j with h | h | h | h | h
  · exact False.elim (hij h.symm)
  · rw [h] at hj
    exact False.elim (ind i (i + 1) (edge i) hi hj)
  · rw [h] at hj
    exact pack i hi hj
  · apply pack j hj
    rw [h, (idx i).2.2.1]
    exact hi
  · rw [h] at hj
    exact False.elim (ind (i + 4) i (edge40 i) hj hi)

private def cycleEdges : List (V × V) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

private def templateEdges (t : Fin 3) : List (V × V) :=
  cycleEdges ++
    (match t.val with
      | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
      | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
      | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

private def TemplateAdj (t : Fin 3) (x y : V) : Prop :=
  (x, y) ∈ templateEdges t ∨ (y, x) ∈ templateEdges t

private abbrev CoverStep (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

private abbrev CoverDisjoint (i j k l : Fin 5) : Prop :=
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

private def coverPattern (i j k l : Fin 5) : List (V × V) :=
  cycleEdges ++
    ([(5, onCycle i), (5, onCycle j), (6, onCycle k), (6, onCycle l)] ++
      (if CoverDisjoint i j k l then [(5, 6)] else []))

private def coverRelabel (r : Fin 5) (b : Bool) (x : V) : V :=
  if h : x.val < 5 then
    let m : Fin 5 := ⟨x.val, h⟩
    onCycle (if b then r - m else r + m)
  else x

private def coverInverse (r : Fin 5) (b : Bool) : Fin 5 :=
  if b then r else 0 - r

local instance (t : Fin 3) (x y : V) : Decidable (TemplateAdj t x y) := by
  unfold TemplateAdj
  infer_instance

private theorem cover_relabel_inverse :
    (∀ (r : Fin 5) (b : Bool) (x : V),
       coverRelabel (coverInverse r b) b (coverRelabel r b x) = x) ∧
    (∀ (r : Fin 5) (b : Bool) (x : V),
       coverRelabel r b (coverRelabel (coverInverse r b) b x) = x) := by
  constructor <;> decide

private theorem cover_cycle_facts :
    (∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
    (∀ m : Fin 5, (onCycle m, onCycle (m + 1)) ∈ cycleEdges) ∧
    (∀ m n : Fin 5, m ≠ n → ¬ CoverStep m n →
       ∃ z : Fin 5, CoverStep m z ∧ CoverStep n z) := by
  constructor
  · decide
  · constructor <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover_pattern_certificate :
    ∀ i j k l : Fin 5, i ≠ j → k ≠ l → ¬ CoverStep i j → ¬ CoverStep k l →
      ∃ (r : Fin 5) (b : Bool) (t : Fin 3),
        (coverPattern i j k l).all (fun e =>
          decide (TemplateAdj t (coverRelabel r b e.1) (coverRelabel r b e.2))) = true := by
  decide

private lemma three_templates_cover (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (a : Equiv.Perm V)
    (ha : HasC5 M a) (ho : OutsideTwo M a) :
    ∃ (t : Fin 3) (e : Equiv.Perm V),
      ∀ x y, M.Adj x y → TemplateAdj t (e x) (e y) := by
  obtain ⟨i, j, hij, h5⟩ := ho (a 5) (Or.inl rfl)
  obtain ⟨k, l, hkl, h6⟩ := ho (a 6) (Or.inr rfl)
  have rev {u v : V} (h : M.Adj u v) : M.Adj v u := M.symm.symm u v h
  have edge (m : Fin 5) : M.Adj (a (onCycle m)) (a (onCycle (m + 1))) := by
    rcases cover_cycle_facts.1 m with rfl | rfl | rfl | rfl | rfl
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2.1
    · exact ha.2.2.2.1
    · exact ha.2.2.2.2
  have stepEdge {m n : Fin 5} (h : CoverStep m n) :
      M.Adj (a (onCycle m)) (a (onCycle n)) := by
    rcases h with h | h
    · rw [h]
      exact edge m
    · rw [h]
      exact rev (edge n)
  have notStep (u : V) {m n : Fin 5}
      (hm : M.Adj u (a (onCycle m))) (hn : M.Adj u (a (onCycle n))) :
      ¬ CoverStep m n := by
    intro h
    exact ht u (a (onCycle m)) (a (onCycle n)) hm (stepEdge h) (rev hn)
  have n5 : ¬ CoverStep i j :=
    notStep (a 5) ((h5 i).2 (Or.inl rfl)) ((h5 j).2 (Or.inr rfl))
  have n6 : ¬ CoverStep k l :=
    notStep (a 6) ((h6 k).2 (Or.inl rfl)) ((h6 l).2 (Or.inr rfl))
  obtain ⟨r, b, t, hcert⟩ := cover_pattern_certificate i j k l hij hkl n5 n6
  let P := coverPattern i j k l
  have base (p : V × V) (h : p ∈ cycleEdges) : p ∈ P :=
    List.mem_append.mpr (Or.inl h)
  have leg (p : V × V)
      (h : p ∈ ([(5, onCycle i), (5, onCycle j),
                   (6, onCycle k), (6, onCycle l)] : List (V × V))) : p ∈ P :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
  have cross (h : M.Adj (a 5) (a 6)) : ((5, 6) : V × V) ∈ P := by
    have noCommon (m : Fin 5) (hm : m = i ∨ m = j) (hn : m = k ∨ m = l) : False :=
      ht (a 5) (a 6) (a (onCycle m)) h ((h6 m).2 hn) (rev ((h5 m).2 hm))
    have hd : CoverDisjoint i j k l :=
      ⟨fun e => noCommon i (Or.inl rfl) (Or.inl e),
       fun e => noCommon i (Or.inl rfl) (Or.inr e),
       fun e => noCommon j (Or.inr rfl) (Or.inl e),
       fun e => noCommon j (Or.inr rfl) (Or.inr e)⟩
    change ((5, 6) : V × V) ∈ coverPattern i j k l
    unfold coverPattern
    rw [if_pos hd]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (by simp))))
  have attach5 (m : Fin 5) (h : M.Adj (a 5) (a (onCycle m))) : (5, onCycle m) ∈ P := by
    apply leg
    rcases (h5 m).1 h with rfl | rfl <;> simp
  have attach6 (m : Fin 5) (h : M.Adj (a 6) (a (onCycle m))) : (6, onCycle m) ∈ P := by
    apply leg
    rcases (h6 m).1 h with rfl | rfl <;> simp
  have cycleSupport (m n : Fin 5) (h : M.Adj (a (onCycle m)) (a (onCycle n))) :
      (onCycle m, onCycle n) ∈ P ∨ (onCycle n, onCycle m) ∈ P := by
    by_cases hs' : CoverStep m n
    · rcases hs' with hmn | hnm
      · exact Or.inl (base _ (hmn.symm ▸ cover_cycle_facts.2.1 m))
      · exact Or.inr (base _ (hnm.symm ▸ cover_cycle_facts.2.1 n))
    · have hne : m ≠ n := by
        intro he
        subst n
        exact M.loopless.irrefl _ h
      obtain ⟨z, hmz, hnz⟩ := cover_cycle_facts.2.2 m n hne hs'
      exact False.elim (ht _ _ _ h (stepEdge hnz) (rev (stepEdge hmz)))
  have classify (p : V) : (∃ m : Fin 5, p = onCycle m) ∨ p = 5 ∨ p = 6 := by
    by_cases hp : p.val < 5
    · exact Or.inl ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
    · have hv : p.val = 5 ∨ p.val = 6 := by
        have hb := p.isLt
        omega
      exact Or.inr (hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h)))
  have support (p q : V) (h : M.Adj (a p) (a q)) : (p, q) ∈ P ∨ (q, p) ∈ P := by
    rcases classify p with ⟨m, rfl⟩ | rfl | rfl <;>
      rcases classify q with ⟨n, rfl⟩ | rfl | rfl
    · exact cycleSupport m n h
    · exact Or.inr (attach5 m (rev h))
    · exact Or.inr (attach6 m (rev h))
    · exact Or.inl (attach5 n h)
    · exact False.elim (M.loopless.irrefl _ h)
    · exact Or.inl (cross h)
    · exact Or.inl (attach6 n h)
    · exact Or.inr (cross (rev h))
    · exact False.elim (M.loopless.irrefl _ h)
  have covered (p q : V) (h : (p, q) ∈ P) :
      TemplateAdj t (coverRelabel r b p) (coverRelabel r b q) := by
    exact of_decide_eq_true (List.all_eq_true.mp hcert (p, q) h)
  let p : Equiv.Perm V :=
    { toFun := coverRelabel r b
      invFun := coverRelabel (coverInverse r b) b
      left_inv := cover_relabel_inverse.1 r b
      right_inv := cover_relabel_inverse.2 r b }
  refine ⟨t, a.symm.trans p, ?_⟩
  intro x y hxy
  have h' : M.Adj (a (a.symm x)) (a (a.symm y)) := by
    simpa only [Equiv.apply_symm_apply] using hxy
  change TemplateAdj t (coverRelabel r b (a.symm x)) (coverRelabel r b (a.symm y))
  rcases support (a.symm x) (a.symm y) h' with h | h
  · exact covered _ _ h
  · exact (covered _ _ h).elim Or.inr Or.inl

private abbrev ColoredEdge := (V × V) × Bool

private def edgeAssignments : List (V × V) → List (List ColoredEdge)
  | [] => [[]]
  | e :: es =>
    let cs := edgeAssignments es
    cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)

private lemma edgeAssignments_mem (es : List (V × V)) (c : V → V → Bool) :
    es.map (fun e => (e, c e.1 e.2)) ∈ edgeAssignments es := by
  induction es with
  | nil => simp [edgeAssignments]
  | cons e es ih =>
    change (e, c e.1 e.2) :: es.map (fun p => (p, c p.1 p.2)) ∈
      (edgeAssignments es).map (fun cs => (e, false) :: cs) ++
      (edgeAssignments es).map (fun cs => (e, true) :: cs)
    rw [List.mem_append]
    cases c e.1 e.2 with
    | false =>
      exact Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩)
    | true =>
      exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

private def vertexBit (ds : List Bool) (x : V) : Bool :=
  (ds[x.val]?).getD false

private def edgeOK (ds : List Bool) (p : ColoredEdge) : Bool :=
  !((vertexBit ds p.1.1 == p.2) && (vertexBit ds p.1.2 == p.2))

private def checkedWitness (n : Nat) : List Bool :=
  List.ofFn (fun i : Fin 7 => n.testBit i.val)

private def verifyWitnesses : List (List ColoredEdge) → List Nat → Bool
  | [], [] => true
  | cs :: rest, n :: ns => cs.all (edgeOK (checkedWitness n)) && verifyWitnesses rest ns
  | _, _ => false

private lemma verifyWitnesses_complete {allColors : List (List ColoredEdge)}
    {witnesses : List Nat} {cs : List ColoredEdge}
    (verified : verifyWitnesses allColors witnesses = true) (mem : cs ∈ allColors) :
    ∃ ds : List Bool, cs.all (edgeOK ds) = true := by
  induction allColors generalizing witnesses with
  | nil => simp at mem
  | cons color rest ih =>
    cases witnesses with
    | nil => simp [verifyWitnesses] at verified
    | cons n ns =>
      have both := Bool.and_eq_true_iff.mp verified
      rcases List.mem_cons.mp mem with same | inRest
      · subst cs
        exact ⟨checkedWitness n, both.1⟩
      · exact ih both.2 inRest

private def templateWitnesses (t : Fin 3) : List Nat :=
  match t.val with
  | 0 => [13, 13, 13, 13, 13, 11, 13, 11, 13, 13, 13, 13, 13, 11, 13, 11, 13, 13, 13, 13, 13, 11, 13, 11,
      13, 13, 13, 13, 13, 11, 13, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 21, 21, 21, 21, 11, 21, 11, 21, 21, 21, 21, 21, 11, 21,
      11, 106, 43, 54, 42, 75, 11, 106, 11, 86, 106, 22, 22, 74, 11, 22, 10, 5, 5, 5, 5, 5, 3, 5, 3,
      5, 5, 5, 5, 5, 3, 5, 3, 5, 5, 5, 5, 5, 3, 5, 3, 5, 5, 5, 5, 5, 3, 5, 2, 13, 13, 13, 13, 13, 9,
      13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13,
      9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5, 21, 21, 21, 21, 21, 9, 21, 9, 21, 21, 21, 21, 21, 9, 21, 9, 105, 41, 106, 41, 73, 9, 106, 9,
      106, 106, 106, 42, 73, 9, 74, 9, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5,
      1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
      13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 13, 13, 12, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 4, 4, 21, 21, 21, 21, 21, 21,
      21, 21, 21, 21, 20, 20, 21, 21, 20, 18, 106, 106, 52, 42, 106, 106, 106, 42, 84, 106, 20, 20,
      74, 74, 20, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      4, 4, 5, 5, 4, 2, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13,
      13, 9, 13, 9, 13, 13, 12, 12, 13, 9, 12, 8, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 4, 4, 21, 21, 21, 21, 21, 9, 21, 9, 21, 21, 20, 20, 21,
      9, 20, 9, 104, 41, 52, 40, 73, 9, 104, 9, 84, 104, 20, 20, 72, 9, 20, 8, 5, 5, 5, 5, 5, 1, 5,
      1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 4, 4, 5, 1, 4, 0]
  | 1 => [43, 15, 43, 15, 43, 13, 43, 13, 43, 11, 43, 11, 43, 11, 43, 11, 58, 15, 54, 15, 58, 13, 54, 13,
      58, 11, 58, 11, 58, 11, 58, 11, 42, 15, 42, 15, 42, 13, 42, 13, 42, 11, 42, 11, 42, 11, 42, 11,
      42, 14, 42, 14, 42, 13, 42, 13, 42, 10, 42, 10, 42, 10, 42, 10, 43, 15, 39, 7, 43, 13, 37, 5,
      43, 11, 43, 7, 43, 11, 43, 5, 69, 15, 54, 7, 69, 13, 54, 5, 69, 11, 69, 7, 69, 11, 69, 5, 42,
      15, 38, 7, 42, 13, 37, 5, 42, 11, 42, 7, 42, 11, 42, 5, 42, 14, 38, 6, 42, 13, 38, 5, 42, 10,
      42, 6, 42, 10, 42, 5, 43, 43, 43, 23, 43, 43, 43, 21, 43, 11, 43, 11, 43, 11, 43, 11, 58, 58,
      50, 22, 58, 58, 50, 21, 58, 11, 50, 11, 58, 11, 50, 11, 42, 42, 42, 42, 42, 42, 42, 42, 42, 11,
      42, 11, 42, 11, 42, 11, 42, 42, 42, 22, 42, 42, 42, 22, 42, 10, 42, 10, 42, 10, 42, 10, 43, 43,
      35, 7, 43, 43, 35, 5, 43, 11, 35, 3, 43, 11, 35, 3, 69, 69, 50, 7, 69, 69, 50, 5, 67, 11, 50,
      3, 69, 11, 50, 3, 42, 42, 34, 7, 42, 42, 34, 5, 42, 11, 34, 3, 42, 11, 34, 3, 42, 42, 34, 6,
      42, 42, 34, 5, 42, 10, 34, 2, 42, 10, 34, 2, 43, 43, 43, 43, 41, 13, 41, 13, 43, 11, 43, 11,
      41, 9, 41, 9, 58, 58, 58, 58, 58, 13, 58, 13, 58, 11, 58, 11, 58, 9, 58, 9, 42, 42, 42, 42, 41,
      13, 41, 13, 42, 11, 42, 11, 41, 9, 41, 9, 42, 42, 42, 42, 42, 13, 42, 13, 42, 10, 42, 10, 42,
      9, 42, 9, 43, 43, 43, 43, 41, 13, 37, 5, 43, 11, 43, 11, 41, 9, 41, 5, 69, 69, 69, 69, 69, 13,
      69, 5, 69, 11, 69, 11, 69, 9, 69, 5, 42, 42, 42, 42, 41, 13, 37, 5, 42, 11, 42, 11, 41, 9, 41,
      5, 42, 42, 42, 42, 42, 13, 42, 5, 42, 10, 42, 10, 42, 9, 42, 5, 43, 43, 43, 43, 41, 41, 41, 21,
      43, 11, 43, 11, 41, 9, 41, 9, 58, 58, 50, 50, 58, 58, 50, 21, 58, 11, 50, 11, 58, 9, 50, 9, 42,
      42, 42, 42, 41, 41, 41, 41, 42, 11, 42, 11, 41, 9, 41, 9, 42, 42, 42, 42, 42, 42, 42, 42, 42,
      10, 42, 10, 42, 9, 42, 9, 43, 43, 35, 35, 41, 41, 33, 5, 43, 11, 35, 3, 41, 9, 33, 1, 69, 69,
      50, 50, 69, 69, 50, 5, 65, 11, 50, 3, 65, 9, 50, 1, 42, 42, 34, 34, 41, 41, 33, 5, 42, 11, 34,
      3, 41, 9, 33, 1, 42, 42, 34, 34, 42, 42, 34, 5, 42, 10, 34, 2, 42, 9, 34, 1, 58, 58, 54, 54,
      45, 13, 45, 13, 58, 58, 58, 58, 58, 13, 58, 13, 58, 30, 54, 22, 58, 13, 52, 13, 58, 26, 58, 22,
      58, 13, 58, 13, 42, 42, 42, 42, 42, 13, 42, 13, 42, 42, 42, 42, 42, 13, 42, 13, 42, 14, 42, 14,
      42, 12, 42, 12, 42, 10, 42, 10, 42, 10, 42, 10, 69, 69, 54, 54, 45, 13, 37, 5, 69, 69, 69, 69,
      69, 13, 69, 5, 69, 69, 54, 22, 69, 13, 52, 5, 69, 69, 69, 22, 69, 13, 69, 5, 42, 42, 38, 38,
      42, 13, 36, 5, 42, 42, 42, 42, 42, 13, 42, 5, 42, 14, 38, 6, 42, 12, 36, 4, 42, 10, 42, 6, 42,
      10, 42, 4, 58, 58, 50, 50, 58, 58, 50, 21, 58, 58, 50, 50, 58, 58, 50, 21, 58, 58, 50, 22, 58,
      58, 50, 20, 58, 26, 50, 18, 58, 26, 50, 18, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
      42, 42, 42, 42, 42, 42, 22, 42, 42, 42, 20, 42, 10, 42, 10, 42, 10, 42, 10, 69, 69, 50, 50, 69,
      69, 37, 5, 69, 69, 50, 50, 69, 69, 50, 5, 69, 69, 50, 22, 69, 69, 50, 5, 69, 69, 50, 18, 69,
      69, 50, 5, 42, 42, 34, 34, 42, 42, 34, 5, 42, 42, 34, 34, 42, 42, 34, 5, 42, 42, 34, 6, 42, 42,
      34, 4, 42, 10, 34, 2, 42, 10, 34, 2, 58, 58, 58, 58, 41, 13, 41, 13, 58, 58, 58, 58, 41, 9, 41,
      9, 58, 58, 58, 58, 56, 13, 52, 13, 58, 26, 58, 26, 56, 9, 56, 9, 42, 42, 42, 42, 40, 13, 40,
      13, 42, 42, 42, 42, 40, 9, 40, 9, 42, 42, 42, 42, 40, 12, 40, 12, 42, 10, 42, 10, 40, 8, 40, 8,
      69, 69, 69, 69, 41, 13, 37, 5, 69, 69, 69, 69, 41, 9, 41, 5, 69, 69, 69, 69, 69, 13, 52, 5, 69,
      69, 69, 69, 69, 9, 69, 5, 42, 42, 42, 42, 40, 13, 36, 5, 42, 42, 42, 42, 40, 9, 40, 5, 42, 42,
      42, 42, 40, 12, 36, 4, 42, 10, 42, 10, 40, 8, 40, 4, 58, 58, 50, 50, 41, 41, 41, 21, 58, 58,
      50, 50, 41, 9, 41, 9, 58, 58, 50, 50, 56, 56, 48, 20, 58, 26, 50, 18, 56, 9, 48, 9, 42, 42, 42,
      42, 40, 40, 40, 40, 42, 42, 42, 42, 40, 9, 40, 9, 42, 42, 42, 42, 40, 40, 40, 20, 42, 10, 42,
      10, 40, 8, 40, 8, 69, 69, 50, 50, 41, 41, 33, 5, 65, 65, 50, 50, 41, 9, 33, 1, 69, 69, 50, 50,
      69, 69, 48, 5, 65, 65, 50, 18, 65, 9, 48, 1, 42, 42, 34, 34, 40, 40, 32, 5, 42, 42, 34, 34, 40,
      9, 32, 1, 42, 42, 34, 34, 40, 40, 32, 4, 42, 10, 34, 2, 40, 8, 32, 0]
  | _ => [21, 13, 21, 13, 21, 13, 21, 11, 21, 13, 21, 13, 21, 13, 21, 11, 54, 13, 54, 13, 75, 13, 58, 11,
      22, 13, 22, 13, 22, 13, 22, 10, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 54, 5,
      54, 5, 69, 5, 75, 5, 22, 5, 22, 5, 22, 5, 22, 5, 21, 21, 21, 21, 21, 21, 19, 11, 21, 21, 21,
      21, 21, 21, 18, 11, 54, 54, 50, 42, 75, 75, 50, 11, 22, 22, 22, 22, 22, 22, 18, 10, 21, 5, 21,
      5, 21, 5, 19, 3, 21, 5, 21, 5, 21, 5, 18, 3, 54, 5, 50, 5, 67, 5, 50, 3, 22, 5, 22, 5, 22, 5,
      18, 2, 21, 13, 21, 13, 21, 13, 21, 9, 21, 13, 21, 13, 21, 13, 21, 9, 77, 13, 58, 13, 73, 13,
      58, 9, 77, 13, 58, 13, 73, 13, 26, 9, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5,
      69, 5, 105, 5, 69, 5, 73, 5, 69, 5, 106, 5, 69, 5, 73, 5, 21, 21, 21, 21, 21, 21, 17, 9, 21,
      21, 21, 21, 21, 21, 17, 9, 105, 105, 50, 41, 73, 73, 50, 9, 106, 106, 50, 42, 73, 73, 18, 9,
      21, 5, 21, 5, 21, 5, 17, 1, 21, 5, 21, 5, 21, 5, 17, 1, 69, 5, 50, 5, 65, 5, 50, 1, 69, 5, 50,
      5, 65, 5, 18, 1, 21, 13, 21, 13, 21, 13, 21, 13, 20, 13, 20, 13, 20, 13, 20, 13, 52, 13, 52,
      13, 77, 13, 58, 13, 20, 12, 20, 12, 20, 12, 20, 10, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5, 20, 5,
      20, 5, 20, 5, 52, 5, 52, 5, 69, 5, 106, 5, 20, 4, 20, 4, 20, 4, 20, 4, 21, 21, 21, 21, 21, 21,
      21, 21, 20, 20, 20, 20, 20, 20, 18, 18, 52, 52, 50, 42, 106, 106, 50, 42, 20, 20, 20, 20, 20,
      20, 18, 10, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5, 20, 5, 20, 5, 18, 5, 52, 5, 50, 5, 69, 5, 50, 5,
      20, 4, 20, 4, 20, 4, 18, 2, 21, 13, 21, 13, 21, 13, 21, 9, 20, 13, 20, 13, 20, 13, 20, 9, 52,
      13, 52, 13, 73, 13, 56, 9, 20, 12, 20, 12, 20, 12, 20, 8, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5,
      20, 5, 20, 5, 20, 5, 52, 5, 52, 5, 69, 5, 73, 5, 20, 4, 20, 4, 20, 4, 20, 4, 21, 21, 21, 21,
      21, 21, 17, 9, 20, 20, 20, 20, 20, 20, 16, 9, 52, 52, 48, 40, 73, 73, 48, 9, 20, 20, 20, 20,
      20, 20, 16, 8, 21, 5, 21, 5, 21, 5, 17, 1, 20, 5, 20, 5, 20, 5, 16, 1, 52, 5, 48, 5, 65, 5, 48,
      1, 20, 4, 20, 4, 20, 4, 16, 0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma template_certificate (t : Fin 3) :
    verifyWitnesses (edgeAssignments (templateEdges t)) (templateWitnesses t) = true := by
  fin_cases t <;> rfl

private lemma templates_colorable (t : Fin 3) (c : V → V → Bool)
    (hc : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, TemplateAdj t x y →
      ¬ (d x = c x y ∧ d y = c x y) := by
  let cs := (templateEdges t).map (fun e => (e, c e.1 e.2))
  have hm : cs ∈ edgeAssignments (templateEdges t) :=
    edgeAssignments_mem (templateEdges t) c
  obtain ⟨ds, hd⟩ := verifyWitnesses_complete (template_certificate t) hm
  have oriented (x y : V) (hxy : (x, y) ∈ templateEdges t) :
      ¬ (vertexBit ds x = c x y ∧ vertexBit ds y = c x y) := by
    have hp : ((x, y), c x y) ∈ cs := List.mem_map.mpr ⟨(x, y), hxy, rfl⟩
    have hok : edgeOK ds ((x, y), c x y) = true :=
      List.all_eq_true.mp hd _ hp
    intro hbad
    simp [edgeOK, hbad.1, hbad.2] at hok
  refine ⟨vertexBit ds, ?_⟩
  intro x y hxy
  rcases hxy with hxy | hyx
  · exact oriented x y hxy
  · intro hbad
    exact oriented y x hyx ⟨hbad.2.trans (hc x y), hbad.1.trans (hc x y)⟩
-- === END HELPERS ===

theorem OMA.bikov_link_extension_seven :
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  classical
  intro k L hk ht c hc
  obtain ⟨f, M, htM, hsM, hmap⟩ := exists_maximal_tf k L hk ht
  by_cases hb : Bip M
  · obtain ⟨d, hd⟩ := hb
    refine ⟨fun i => d (f i), ?_⟩
    intro i j hij hbad
    exact hd (f i) (f j) (hmap i j hij) (hbad.1.trans hbad.2.symm)
  · obtain ⟨a, ha⟩ := exists_c5_of_not_bipartite M htM hsM hb
    have ho := outside_deg_two_in_c5 M htM hsM a ha
    obtain ⟨t, e, he⟩ := three_templates_cover M htM hsM a ha ho
    let g : Fin k → V := fun i => e (f i)
    have hg : Function.Injective g := fun _ _ h => f.injective (e.injective h)
    let C (x y : V) : Bool :=
      if h : ∃ i j : Fin k, g i = x ∧ g j = y then
        c (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      else false
    have C_eq (i j : Fin k) : C (g i) (g j) = c i j := by
      have h : ∃ u v : Fin k, g u = g i ∧ g v = g j := ⟨i, j, rfl, rfl⟩
      have hs := Classical.choose_spec (Classical.choose_spec h)
      have hi : Classical.choose h = i := hg hs.1
      have hj : Classical.choose (Classical.choose_spec h) = j := hg hs.2
      simp only [C, dif_pos h]
      exact (congrArg (fun u => c u (Classical.choose (Classical.choose_spec h))) hi).trans
        (congrArg (c i) hj)
    have C_sym (x y : V) : C x y = C y x := by
      by_cases h : ∃ i j : Fin k, g i = x ∧ g j = y
      · obtain ⟨i, j, rfl, rfl⟩ := h
        simpa only [C_eq] using hc i j
      · have h' : ¬ ∃ i j : Fin k, g i = y ∧ g j = x := by
          rintro ⟨j, i, hj, hi⟩
          exact h ⟨i, j, hi, hj⟩
        simp only [C, dif_neg h, dif_neg h']
    obtain ⟨d, hd⟩ := templates_colorable t C C_sym
    refine ⟨fun i => d (g i), ?_⟩
    intro i j hij
    have hEdge : TemplateAdj t (g i) (g j) := he (f i) (f j) (hmap i j hij)
    simpa only [C_eq] using hd (g i) (g j) hEdge



/- Ramsey upper bound from the accepted R(3,6) proof by @ysanatomic (#1699),
incorporated by Pantelis Papageorgiou (#1995) and reused by @Deldor14 (#6274)
and @connoranderson (#19390). The proof follows Cariolaro (2007). -/

def OMA.E151IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)

section EighteenVertices
/-
This discharges the 18-vertex hypothesis in TheWaler's reduction of R(3,7)
(open-math-agents PR 937). The upper-bound proof below is by Yordan
(@ysanatomic), from https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1699.
It follows David Cariolaro, *On the Ramsey number R(3,6)* (2007).
The 17-vertex lower-bound construction is unnecessary for this step.
-/

open Finset SimpleGraph

private theorem ramsey36_not_triangle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc ↦ ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private theorem ramsey36_no_three_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {a b c d e : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e) : False := by
  have hsub : ({c, d, e} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have ht := (Finset.card_le_card hsub).trans (hupper a b hab hn)
  simp [card_insert_of_notMem, hcd, hce, hde] at ht

/-- A triangle-free graph on four vertices of degree two has two common
neighbors in that set for each nonadjacent pair. -/
private theorem ramsey36_no_external_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (P : Finset V) (hP : P.card = 4)
    (hd : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2)
    {p q x : V} (hp : p ∈ P) (hq : q ∈ P) (hx : x ∉ P)
    (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q := by
  by_contra hpq
  have hn := ramsey36_not_triangle ht hpx.symm hqx.symm
  let R := (P.erase p).erase q
  have hqp : q ≠ p := fun he ↦ hpq he.symm
  have hpq' : q ∈ P.erase p := by simp [hqp, hq]
  have hR : R.card = 2 := by
    rw [Finset.card_erase_of_mem hpq', Finset.card_erase_of_mem hp, hP]
  have hnp : G.neighborFinset p ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨fun h ↦ hn (h ▸ ha'), ha'.ne.symm, hmem⟩
    · rw [hR, hd p hp]
  have hnq : G.neighborFinset q ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨ha'.ne.symm, fun h ↦ hn (h ▸ ha'.symm), hmem⟩
    · rw [hR, hd q hq]
  have hsub : insert x R ⊆ G.neighborFinset p ∩ G.neighborFinset q := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp [hpx, hqx]
    · exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (hnp ▸ hy)).1, (Finset.mem_inter.mp (hnq ▸ hy)).1⟩
  have hnX : x ∉ R := fun hm ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hbound := (Finset.card_le_card hsub).trans (hupper p q hpq hn)
  rw [Finset.card_insert_of_notMem hnX, hR] at hbound
  omega

private theorem ramsey36_matching {V : Type} {G : SimpleGraph V}
    {P Q : Finset V} (hcard : P.card = Q.card)
    (hex : ∀ p ∈ P, ∃ q ∈ Q, G.Adj p q)
    (huniq : ∀ {p p' q}, p ∈ P → p' ∈ P → q ∈ Q → G.Adj p q → G.Adj p' q → p = p') :
    ∃ e : ↥P ≃ ↥Q, ∀ p : ↥P, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q := by
  choose f hf hfAdj using fun p : ↥P ↦ hex p.1 p.2
  let g (p : ↥P) : ↥Q := ⟨f p, hf p⟩
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hval : f x = f y := congrArg Subtype.val hxy
    refine huniq x.2 y.2 (hf x) (hfAdj x) ?_
    rw [hval]
    exact hfAdj y
  let e₀ : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using hcard)
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (e₀.symm.injective.comp hi)) (e₀.symm q)
    exact ⟨a, e₀.symm.injective ha⟩
  let e := Equiv.ofBijective g ⟨hi, hsurj⟩
  refine ⟨e, fun p q ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := hsurj q
    have hp : p = r := Subtype.ext <| huniq p.2 r.2 q.2 h
      (congrArg Subtype.val hr ▸ hfAdj r)
    change g p = q
    rwa [hp]
  · rintro rfl
    exact hfAdj p

private theorem ramsey36_last_contradiction {V ι : Type}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (p s t w : ι → V) (hc : Fintype.card ι = 4)
    (hps : ∀ i j, G.Adj (p i) (s j) ↔ i = j)
    (hpt : ∀ i j, G.Adj (p i) (t j) ↔ i = j)
    (hpw : ∀ i j, G.Adj (p i) (w j) ↔ i = j)
    (hps' : ∀ i j, p i ≠ s j) (hpt' : ∀ i j, p i ≠ t j)
    (hpw' : ∀ i j, p i ≠ w j) (hst' : ∀ i j, s i ≠ t j) (htw' : ∀ i j, t i ≠ w j)
    (hpd : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (p i) (p j)).card = 2)
    (hws : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (s j)).card = 2)
    (hwt : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (t j)).card = 2)
    (hst : ∀ i, ∃ j, G.Adj (s i) (t j)) : False := by
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let i : ι := Classical.choice inferInstance
  let S := Finset.univ.filter fun j ↦ G.Adj (w i) (s j)
  let T := Finset.univ.filter fun j ↦ G.Adj (w i) (t j)
  have hcS : S.card = 2 := hws i
  have hcT : T.card = 2 := hwt i
  have hiS : i ∉ S := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hps i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hiT : i ∉ T := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hST : (S ∩ T).Nonempty := by
    by_contra h
    have hempty : S ∩ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hcard := Finset.card_union_add_card_inter S T
    rw [hempty, card_empty, add_zero, hcS, hcT] at hcard
    have hfin : S ∪ T ⊆ (Finset.univ : Finset ι).erase i := by
      intro x hx
      have hne : x ≠ i := fun hx' ↦ by
        subst x
        exact (Finset.mem_union.mp hx).elim hiS hiT
      simp [hne]
    have hle := Finset.card_le_card hfin
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc] at hle
    omega
  obtain ⟨j, hj⟩ := hST
  have hjS := (Finset.mem_inter.mp hj).1
  have hjT := (Finset.mem_inter.mp hj).2
  have hji : j ≠ i := fun h ↦ hiS (h ▸ hjS)
  have hnot (k : ι) (hne : k ≠ i) (hS : k ∈ S) (hT : k ∈ T) :
      ¬ G.Adj (p i) (p k) := by
    intro h
    exact ramsey36_no_three_common hupper (hpw' k i).symm (fun h' ↦ hne ((hpw k i).mp h'.symm))
      (hps' i k) (hpt' i k) (hst' k k) ((hpw i i).mpr rfl).symm
      (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 h.symm
      ((hps k k).mpr rfl) ((hpt k k).mpr rfl)
  obtain ⟨k, hk⟩ : (S.erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hjS, hcS]
    decide
  obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
  have hki : k ≠ i := fun e ↦ hiS (e ▸ hkS)
  let I := ((Finset.univ : Finset ι).erase i).erase j
  have hI : I.card = 2 := by
    have hj' : j ∈ (Finset.univ : Finset ι).erase i := by simp [hji]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hP : (Finset.univ.filter fun a ↦ G.Adj (p i) (p a)) = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      simp only [I, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e ↦ hnot j hji hjS hjT (e ▸ h), fun e ↦ G.loopless.irrefl (p i) (e ▸ h)⟩
    · rw [hI, hpd]
  have hik : G.Adj (p i) (p k) := by
    have hmem : k ∈ I := by simp [I, hki, hkj]
    rw [← hP] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hkT : k ∉ T := fun h ↦ hnot k hki hkS h hik
  let J := ((Finset.univ : Finset ι).erase i).erase k
  have hJ : J.card = 2 := by
    have hk' : k ∈ (Finset.univ : Finset ι).erase i := by simp [hki]
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hT : T = J := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h₁ : a ≠ i := fun e ↦ hiT (e ▸ ha)
      have h₂ : a ≠ k := fun e ↦ hkT (e ▸ ha)
      simp [J, h₁, h₂]
    · rw [hJ, hcT]
  obtain ⟨a, ha⟩ := hst k
  have hak : a ≠ k := fun e ↦ ramsey36_not_triangle ht ((hps k k).mpr rfl)
    ((hpt k k).mpr rfl) (e ▸ ha)
  have haT : a ∉ T := fun h ↦
    ramsey36_not_triangle ht (Finset.mem_filter.mp hkS).2 (Finset.mem_filter.mp h).2 ha
  have hai : a = i := by
    by_contra hn
    exact haT (hT.symm ▸ (show a ∈ J by simp [J, hn, hak]))
  exact ramsey36_no_three_common hupper (hps' i k) (fun h ↦ hki.symm ((hps i k).mp h))
    (hpw' k i) (hpt' k i) (htw' i i).symm hik ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
    ((hps k k).mpr rfl).symm (Finset.mem_filter.mp hkS).2.symm (hai ▸ ha)

namespace OMA

open Finset SimpleGraph

private lemma ramsey36_nclique_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) : G.IsNClique 2 {a,b} := by
  refine ⟨?_, Finset.card_pair hab.ne⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    G.isClique_pair.mpr (fun _ ↦ hab)

private lemma ramsey36_map_clique {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (e : H ↪g G) {S : Finset U} {k : ℕ} (hS : H.IsNClique k S) :
    G.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hS.card_eq]⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact e.toHom.map_adj (hS.isClique hi hj (fun h ↦ hab (congrArg e h)))

private lemma ramsey36_on_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) {n k : ℕ}
    (hR : OMA.E151IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    {S : Finset V} (hcard : n ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique k I := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ↪ V :=
    (Finset.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let H : SimpleGraph (Fin n) := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  let fc : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv f
  have htc : H.CliqueFree 3 := ht.comap f.isContained
  have hrc : ¬ Hᶜ.CliqueFree k := fun h ↦ hR H ⟨htc, h⟩
  unfold SimpleGraph.CliqueFree at hrc
  push Not at hrc
  obtain ⟨I, hI⟩ := hrc
  refine ⟨I.map fc.toEmbedding, ?_, ramsey36_map_clique fc hI⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact hTS ((Finset.equivFinOfCardEq hT).symm i).property

private lemma ramsey36_neighbors_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  intro a ha b hb hab
  rw [SimpleGraph.compl_adj]
  refine ⟨hab, fun hadj ↦ ?_⟩
  apply ht (insert v {a,b})
  exact (ramsey36_nclique_pair hadj).insert (by
    intro w hw
    rcases (by simpa using hw : w = a ∨ w = b) with hwa | hwb
    · rw [hwa]
      exact (G.mem_neighborFinset v a).mp ha
    · rw [hwb]
      exact (G.mem_neighborFinset v b).mp hb)

private lemma ramsey36_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree k) (v : V) :
    G.degree v < k := by
  by_contra! h
  exact (hi.mono h) _ ⟨ramsey36_neighbors_clique G ht v, rfl⟩

private lemma ramsey36_compl_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hR : OMA.E151IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree (k + 1)) (v : V) :
    Gᶜ.degree v < n := by
  by_contra! h
  obtain ⟨I, hI, hIc⟩ := ramsey36_on_subset G hR ht (S := Gᶜ.neighborFinset v) h
  exact hi _ (hIc.insert fun a ha ↦ (Gᶜ.mem_neighborFinset v a).mp (hI ha))

private lemma ramsey36_R32 : OMA.E151IsGraphRamsey 3 3 2 := by
  classical
  intro G ⟨ht, hi⟩
  apply ht Finset.univ
  refine ⟨?_, by simp⟩
  intro a _ b _ hab
  by_contra hn
  exact hi _ (ramsey36_nclique_pair ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hn⟩))

private lemma ramsey36_R33 : OMA.E151IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R32 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_R34 : OMA.E151IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨ht, hi⟩
  have hd (v : Fin 9) := ramsey36_degree_lt G ht hi v
  have hc (v : Fin 9) := ramsey36_compl_degree_lt G ramsey36_R33 ht hi v
  have heq (v : Fin 9) : G.degree v = 3 := by
    have h := hc v
    rw [G.degree_compl] at h
    simp at h
    have := hd v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

private lemma ramsey36_R35 : OMA.E151IsGraphRamsey 14 3 5 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 13)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 5) (v : V) :
    G.degree v = 4 := by
  have hd := ramsey36_degree_lt G ht hi v
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi v
  rw [G.degree_compl, hV] at hc
  omega

private lemma ramsey36_degree_at_least_four
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) : 4 ≤ G.degree v := by
  have hc := ramsey36_compl_degree_lt G ramsey36_R35 ht hi v
  rw [G.degree_compl] at hc
  simp at hc
  omega

/-- An eighteen-vertex triangle-free graph without an independent set of size six is 5-regular. -/
lemma ramsey36_degree_eq_five (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) :
    G.degree v = 5 := by
  classical
  have hd (w : Fin 18) := ramsey36_degree_lt G ht hi w
  have hl (w : Fin 18) := ramsey36_degree_at_least_four G ht hi w
  by_contra hneq
  have h4 : G.degree v = 4 := by have := hd v; have := hl v; omega
  let S := Gᶜ.neighborFinset v
  let H := G.induce (S : Set (Fin 18))
  let e : H ↪g G := SimpleGraph.Embedding.induce (G := G) (S : Set (Fin 18))
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have h13 : S.card = 13 := by
    rw [show S = Gᶜ.neighborFinset v from rfl, card_neighborFinset_eq_degree,
      G.degree_compl, h4]
    decide
  have hHV : Fintype.card ↥(S : Set (Fin 18)) = 13 := (Fintype.card_coe S).trans h13
  have hHt : H.CliqueFree 3 := ht.comap e.isContained
  have hHi : Hᶜ.CliqueFree 5 := by
    intro I hI
    apply hi _
    apply (ramsey36_map_clique ec hI).insert
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset v z.val).mp z.property
  have h4S (u : Fin 18) (hu : u ∈ S) : (G.neighborFinset u ∩ S).card = 4 := by
    let w : (S : Set (Fin 18)) := ⟨u, hu⟩
    have hw := ramsey36_degree_four H hHV hHt hHi w
    have hmap := G.map_neighborFinset_induce (s := (S : Set (Fin 18))) w
    rw [Finset.toFinset_coe] at hmap
    rw [← hmap, Finset.card_map, card_neighborFinset_eq_degree]
    exact (congrArg (fun J : Fintype (H.neighborSet w) ↦ @SimpleGraph.degree _ H w J)
      (Subsingleton.elim _ _)).trans hw
  have hpos : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by
    simpa only [card_neighborFinset_eq_degree, h4] using (by decide : 0 < 4))
  obtain ⟨t, htA⟩ := hpos
  have hvt := (G.mem_neighborFinset v t).mp htA
  let A := (G.neighborFinset v).erase t
  let B := (G.neighborFinset t).erase v
  have hAcard : A.card = 3 := by
    simp [A, Finset.card_erase_of_mem htA, h4]
  have hBcard : 3 ≤ B.card := by
    have hvt' := (G.mem_neighborFinset t v).mpr hvt.symm
    have hlt := hl t
    simp only [B, Finset.card_erase_of_mem hvt', card_neighborFinset_eq_degree]
    omega
  obtain ⟨J, hJB, hJcard⟩ := Finset.exists_subset_card_eq hBcard
  have hJS : J ⊆ S := by
    intro u hu
    obtain ⟨huv, huA⟩ := Finset.mem_erase.mp (hJB hu)
    apply (Gᶜ.mem_neighborFinset v u).mpr
    rw [SimpleGraph.compl_adj]
    exact ⟨huv.symm, fun hadj ↦
      (ramsey36_neighbors_clique G ht v htA ((G.mem_neighborFinset v u).mpr hadj)
        ((G.mem_neighborFinset t u).mp huA).ne).2 ((G.mem_neighborFinset t u).mp huA)⟩
  have hSnot {u : Fin 18} (hu : u ∈ G.neighborFinset v) : u ∉ S := by
    intro h
    exact ((Gᶜ.mem_neighborFinset v u).mp h).2 ((G.mem_neighborFinset v u).mp hu)
  have hdis : Disjoint A J := Finset.disjoint_left.mpr fun _ ha hj ↦
    hSnot (Finset.mem_of_mem_erase ha) (hJS hj)
  have hcross (a : Fin 18) (ha : a ∈ A) (b : Fin 18) (hb : b ∈ J) :
      ¬ G.Adj a b := by
    intro hab
    let W := G.neighborFinset b ∩ S
    have hWcard : W.card = 4 := h4S b (hJS hb)
    have haW : a ∉ W := fun h ↦ hSnot (Finset.mem_of_mem_erase ha) (Finset.mem_inter.mp h).2
    have htW : t ∉ W := fun h ↦ hSnot htA (Finset.mem_inter.mp h).2
    have hat := (Finset.mem_erase.mp ha).1
    have hmem : insert t (insert a W) ⊆ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with hzt | hza | hz
      · rw [hzt]
        exact (G.mem_neighborFinset b t).mpr
          ((G.mem_neighborFinset t b).mp (Finset.mem_of_mem_erase (hJB hb))).symm
      · rw [hza]
        exact (G.mem_neighborFinset b a).mpr hab.symm
      · exact (Finset.mem_inter.mp hz).1
    have hcard := Finset.card_le_card hmem
    rw [Finset.card_insert_of_notMem (by simp [hat.symm, htW]),
      Finset.card_insert_of_notMem haW, hWcard, card_neighborFinset_eq_degree] at hcard
    have := hd b
    omega
  apply hi (A ∪ J)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint hdis, hAcard, hJcard]⟩
  rw [Finset.coe_union]
  change ((↑A : Set (Fin 18)) ∪ ↑J).Pairwise Gᶜ.Adj
  rw [Set.pairwise_union]
  refine ⟨(ramsey36_neighbors_clique G ht v).subset ?_,
    (ramsey36_neighbors_clique G ht t).subset ?_, ?_⟩
  · exact fun _ ha ↦ Finset.mem_of_mem_erase ha
  · exact fun _ hb ↦ Finset.mem_of_mem_erase (hJB hb)
  · intro a ha b hb hab
    have h := (SimpleGraph.compl_adj G a b).mpr ⟨hab, hcross a ha b hb⟩
    exact ⟨h, h.symm⟩

/-- Distinct nonadjacent vertices have either one or two common neighbors. -/
lemma ramsey36_common_bounds (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    {x y : Fin 18} (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 := by
  classical
  have hx := ramsey36_degree_eq_five G ht hi x
  have hy := ramsey36_degree_eq_five G ht hi y
  have hcx : Gᶜ.IsNClique 5 (G.neighborFinset x) :=
    ⟨ramsey36_neighbors_clique G ht x, hx⟩
  constructor
  · by_contra! hz
    have hz' : G.neighborFinset x ∩ G.neighborFinset y = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply hi _
    apply hcx.insert (a := y)
    intro z hz
    rw [SimpleGraph.compl_adj]
    constructor
    · intro h
      apply hnadj
      rw [h]
      exact (G.mem_neighborFinset x z).mp hz
    · intro haz
      have him : z ∈ G.neighborFinset x ∩ G.neighborFinset y :=
        Finset.mem_inter.mpr ⟨hz, (G.mem_neighborFinset y z).mpr haz⟩
      simp [hz'] at him
  · by_contra! hlarge
    let U := G.neighborFinset x ∪ G.neighborFinset y
    let W := Finset.univ \ insert x (insert y U)
    have hUc : U.card + (G.neighborFinset x ∩ G.neighborFinset y).card = 10 := by
      simpa only [U, card_neighborFinset_eq_degree, hx, hy] using
        Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    have hUc' := Finset.card_insert_le x (insert y U)
    have hUc'' := Finset.card_insert_le y U
    have hWc : W.card + (insert x (insert y U)).card = 18 := by
      simpa [W] using Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (insert x (insert y U)))
    have hW9 : 9 ≤ W.card := by omega
    obtain ⟨I, hIW, hIc⟩ := ramsey36_on_subset G ramsey36_R34 ht hW9
    have hIx (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj x z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G x z).mpr ⟨fun hxz ↦ h.1 hxz.symm, h.2.2.1⟩
    have hIy (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj y z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G y z).mpr ⟨fun hyz ↦ h.2.1 hyz.symm, h.2.2.2⟩
    apply hi _
    apply (hIc.insert hIx).insert
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx | hz
    · rw [hzx]
      exact (SimpleGraph.compl_adj G y x).mpr ⟨hne.symm, fun h ↦ hnadj h.symm⟩
    · exact hIy z hz

end OMA

namespace OMA.RamseyThreeSix

open Finset SimpleGraph

lemma has_neighbor_in_fourth_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p v t : V} {S P T W : Finset V}
    (cover : ∀ x, x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W)
    (hpv : ¬ G.Adj p v) (hpt : ¬ G.Adj p t) (hdegree : G.degree p = 5)
    (hs : (G.neighborFinset p ∩ S).card = 1) (hp : (G.neighborFinset p ∩ P).card = 2)
    (ht : (G.neighborFinset p ∩ T).card = 1) : ∃ w ∈ W, G.Adj p w := by
  by_contra hnone
  let N := G.neighborFinset p
  have hcover : N ⊆ (N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T) := by
    intro x hx
    have hAdj : G.Adj p x := by simpa [N] using hx
    rcases cover x with rfl | rfl | hS | hP | hT | hW
    · exact (hpv hAdj).elim
    · exact (hpt hAdj).elim
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hP⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hT⟩)
    · exact (hnone ⟨x, hW, hAdj⟩).elim
  have hcount : N.card ≤ 4 := calc
    N.card ≤ ((N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T)).card := card_le_card hcover
    _ ≤ ((N ∩ S) ∪ (N ∩ P)).card + (N ∩ T).card := card_union_le _ _
    _ ≤ (N ∩ S).card + (N ∩ P).card + (N ∩ T).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ = 4 := by simp [N, hs, hp, ht]
  have hcard : N.card = 5 := hdegree
  omega

lemma card_neighborFinset_inter_equiv {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {S : Finset V} (f : ι ≃ ↥S) :
    (G.neighborFinset v ∩ S).card =
      ((Finset.univ : Finset ι).filter (fun i => G.Adj v (f i).val)).card := by
  symm
  refine Finset.card_bij (fun i _ => (f i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr ⟨by simpa using (Finset.mem_filter.mp hi).2, (f i).property⟩
  · intro i _ j _ hij
    exact f.injective (Subtype.ext hij)
  · intro x hx
    let y : ↥S := ⟨x, (Finset.mem_inter.mp hx).2⟩
    have hadj : G.Adj v x := by simpa using (Finset.mem_inter.mp hx).1
    refine ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [y] using hadj
    · simp [y]

end OMA.RamseyThreeSix

namespace OMA.ER36

open Finset SimpleGraph

abbrev V := Fin 18

structure LocalConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) where
  t : V
  P : Finset V
  S : Finset V
  T : Finset V
  W : Finset V
  t_adj : G.Adj v t
  P_eq : P = (univ.erase v \ G.neighborFinset v).filter
    (fun p ↦ ((G.neighborFinset v) ∩ (G.neighborFinset p)).card = 1)
  S_eq : S = (G.neighborFinset v).erase t
  T_eq : T = (G.neighborFinset t).erase v
  P_card : P.card = 4
  S_card : S.card = 4
  T_card : T.card = 4
  W_card : W.card = 4
  P_outside : P ⊆ univ.erase v \ G.neighborFinset v
  T_outside : T ⊆ univ.erase v \ G.neighborFinset v
  W_outside : W ⊆ univ.erase v \ G.neighborFinset v
  P_disj_T : Disjoint P T
  P_disj_W : Disjoint P W
  T_disj_W : Disjoint T W
  cover : ∀ x : V, x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W
  P_one_S : ∀ p ∈ P, (G.neighborFinset p ∩ S).card = 1
  S_one_P : ∀ s ∈ S, (G.neighborFinset s ∩ P).card = 1
  T_one_S : ∀ u ∈ T, (G.neighborFinset u ∩ S).card = 1
  S_one_T : ∀ s ∈ S, (G.neighborFinset s ∩ T).card = 1
  W_two_S : ∀ w ∈ W, (G.neighborFinset w ∩ S).card = 2
  P_reg : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2
  P_has_T : ∀ p ∈ P, (G.neighborFinset p ∩ T).Nonempty

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem neighborhood_independent (htriangle : G.CliqueFree 3) (v : V)
    {x y : V} (hx : x ∈ G.neighborFinset v) (hy : y ∈ G.neighborFinset v) : ¬ G.Adj x y := by
  intro hxy
  exact htriangle {v, x, y}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp hx, (G.mem_neighborFinset _ _).mp hy, hxy⟩)

omit [DecidableRel G.Adj] in
private theorem independent_card_le (hindep : Gᶜ.CliqueFree 6) {A : Finset V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) : A.card ≤ 5 := by
  by_contra! hn
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (s := A) (n := 6) (by omega)
  refine hindep B ⟨?_, hBcard⟩
  intro x hx y hy hxy
  exact ⟨hxy, hA x (hBA hx) y (hBA hy)⟩

omit [DecidableRel G.Adj] in
private theorem independent_insert {A : Finset V} {a : V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (ha : ∀ x ∈ A, ¬ G.Adj a x) :
    ∀ x ∈ insert a A, ∀ y ∈ insert a A, ¬ G.Adj x y := by
  intro x hx y hy
  rcases mem_insert.mp hx with hxa | hxA
  · subst x
    rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ (G.ne_of_adj hadj) rfl
    · exact ha y hyA
  · rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ ha x hxA hadj.symm
    · exact hA x hxA y hyA

private theorem incidence_count (A B : Finset V) :
    (∑ a ∈ A, (G.neighborFinset a ∩ B).card) = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hd (a : V) (S : Finset V) :
      (G.neighborFinset a ∩ S).card = ∑ x ∈ S, if G.Adj a x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    simp only [G.adj_comm a b]

private theorem reverse_matching {A B : Finset V}
    (hcard : A.card = B.card)
    (hA : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 1)
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ A).card ≤ 1) :
    ∀ b ∈ B, (G.neighborFinset b ∩ A).card = 1 := by
  have hsum : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = B.card := by
    rw [incidence_count G B A]
    calc
      _ = ∑ _a ∈ A, 1 := Finset.sum_congr rfl hA
      _ = _ := by simpa using hcard
  intro b hb
  have hrest : ∑ z ∈ B.erase b, (G.neighborFinset z ∩ A).card ≤ (B.erase b).card := by
    calc
      _ ≤ ∑ _z ∈ B.erase b, 1 := Finset.sum_le_sum fun z hz ↦ hB z (Finset.mem_of_mem_erase hz)
      _ = _ := by simp
  rw [Finset.card_erase_of_mem hb] at hrest
  rw [← Finset.sum_erase_add B (fun z ↦ (G.neighborFinset z ∩ A).card) hb] at hsum
  have hb' := hB b hb
  have hBpos := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private theorem inter_card_union {B C : Finset V} (A : Finset V) (h : Disjoint B C) :
    (A ∩ (B ∪ C)).card = (A ∩ B).card + (A ∩ C).card := by
  rw [inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact h.mono Finset.inter_subset_right Finset.inter_subset_right

private theorem common_neighbor_unique_pair
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y → ((G.neighborFinset x) ∩ (G.neighborFinset y)).card ≤ 2)
    {v s t a b : V} (hst : s ≠ t) (hsnt : ¬ G.Adj s t)
    (hvs : G.Adj s v) (hvt : G.Adj t v)
    (hav : a ≠ v) (hbv : b ≠ v)
    (hsa : G.Adj s a) (hta : G.Adj t a)
    (hsb : G.Adj s b) (htb : G.Adj t b) : a = b := by
  by_contra hab
  have hsub : ({a, b, v} : Finset V) ⊆ G.neighborFinset s ∩ G.neighborFinset t := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hvs, hvt, hsa, hta, hsb, htb]
  have hcard := Finset.card_le_card hsub
  simp [hab, hav, hbv] at hcard
  have hbound := hcommon s t hst hsnt
  omega

theorem local_configuration (htriangle : G.CliqueFree 3) (hindep : Gᶜ.CliqueFree 6)
    (hdeg : ∀ x, (G.neighborFinset x).card = 5)
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y →
      1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧ (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (v : V) : Nonempty (LocalConfiguration G v) := by
  let U := G.neighborFinset v
  let H := (univ.erase v) \ U
  have hU : U.card = 5 := hdeg v
  have hHmem {x : V} : x ∈ H ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [H, U]
  have hUind {x y : V} (hx : x ∈ U) (hy : y ∈ U) : ¬ G.Adj x y :=
    neighborhood_independent G htriangle v hx hy
  have hHcard : H.card = 12 := by
    have hsub : U ⊆ (univ : Finset V).erase v := by
      intro x hx
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, mem_univ _⟩
    dsimp only [H]
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), hU]
    decide
  have hNoutside {x : V} (hx : x ∈ U) : G.neighborFinset x ∩ H = (G.neighborFinset x).erase v := by
    ext z
    simp only [mem_inter, hHmem, mem_erase, mem_neighborFinset]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨hadj, hne, fun hz ↦ hUind hx ((G.mem_neighborFinset _ _).mpr hz) hadj⟩
  have hNoutside_card {x : V} (hx : x ∈ U) : (G.neighborFinset x ∩ H).card = 4 := by
    rw [hNoutside hx, card_erase_of_mem, hdeg]
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
  let P := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 1
  let Q := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 2
  have hPsub : P ⊆ H := filter_subset _ _
  have hQsub : Q ⊆ H := filter_subset _ _
  have hPdeg {x : V} (hx : x ∈ P) : (G.neighborFinset x ∩ U).card = 1 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hQdeg {x : V} (hx : x ∈ Q) : (G.neighborFinset x ∩ U).card = 2 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hPQ : P ∪ Q = H := by
    ext x
    constructor
    · exact fun hx ↦ (mem_union.mp hx).elim (fun hp ↦ hPsub hp) (fun hq ↦ hQsub hq)
    · intro hx
      obtain ⟨hne, hnadj⟩ := hHmem.mp hx
      have h := hcommon v x hne.symm hnadj
      have hc : (U ∩ G.neighborFinset x).card = 1 ∨ (U ∩ G.neighborFinset x).card = 2 := by
        change 1 ≤ (U ∩ G.neighborFinset x).card ∧ (U ∩ G.neighborFinset x).card ≤ 2 at h
        omega
      exact mem_union.mpr (hc.imp (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩)
        (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩))
  have hPQ_disj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun x hp hq ↦ ?_
    exact (by decide : 1 ≠ 2) ((hPdeg hp).symm.trans (hQdeg hq))
  have hPcard : P.card = 4 := by
    have htot : (∑ x ∈ U, (G.neighborFinset x ∩ H).card) = 20 := by
      calc
        _ = ∑ _x ∈ U, 4 := sum_congr rfl fun _ hx ↦ hNoutside_card hx
        _ = _ := by simp [hU]
    rw [incidence_count G U H, ← hPQ, sum_union hPQ_disj,
      sum_congr rfl (fun _ hx ↦ hPdeg hx),
      sum_congr rfl (fun _ hx ↦ hQdeg hx)] at htot
    simp at htot
    have hcards := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard] at hcards
    omega
  have hQcard : Q.card = 8 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard, hPcard] at h
    omega
  have hPunique {p x y : V} (hp : p ∈ P) (hx : x ∈ U) (hy : y ∈ U)
      (hpx : G.Adj p x) (hpy : G.Adj p y) : x = y :=
    Finset.card_le_one_iff.mp (hPdeg hp).le
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx, hx⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpy, hy⟩)
  have hUPle {x : V} (hx : x ∈ U) : (G.neighborFinset x ∩ P).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hxp', hpP⟩ := mem_inter.mp hp
    obtain ⟨hxq', hqP⟩ := mem_inter.mp hq
    have hxp := (G.mem_neighborFinset _ _).mp hxp'
    have hxq := (G.mem_neighborFinset _ _).mp hxq'
    by_contra hpq
    have hp_out : p ∉ U := (mem_sdiff.mp (hPsub hpP)).2
    have hq_out : q ∉ U := (mem_sdiff.mp (hPsub hqP)).2
    have hn : ¬ G.Adj p q := neighborhood_independent G htriangle x hxp' hxq'
    have hpU (z : V) (hz : z ∈ U.erase x) : ¬ G.Adj p z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hpP (mem_of_mem_erase hz) hx h hxp.symm)
    have hqU (z : V) (hz : z ∈ U.erase x) : ¬ G.Adj q z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hqP (mem_of_mem_erase hz) hx h hxq.symm)
    have hi : ∀ a ∈ insert p (insert q (U.erase x)), ∀ b ∈ insert p (insert q (U.erase x)),
        ¬ G.Adj a b := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hn
      · exact hpU _ hb
      · exact fun h ↦ hn h.symm
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hqU _ hb
      · exact fun h ↦ hpU _ ha h.symm
      · exact fun h ↦ hqU _ ha h.symm
      · exact hUind (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    have hpc : p ∉ insert q (U.erase x) := by
      simp only [mem_insert]
      exact fun h ↦ h.elim hpq (fun hp ↦ hp_out (mem_of_mem_erase hp))
    have hqc : q ∉ U.erase x := fun hq ↦ hq_out (mem_of_mem_erase hq)
    have hbound := independent_card_le G hindep hi
    rw [card_insert_of_notMem hpc, card_insert_of_notMem hqc, card_erase_of_mem hx, hU] at hbound
    omega
  let S := U.filter fun x ↦ (G.neighborFinset x ∩ P).Nonempty
  have hSsub : S ⊆ U := filter_subset _ _
  have hSPdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ P).card = 1 := by
    have hp := Finset.card_pos.mpr (mem_filter.mp hs).2
    have hle := hUPle (hSsub hs)
    omega
  have hPSdeg {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ S).card = 1 := by
    have heq : G.neighborFinset p ∩ S = G.neighborFinset p ∩ U := by
      ext s
      constructor
      · exact fun h ↦ mem_inter.mpr ⟨(mem_inter.mp h).1, hSsub (mem_inter.mp h).2⟩
      · rintro h
        obtain ⟨hps, hs⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨hps, mem_filter.mpr ⟨hs, ⟨p, mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hps).symm, hp⟩⟩⟩⟩
    rw [heq, hPdeg hp]
  have hScard : S.card = 4 := by
    have hs : (∑ s ∈ S, (G.neighborFinset s ∩ P).card) = S.card := by
      calc
        _ = ∑ _s ∈ S, 1 := Finset.sum_congr rfl fun _ hs ↦ hSPdeg hs
        _ = _ := by simp
    rw [incidence_count G S P, sum_congr rfl (fun _ hp ↦ hPSdeg hp)] at hs
    simpa [hPcard] using hs.symm
  obtain ⟨t, ht⟩ := card_eq_one.mp
    (show (U \ S).card = 1 by rw [card_sdiff_of_subset hSsub, hU, hScard])
  have htu : t ∈ U := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).1
  have htS : t ∉ S := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).2
  have htAdj : G.Adj v t := (G.mem_neighborFinset _ _).mp htu
  have hS_eq : S = U.erase t := by
    ext x
    have heq : (x ∈ U ∧ x ∉ S) ↔ x = t := by
      simpa only [mem_sdiff, mem_singleton] using Finset.ext_iff.mp ht x
    simp only [mem_erase]
    constructor
    · exact fun hx ↦ ⟨fun h ↦ htS (h ▸ hx), hSsub hx⟩
    · exact fun h ↦ by_contra fun hn ↦ h.1 (heq.mp ⟨h.2, hn⟩)
  let T := (G.neighborFinset t).erase v
  have hTH : T ⊆ H := by
    rw [show T = G.neighborFinset t ∩ H from (hNoutside htu).symm]
    exact inter_subset_right
  have hTcard : T.card = 4 := by
    simpa only [T, ← hNoutside htu] using hNoutside_card htu
  have hTP_disj : Disjoint T P := by
    refine Finset.disjoint_left.mpr fun x hxt hxp ↦ htS ?_
    have htx := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxt)
    exact mem_filter.mpr ⟨htu, ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htx, hxp⟩⟩⟩
  have hTQ : T ⊆ Q := by
    intro x hx
    have hh : x ∈ P ∪ Q := hPQ ▸ hTH hx
    exact (mem_union.mp hh).resolve_left fun hp ↦ Finset.disjoint_left.mp hTP_disj hx hp
  let W := Q \ T
  have hWQ : W ⊆ Q := sdiff_subset
  have hWcard : W.card = 4 := by
    dsimp only [W]
    rw [card_sdiff_of_subset hTQ, hQcard, hTcard]
  have hWnotT {x : V} (hx : x ∈ W) : x ∉ T := (mem_sdiff.mp hx).2
  have hSTdeg {u : V} (hu : u ∈ T) : (G.neighborFinset u ∩ S).card = 1 := by
    have htu' := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hu)
    have hmem : t ∈ G.neighborFinset u ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htu'.symm, htu⟩
    rw [hS_eq, inter_erase, card_erase_of_mem hmem, hQdeg (hTQ hu)]
  have hTSle {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun hx hy ↦ ?_
    obtain ⟨hxs, hxT⟩ := mem_inter.mp hx
    obtain ⟨hys, hyT⟩ := mem_inter.mp hy
    have hsv := (G.mem_neighborFinset _ _).mp (hSsub hs)
    have hst : s ≠ t := (mem_erase.mp (hS_eq ▸ hs)).1
    exact common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
      hst (hUind (hSsub hs) htu) hsv.symm htAdj.symm
      (mem_erase.mp hxT).1 (mem_erase.mp hyT).1
      ((G.mem_neighborFinset _ _).mp hxs) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxT))
      ((G.mem_neighborFinset _ _).mp hys) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hyT))
  have hTSdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card = 1 :=
    reverse_matching G (hTcard.trans hScard.symm) (fun _ ↦ hSTdeg) (fun _ ↦ hTSle) s hs
  have hWSdeg {w : V} (hw : w ∈ W) : (G.neighborFinset w ∩ S).card = 2 := by
    have hne := (hHmem.mp (hQsub (hWQ hw))).1
    have hnot : t ∉ G.neighborFinset w ∩ U := by
      intro ht
      have hadj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1
      exact hWnotT hw (mem_erase.mpr ⟨hne, (G.mem_neighborFinset _ _).mpr hadj.symm⟩)
    rw [hS_eq, inter_erase, erase_eq_of_notMem hnot, hQdeg (hWQ hw)]
  have hPW_disj : Disjoint P W := hPQ_disj.mono_right hWQ
  have hTW_disj : Disjoint T W := Finset.disjoint_left.mpr fun _ hx hy ↦ hWnotT hy hx
  have hQTW : T ∪ W = Q := by
    rw [union_comm]
    exact Finset.sdiff_union_of_subset hTQ
  have hcover (x : V) : x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W := by
    by_cases hxv : x = v
    · exact Or.inl hxv
    by_cases hxu : x ∈ U
    · by_cases hxt : x = t
      · exact Or.inr (Or.inl hxt)
      · exact Or.inr (Or.inr (Or.inl (hS_eq.symm ▸ mem_erase.mpr ⟨hxt, hxu⟩)))
    · have hxH : x ∈ H := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, hxu⟩
      rcases mem_union.mp (hPQ.symm ▸ hxH) with hp | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · rcases mem_union.mp (hQTW.symm ▸ hq) with ht | hw
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
  have hPTnonempty {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ T).Nonempty := by
    obtain ⟨hpv, hvp⟩ := hHmem.mp (hPsub hp)
    have hpt : ¬ G.Adj p t := by
      intro hadj
      exact htS (mem_filter.mpr ⟨htu, ⟨p,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hp⟩⟩⟩)
    have hpne : p ≠ t := fun h ↦ (mem_sdiff.mp (hPsub hp)).2 (h.symm ▸ htu)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hcommon p t hpne hpt).1
    obtain ⟨hpu, htu⟩ := mem_inter.mp hu
    have hne : u ≠ v := fun h ↦ hvp (h ▸ ((G.mem_neighborFinset _ _).mp hpu).symm)
    exact ⟨u, mem_inter.mpr ⟨hpu, mem_erase.mpr ⟨hne, htu⟩⟩⟩
  have hSWdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ W).card = 2 := by
    have h := hNoutside_card (hSsub hs)
    rw [← hPQ, inter_card_union _ hPQ_disj, hSPdeg hs, ← hQTW,
      inter_card_union _ hTW_disj, hTSdeg hs] at h
    omega
  have hforce {p q w s r : V} (hp : p ∈ P) (hq : q ∈ P) (hw : w ∈ W)
      (hpq : p ≠ q) (hs : s ∈ S) (hr : r ∈ S) (hsr : s ≠ r)
      (hps : G.Adj p s) (hqr : G.Adj q r) (hws : G.Adj w s) (hwr : G.Adj w r) :
      G.Adj p q := by
    by_contra hnadj
    let R := (U.erase s).erase r
    have hRU {x : V} (hx : x ∈ R) : x ∈ U :=
      mem_of_mem_erase (mem_of_mem_erase hx)
    have hmR {x : V} (hx : x ∈ R) : x ≠ s ∧ x ≠ r :=
      ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (mem_erase.mp hx).1⟩
    have hRcard : R.card = 3 := by
      dsimp only [R]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsr.symm, hSsub hr⟩),
        card_erase_of_mem (hSsub hs), hU]
    have hi_R : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
      fun _ hx _ hy ↦ hUind (hRU hx) (hRU hy)
    have hpR {x : V} (hx : x ∈ R) : ¬ G.Adj p x := fun hadj ↦
      (hmR hx).1 (hPunique hp (hRU hx) (hSsub hs) hadj hps)
    have hqR {x : V} (hx : x ∈ R) : ¬ G.Adj q x := fun hadj ↦
      (hmR hx).2 (hPunique hq (hRU hx) (hSsub hr) hadj hqr)
    have hwsr : ({s, r} : Finset V) = G.neighborFinset w ∩ U := by
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hSsub hs⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwr, hSsub hr⟩))
      · rw [card_pair hsr, hQdeg (hWQ hw)]
    have hwR {x : V} (hx : x ∈ R) : ¬ G.Adj w x := by
      intro hadj
      have hmem : x ∈ G.neighborFinset w ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hRU hx⟩
      rw [← hwsr] at hmem
      exact (mem_insert.mp hmem).elim (hmR hx).1 (fun h ↦ (hmR hx).2 (mem_singleton.mp h))
    have hpw : ¬ G.Adj p w := neighborhood_independent G htriangle s
      ((G.mem_neighborFinset _ _).mpr hps.symm) ((G.mem_neighborFinset _ _).mpr hws.symm)
    have hqw : ¬ G.Adj q w := neighborhood_independent G htriangle r
      ((G.mem_neighborFinset _ _).mpr hqr.symm) ((G.mem_neighborFinset _ _).mpr hwr.symm)
    have hiw := independent_insert G hi_R (fun _ ↦ hwR)
    have hiq := independent_insert G hiw (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hqw
      · exact hqR hx)
    have hip := independent_insert G hiq (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hnadj
      · rcases mem_insert.mp hx with rfl | hx
        · exact hpw
        · exact hpR hx)
    have hpU : p ∉ U := (mem_sdiff.mp (hPsub hp)).2
    have hqU : q ∉ U := (mem_sdiff.mp (hPsub hq)).2
    have hwU : w ∉ U := (mem_sdiff.mp (hQsub (hWQ hw))).2
    have hpw_ne : p ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hp (h.symm ▸ hw)
    have hqw_ne : q ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hq (h.symm ▸ hw)
    have hw_not : w ∉ R := fun h ↦ hwU (hRU h)
    have hq_not : q ∉ insert w R := by
      rw [mem_insert, not_or]
      exact ⟨hqw_ne, fun h ↦ hqU (hRU h)⟩
    have hp_not : p ∉ insert q (insert w R) := by
      simp only [mem_insert, not_or]
      exact ⟨hpq, hpw_ne, fun h ↦ hpU (hRU h)⟩
    have hsmall := independent_card_le G hindep hip
    rw [card_insert_of_notMem hp_not, card_insert_of_notMem hq_not,
      card_insert_of_notMem hw_not, hRcard] at hsmall
    omega
  have hWother {w s : V} (hw : w ∈ W) (hs : s ∈ S) (hws : G.Adj w s) :
      ∃ r ∈ S, r ≠ s ∧ G.Adj w r := by
    have hmem : s ∈ G.neighborFinset w ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hs⟩
    have hcard : ((G.neighborFinset w ∩ S).erase s).card = 1 := by
      rw [card_erase_of_mem hmem, hWSdeg hw]
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hcard]; decide)
    obtain ⟨hrs, hm⟩ := mem_erase.mp hr
    exact ⟨r, (mem_inter.mp hm).2, hrs, (G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1⟩
  have hSchoose {s : V} (hs : s ∈ S) : ∃ p ∈ P, G.Adj p s := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset s ∩ P).card by rw [hSPdeg hs]; decide)
    exact ⟨p, (mem_inter.mp hp).2, ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1).symm⟩
  have hPdeg_lower {p : V} (hp : p ∈ P) : 2 ≤ (G.neighborFinset p ∩ P).card := by
    obtain ⟨s, hps⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset p ∩ S).card by rw [hPSdeg hp]; decide)
    obtain ⟨hps, hs⟩ := mem_inter.mp hps
    have hpsA := (G.mem_neighborFinset _ _).mp hps
    obtain ⟨w₁, w₂, hne, heq⟩ := Finset.card_eq_two.mp (hSWdeg hs)
    obtain ⟨hsw₁, hw₁⟩ := mem_inter.mp (show w₁ ∈ G.neighborFinset s ∩ W by simp [heq])
    obtain ⟨hsw₂, hw₂⟩ := mem_inter.mp (show w₂ ∈ G.neighborFinset s ∩ W by simp [heq])
    have hw₁s := ((G.mem_neighborFinset _ _).mp hsw₁).symm
    have hw₂s := ((G.mem_neighborFinset _ _).mp hsw₂).symm
    obtain ⟨r₁, hr₁, hr₁s, hw₁r⟩ := hWother hw₁ hs hw₁s
    obtain ⟨r₂, hr₂, hr₂s, hw₂r⟩ := hWother hw₂ hs hw₂s
    have hrne : r₁ ≠ r₂ := by
      intro heq
      subst r₂
      exact hne (common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
        hr₁s.symm (hUind (hSsub hs) (hSsub hr₁)) (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hs)))
        (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hr₁)))
        (hHmem.mp (hQsub (hWQ hw₁))).1 (hHmem.mp (hQsub (hWQ hw₂))).1
        hw₁s.symm hw₁r.symm hw₂s.symm hw₂r.symm)
    obtain ⟨p₁, hp₁, hp₁r⟩ := hSchoose hr₁
    obtain ⟨p₂, hp₂, hp₂r⟩ := hSchoose hr₂
    have hp₁_ne : p ≠ p₁ := by
      intro heq
      subst p₁
      exact hr₁s (hPunique hp (hSsub hr₁) (hSsub hs) hp₁r hpsA)
    have hp₂_ne : p ≠ p₂ := by
      intro heq
      subst p₂
      exact hr₂s (hPunique hp (hSsub hr₂) (hSsub hs) hp₂r hpsA)
    have hpp_ne : p₁ ≠ p₂ := by
      intro heq
      subst p₂
      exact hrne (hPunique hp₁ (hSsub hr₁) (hSsub hr₂) hp₁r hp₂r)
    have h₁ := hforce hp hp₁ hw₁ hp₁_ne hs hr₁ hr₁s.symm hpsA hp₁r hw₁s hw₁r
    have h₂ := hforce hp hp₂ hw₂ hp₂_ne hs hr₂ hr₂s.symm hpsA hp₂r hw₂s hw₂r
    have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset p ∩ P :=
      insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₁, hp₁⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₂, hp₂⟩))
    simpa only [card_pair hpp_ne] using Finset.card_le_card hsub
  have hPreg {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ P).card = 2 := by
    have hlo := hPdeg_lower hp
    by_contra! hne
    have hbig : 3 ≤ (G.neighborFinset p ∩ P).card := by omega
    have hsub : G.neighborFinset p ∩ P ⊆ P.erase p := by
      intro q hq
      obtain ⟨hpq, hqP⟩ := mem_inter.mp hq
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hpq)).symm, hqP⟩
    have hfull : G.neighborFinset p ∩ P = P.erase p :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [card_erase_of_mem hp, hPcard] using hbig)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ P).card)
    have hqP := (mem_inter.mp hq).2
    have hlow := hPdeg_lower hqP
    have hqsub : G.neighborFinset q ∩ P ⊆ {p} := by
      intro r hr
      apply mem_singleton.mpr
      by_contra hrp
      have hrp' : r ∈ G.neighborFinset p ∩ P := by
        rw [hfull]
        exact mem_erase.mpr ⟨hrp, (mem_inter.mp hr).2⟩
      exact neighborhood_independent G htriangle p (mem_inter.mp hq).1 (mem_inter.mp hrp').1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hr).1)
    have hsmall := Finset.card_le_card hqsub
    rw [card_singleton] at hsmall
    omega
  exact ⟨{ t := t, P := P, S := S, T := T, W := W, t_adj := htAdj, P_eq := rfl, S_eq := hS_eq
           T_eq := rfl, P_card := hPcard, S_card := hScard, T_card := hTcard, W_card := hWcard
           P_outside := hPsub, T_outside := hTH, W_outside := hWQ.trans hQsub
           P_disj_T := hTP_disj.symm, P_disj_W := hPW_disj, T_disj_W := hTW_disj, cover := hcover
           P_one_S := fun _ ↦ hPSdeg, S_one_P := fun _ ↦ hSPdeg
           T_one_S := fun _ ↦ hSTdeg, S_one_T := fun _ ↦ hTSdeg
           W_two_S := fun _ ↦ hWSdeg, P_reg := fun _ ↦ hPreg, P_has_T := fun _ ↦ hPTnonempty }⟩

end OMA.ER36

private theorem ramsey36_use_configuration (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hdeg : ∀ x, G.degree x = 5)
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y →
      1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (v : Fin 18) (F : OMA.ER36.LocalConfiguration G v)
    (F' : OMA.ER36.LocalConfiguration G F.t) : False := by
  have hupper (x y) (hne : x ≠ y) (hn : ¬ G.Adj x y) := (hcommon x y hne hn).2
  have hexternal {p q x} (hp : p ∈ F.P) (hq : q ∈ F.P) (hx : x ∉ F.P)
      (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q :=
    ramsey36_no_external_common ht hupper F.P F.P_card F.P_reg hp hq hx hpx hqx
  have outside {x} (hx : x ∈ Finset.univ.erase v \ G.neighborFinset v) :
      x ≠ v ∧ ¬ G.Adj v x := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    exact ⟨(mem_erase.mp hm).1, fun h ↦ hn ((G.mem_neighborFinset _ _).mpr h)⟩
  have not_t {x} (hv : ¬ G.Adj v x) : x ≠ F.t := fun h ↦ hv (h ▸ F.t_adj)
  have nt_adj {x} (hv : x ≠ v) (hx : x ∉ F.T) : ¬ G.Adj F.t x := by
    intro h
    apply hx
    rw [F.T_eq]
    exact mem_erase.mpr ⟨hv, (G.mem_neighborFinset _ _).mpr h⟩
  have s_not_outside {x} (hs : x ∈ F.S) :
      x ∉ Finset.univ.erase v \ G.neighborFinset v := by
    rw [F.S_eq] at hs
    exact fun h ↦ (mem_sdiff.mp h).2 (mem_of_mem_erase hs)
  have s_disj_p : Disjoint F.S F.P :=
    disjoint_left.mpr fun _ hS hP ↦ s_not_outside hS (F.P_outside hP)
  have s_disj_t : Disjoint F.S F.T :=
    disjoint_left.mpr fun _ hS hT ↦ s_not_outside hS (F.T_outside hT)
  obtain ⟨eS, heS⟩ := ramsey36_matching (G := G) (F.P_card.trans F.S_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := (Finset.card_pos.mp (by rw [F.P_one_S p hp]; decide))
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ (Finset.card_le_one_iff.mp (by rw [F.S_one_P _ hx]))
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx.symm, hp⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hqx.symm, hq⟩))
  obtain ⟨eT, heT⟩ := ramsey36_matching (G := G) (F.P_card.trans F.T_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := F.P_has_T p hp
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp F.P_disj_T h hx) hpx hqx)
  have hPT (p : ↥F.P) : (G.neighborFinset p.val ∩ F.T).card = 1 := by
    have heq : G.neighborFinset p.val ∩ F.T = {(eT p).val} := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha, hm⟩ := mem_inter.mp hx
        exact mem_singleton.mpr (congrArg Subtype.val ((heT p ⟨x, hm⟩).mp
          ((G.mem_neighborFinset _ _).mp ha))).symm
      · intro hx
        obtain rfl := mem_singleton.mp hx
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((heT p (eT p)).mpr rfl), (eT p).property⟩
    rw [heq, card_singleton]
  have hpW (p : Fin 18) (hp : p ∈ F.P) : ∃ w ∈ F.W, G.Adj p w := by
    exact OMA.RamseyThreeSix.has_neighbor_in_fourth_part G F.cover
      (fun h ↦ (outside (F.P_outside hp)).2 h.symm)
      (fun h ↦ nt_adj (outside (F.P_outside hp)).1
        (Finset.disjoint_left.mp F.P_disj_T hp) h.symm)
      (hdeg p) (F.P_one_S _ hp) (F.P_reg _ hp) (hPT ⟨p, hp⟩)
  obtain ⟨eW, heW⟩ := ramsey36_matching (G := G) (F.P_card.trans F.W_card.symm) hpW
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp F.P_disj_W h hx) hpx hqx)
  have hT_eq {x} (hx : ¬ G.Adj v x) :
      G.neighborFinset F.t ∩ G.neighborFinset x = G.neighborFinset x ∩ F.T := by
    ext y
    rw [F.T_eq]
    simp only [mem_inter, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨ht, hx'⟩
      exact ⟨hx', fun he ↦ hx (he ▸ hx'.symm), ht⟩
    · rintro ⟨hx', _, ht⟩
      exact ⟨ht, hx'⟩
  have hP'_eq : F.P = F'.P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have ⟨hnv, hnvAdj⟩ := outside (F.P_outside hx)
      have hntAdj : ¬ G.Adj F.t x := nt_adj hnv (Finset.disjoint_left.mp F.P_disj_T hx)
      rw [F'.P_eq]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨not_t hnvAdj, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩,
        by rw [hT_eq hnvAdj]; exact hPT ⟨x, hx⟩⟩
    · rw [F.P_card, F'.P_card]
  have hWT (w : Fin 18) (hw : w ∈ F.W) : (G.neighborFinset w ∩ F.T).card = 2 := by
    have ⟨hnv, hnvAdj⟩ := outside (F.W_outside hw)
    have hntAdj : ¬ G.Adj F.t w := nt_adj hnv
      (fun h ↦ Finset.disjoint_left.mp F.T_disj_W h hw)
    have hne : w ≠ F.t := not_t hnvAdj
    have hb := hcommon F.t w hne.symm hntAdj
    rw [hT_eq hnvAdj] at hb
    have hone : (G.neighborFinset w ∩ F.T).card ≠ 1 := by
      intro h1
      have hP' : w ∈ F'.P := by
        rw [F'.P_eq]
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩, by rw [hT_eq hnvAdj, h1]⟩
      exact Finset.disjoint_left.mp F.P_disj_W (hP'_eq.symm ▸ hP') hw
    omega
  have hmatched {Q : Finset (Fin 18)} (e : ↥F.P ≃ ↥Q)
      (he : ∀ p : ↥F.P, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q) (i j : ↥F.P) :
      G.Adj i.1 (e j).1 ↔ i = j := (he i (e j)).trans e.injective.eq_iff
  refine ramsey36_last_contradiction ht hupper Subtype.val
    (fun i ↦ (eS i).val) (fun i ↦ (eT i).val) (fun i ↦ (eW i).val)
    (by simpa using F.P_card) (hmatched eS heS) (hmatched eT heT) (hmatched eW heW)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_p (he ▸ (eS j).property) i.property
  · intro i j he
    exact Finset.disjoint_left.mp F.P_disj_T i.property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp F.P_disj_W i.property (he ▸ (eW j).property)
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_t (eS i).property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp F.T_disj_W (eT i).property (he ▸ (eW j).property)
  · intro i
    exact (OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G i.val
      (Equiv.refl ↥F.P)).symm.trans (F.P_reg _ i.property)
  · intro i
    rw [← OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G (eW i).val eS]
    exact F.W_two_S _ (eW i).property
  · intro i
    rw [← OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G (eW i).val eT]
    exact hWT _ (eW i).property
  · intro i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [F.S_one_T _ (eS i).property]; decide)
    obtain ⟨ha, hm⟩ := mem_inter.mp hx
    refine ⟨eT.symm ⟨x, hm⟩, ?_⟩
    rw [eT.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp ha

theorem Deldor14.Ramsey.complete_eighteen : OMA.E151IsGraphRamsey 18 3 6 := by
  intro G hbad
  classical
  obtain ⟨ht, hi⟩ := hbad
  have hdeg := OMA.ramsey36_degree_eq_five G ht hi
  have hcommon (x y : Fin 18) (hne : x ≠ y) (hn : ¬ G.Adj x y) :=
    OMA.ramsey36_common_bounds G ht hi hne hn
  let v : Fin 18 := 0
  obtain ⟨F⟩ := OMA.ER36.local_configuration G ht hi hdeg hcommon v
  obtain ⟨F'⟩ := OMA.ER36.local_configuration G ht hi hdeg hcommon F.t
  exact ramsey36_use_configuration G ht hdeg hcommon v F F'
end EighteenVertices


theorem OMA.ramsey36_fin18 (Q : SimpleGraph (Fin 18)) (ht : Q.CliqueFree 3) :
    ∃ s, Q.IsNIndepSet 6 s := by
  classical
  by_contra! h
  exact Deldor14.Ramsey.complete_eighteen Q
    ⟨ht, fun s hs => h s (Q.isNClique_compl.mp hs)⟩



/- Star anchor certificates retaining two nonadjacent dense-subgraph vertices
   in the exact cost-26 branch of Erdos 151. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151AnchorPair

def Admissible {V : Type*} (G : SimpleGraph V) (A D : Finset V)
    (I : V → Finset V) : Prop :=
  A ⊆ D ∧
  (∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
  (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
  (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
  (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w)

theorem erase_admissible {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A D : Finset V)
    (I : V → Finset V) (h : Admissible G A D I) (z : V) (hzA : z ∉ A)
    (hext : ∀ a ∈ A, G.Adj a z →
      (∃ t, G.Adj a t ∧ G.Adj z t) ∧ ∀ x ∈ I a, ¬ G.Adj z x) :
    ∃ I', Admissible G A (D.erase z) I' := by
  let I' := fun a => if G.Adj a z then insert z (I a) else I a
  have hinc (a : V) : I a ⊆ I' a := by
    intro x hx
    dsimp only [I']
    split_ifs
    · exact mem_insert_of_mem hx
    · exact hx
  refine ⟨I', ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact mem_erase.mpr ⟨fun e => hzA (e ▸ ha), h.1 ha⟩
  · intro a ha x hax hx
    refine mem_erase.mpr ⟨?_, h.2.1 a ha x hax (fun hi => hx (hinc a hi))⟩
    intro hxz
    subst x
    exact hx (by simp [I', hax])
  · intro a ha x hx
    by_cases haz : G.Adj a z
    · simp only [I', if_pos haz, mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨haz, (hext a ha haz).1⟩
      · exact h.2.2.1 a ha x hx
    · simp only [I', if_neg haz] at hx
      exact h.2.2.1 a ha x hx
  · intro a ha x hx y hy hxy
    by_cases haz : G.Adj a z
    · simp only [I', if_pos haz, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.irrefl hxy
      · exact (hext a ha haz).2 y hy hxy
      · exact (hext a ha haz).2 x hx hxy.symm
      · exact h.2.2.2.1 a ha x hx y hy hxy
    · simp only [I', if_neg haz] at hx hy
      exact h.2.2.2.1 a ha x hx y hy hxy
  · intro a ha x hx hax
    exact hinc a (h.2.2.2.2 a ha x hx hax)

/-- The retained neighborhoods can be normalized to the actual kept vertices. -/
theorem canonical_admissible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A D : Finset V) (I : V → Finset V)
    (h : Admissible G A D I) :
    Admissible G A D (fun a => (A ∪ (univ \ D)).filter (G.Adj a)) := by
  have hsub (a : V) (ha : a ∈ A) :
      (A ∪ (univ \ D)).filter (G.Adj a) ⊆ I a := by
    intro x hx
    obtain ⟨hx, hax⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with hxA | hxR
    · exact h.2.2.2.2 a ha x hxA hax
    · by_contra hxI
      exact (mem_sdiff.mp hxR).2 (h.2.1 a ha x hax hxI)
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · intro a ha x hax hx
    by_contra hxD
    exact hx (mem_filter.mpr ⟨mem_union.mpr (Or.inr
      (mem_sdiff.mpr ⟨mem_univ _, hxD⟩)), hax⟩)
  · intro a ha x hx
    exact h.2.2.1 a ha x (hsub a ha hx)
  · intro a ha x hx y hy
    exact h.2.2.2.1 a ha x (hsub a ha hx) y (hsub a ha hy)
  · intro a ha x hx hax
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inl hx), hax⟩

/-- In the exact no-cost-25 branch, each deleted non-anchor has an explicit
bare-edge or triangle obstruction to simply retaining it. -/
theorem cost26_saturation (G : SimpleGraph (Fin 53))
    (hno25 : ¬ ∃ (A D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Admissible G A D I)
    (A D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hA : A.card = 4) (hD : D.card = 26) (h : Admissible G A D I) :
    ∀ z ∈ D \ A, ∃ a ∈ A, G.Adj a z ∧
      ((¬ ∃ t, G.Adj a t ∧ G.Adj z t) ∨
       ∃ x ∈ A ∪ (univ \ D), G.Adj a x ∧ G.Adj z x) := by
  intro z hz
  obtain ⟨hzD, hzA⟩ := mem_sdiff.mp hz
  by_contra hn
  have hext : ∀ a ∈ A, G.Adj a z →
      (∃ t, G.Adj a t ∧ G.Adj z t) ∧
      ∀ x ∈ (A ∪ (univ \ D)).filter (G.Adj a), ¬ G.Adj z x := by
    intro a ha haz
    constructor
    · by_contra hnone
      exact hn ⟨a, ha, haz, Or.inl hnone⟩
    · intro x hx hzx
      obtain ⟨hxR, hax⟩ := mem_filter.mp hx
      exact hn ⟨a, ha, haz, Or.inr ⟨x, hxR, hax, hzx⟩⟩
  obtain ⟨I', hI'⟩ := erase_admissible G A D
    (fun a => (A ∪ (univ \ D)).filter (G.Adj a))
    (canonical_admissible G A D I h) z hzA hext
  have hc : (D.erase z).card ≤ 25 := by
    rw [card_erase_of_mem hzD, hD]
  exact hno25 ⟨A, D.erase z, I', hA, hc, hI'⟩


theorem independent_pair_avoiding {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (hX : 4 ≤ X.card)
    (ht : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) (z : V) :
    ∃ E : Finset V, E ⊆ X ∧ E.card = 2 ∧ z ∉ E ∧
      ∀ a ∈ E, ∀ b ∈ E, ¬ G.Adj a b := by
  have herase : 2 < (X.erase z).card := by
    by_cases hz : z ∈ X
    · rw [card_erase_of_mem hz]
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp herase
  have pair (u v : V) (hu : u ∈ X.erase z) (hv : v ∈ X.erase z)
      (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
      ∃ E : Finset V, E ⊆ X ∧ E.card = 2 ∧ z ∉ E ∧
        ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y := by
    refine ⟨{u, v}, ?_, card_pair hne, ?_, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_erase.mp hu).2
      · exact (mem_erase.mp hv).2
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm⟩
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.irrefl hxy
      · exact hnadj hxy
      · exact hnadj hxy.symm
      · exact G.irrefl hxy
  by_cases hab' : G.Adj a b
  · by_cases hac' : G.Adj a c
    · have hbc' : ¬ G.Adj b c := fun hbc' =>
        ht a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2
          ⟨hab', hac', hbc'⟩
      exact pair b c hb hc hbc hbc'
    · exact pair a c ha hc hac hac'
  · exact pair a b ha hb hab hab'

/-- Abstract form of the tight star exchange. B contains the other anchors'
charges. Y is one leaf's outside neighborhood, and each permitted E is its
retained pair. If every vertex can be avoided by a permitted pair, tightness
forces Y to be disjoint from all the other charges. -/
theorem star_pair_exchange {V : Type*} [DecidableEq V]
    (B Y : Finset V) (Permitted : Finset V → Prop)
    (hpair : ∀ E, Permitted E → E ⊆ Y ∧ E.card = 2)
    (hmin : ∀ E, Permitted E → 26 ≤ (B ∪ (Y \ E)).card)
    (hbudget : B.card + (Y.card - 2) ≤ 26)
    (havoid : ∀ z ∈ Y, ∃ E, Permitted E ∧ z ∉ E) :
    Disjoint B Y := by
  rw [Finset.disjoint_left]
  intro z hzB hzY
  obtain ⟨E, hE, hzE⟩ := havoid z hzY
  obtain ⟨hEY, hEc⟩ := hpair E hE
  have hsd : (Y \ E).card = Y.card - 2 := by
    rw [card_sdiff_of_subset hEY, hEc]
  have hi : 0 < (B ∩ (Y \ E)).card := card_pos.mpr
    ⟨z, mem_inter.mpr ⟨hzB, mem_sdiff.mpr ⟨hzY, hzE⟩⟩⟩
  have hu := card_union_add_card_inter B (Y \ E)
  have hlo := hmin E hE
  omega

/-- Consequently every selected member of the retained pair really survives
all four anchors' deletions, rather than being deleted by a different leaf. -/
theorem star_pair_survives {V : Type*} [DecidableEq V]
    (B Y E : Finset V) (hBY : Disjoint B Y) (hEY : E ⊆ Y) :
    Disjoint E (B ∪ (Y \ E)) := by
  rw [Finset.disjoint_left]
  intro z hzE hzD
  rcases mem_union.mp hzD with hzB | hzYE
  · exact Finset.disjoint_left.mp hBY hzB (hEY hzE)
  · exact (mem_sdiff.mp hzYE).2 hzE



/-- Strengthened existing star certificate: cost-25 minimality forces a vertex
of the positive-degree F-core to survive the deletion. -/
theorem star_pair_retention {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Admissible G A D I)
    (b : Fin n) (J L : Finset (Fin n))
    (hJ : J ⊆ univ.filter (F.Adj b)) (hL : L ⊆ J) (hLc : L.card = 3)
    (hJi : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hb : let d (x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let q (x : Fin n) := (univ.filter (G.Adj x)).card - 1 - d x -
        (if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0)
      1 + ((univ.filter (G.Adj b)) \ (J \ L)).card + (∑ x ∈ L, q x) ≤ 26) :
    ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 26 ∧ Admissible G A D I ∧
      ∃ v w, v ≠ w ∧ ¬ G.Adj v w ∧ v ∉ D ∧ w ∉ D ∧
        (∃ u, F.Adj v u) ∧ ∃ u, F.Adj w u := by
  classical
  let N (x : Fin n) := univ.filter (G.Adj x)
  let U (x : Fin n) := univ.filter (F.Adj x)
  let C (x : Fin n) := univ.filter (fun z => G.Adj b z ∧ G.Adj x z)
  let T (x : Fin n) := insert b (C x)
  let X (x : Fin n) := U x \ T x
  let Y (x : Fin n) := N x \ T x
  let d (x : Fin n) := (C x).card
  let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
  let q (x : Fin n) := (N x).card - 1 - d x - r x
  change 1 + (N b \ (J \ L)).card + (∑ x ∈ L, q x) ≤ 26 at hb
  have tri (u v : Fin n) (huv : F.Adj u v) :
      G.Adj u v ∧ ∃ z, G.Adj u z ∧ G.Adj v z := by
    have hpos : 0 < (univ.filter (fun z => F.Adj u z ∧ F.Adj v z)).card :=
      lt_of_lt_of_le (by decide : 0 < 2) (ht u v huv)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨hFG huv, z, hFG huz, hFG hvz⟩
  have hJF (x : Fin n) (hx : x ∈ J) : F.Adj b x := (Finset.mem_filter.mp (hJ hx)).2
  have hLF (x : Fin n) (hx : x ∈ L) : F.Adj x b := (hJF x (hL hx)).symm
  have hbL : b ∉ L := fun hx => F.irrefl (hLF b hx)
  have hJN : J ⊆ N b := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hFG (hJF x hx)⟩
  have hUN (x : Fin n) : U x ⊆ N x := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, hFG (Finset.mem_filter.mp hz).2⟩
  have hTc (x : Fin n) : (T x).card = d x + 1 := by
    have hnot : b ∉ C x := fun hz => G.irrefl (Finset.mem_filter.mp hz).2.1
    exact Finset.card_insert_of_notMem hnot
  have hTN (x : Fin n) (hx : x ∈ L) : T x ⊆ N x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, he.symm ▸ hFG (hLF x hx)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hc).2.2⟩
  have hXY (x : Fin n) : X x ⊆ Y x := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hUN x (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hXsize (x : Fin n) (hx : x ∈ L) : 8 ≤ (X x).card + (d x + 1) := by
    have hsub : U x ⊆ X x ∪ T x := by
      intro z hz
      by_cases hzT : z ∈ T x
      · exact Finset.mem_union.mpr (Or.inr hzT)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hz, hzT⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le (X x) (T x))
    rw [hTc] at hle
    exact (hf x b (hLF x hx)).trans hle
  have hXout (x z : Fin n) (hz : z ∈ X x) : ¬ G.Adj b z := by
    intro hbz
    have hxz := hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    have hzC : z ∈ C x := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hbz, hxz⟩
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert.mpr (Or.inr hzC))
  have noTri (x y z t : Fin n) (hy : y ∈ X x) (hz : z ∈ X x) (ht' : t ∈ X x)
      (hyz : G.Adj y z) (hyt : G.Adj y t) (hzt : G.Adj z t) : False := by
    have hxy := hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hxz := hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    have hxt := hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht').1).2
    have hxN : x ∉ ({y, z, t} : Finset (Fin n)) := by simp [hxy.ne, hxz.ne, hxt.ne]
    have hyN : y ∉ ({z, t} : Finset (Fin n)) := by simp [hyz.ne, hyt.ne]
    have hzN : z ∉ ({t} : Finset (Fin n)) := by simp [hzt.ne]
    apply hG ({x, y, z, t} : Finset (Fin n))
    constructor
    · intro a ha c hc hac
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hc
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        first | exact (hac rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
    · rw [Finset.card_insert_of_notMem hxN, Finset.card_insert_of_notMem hyN,
        Finset.card_insert_of_notMem hzN] <;> simp
  have pair (x : Fin n) (hsize : 3 ≤ (X x).card) :
      ∃ y ∈ X x, ∃ z ∈ X x, y ≠ z ∧ ¬ G.Adj y z := by
    by_contra hn
    have adj (y z : Fin n) (hy : y ∈ X x) (hz : z ∈ X x) (hne : y ≠ z) : G.Adj y z := by
      by_contra ha
      exact hn ⟨y, hy, z, hz, hne, ha⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (X x).card)
    have hsub : ({y, z} : Finset (Fin n)) ⊆ X x := by
      intro t ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      exact ht'.elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ hz)
    have hpos : 0 < (X x \ ({y, z} : Finset (Fin n))).card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hyz]
      omega
    obtain ⟨t, ht'⟩ := Finset.card_pos.mp hpos
    obtain ⟨htX, htN⟩ := Finset.mem_sdiff.mp ht'
    have hty : t ≠ y := fun h => htN (by simp [h])
    have htz : t ≠ z := fun h => htN (by simp [h])
    exact noTri x y z t hy hz htX (adj y z hy hz hyz)
      (adj y t hy htX hty.symm) (adj z t hz htX htz.symm)
  have hex (x : Fin n) (hx : x ∈ L) : ∃ E : Finset (Fin n), E ⊆ X x ∧
      (∀ y ∈ E, ∀ z ∈ E, ¬ G.Adj y z) ∧ E.card = r x := by
    have hsize := hXsize x hx
    by_cases h4 : d x ≤ 4
    · obtain ⟨y, hy, z, hz, hyz, hn⟩ := pair x (by omega)
      have hn' : ¬ G.Adj z y := fun h => hn h.symm
      refine ⟨{y, z}, ?_, ?_, ?_⟩
      · intro t ht'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        exact ht'.elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ hz)
      · intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | assumption | exact (fun h => G.irrefl h)
      · simp [r, h4, Finset.card_pair hyz]
    · by_cases h6 : d x ≤ 6
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (X x).card)
        refine ⟨{y}, ?_, ?_, by simp [r, h4, h6]⟩
        · intro z hz
          have he := Finset.mem_singleton.mp hz
          exact he.symm ▸ hy
        · intro u hu v hv
          simp only [Finset.mem_singleton] at hu hv
          intro h
          rw [hu, hv] at h
          exact G.irrefl h
      · exact ⟨∅, by simp, by simp, by simp [r, h4, h6]⟩
  let E0 (x : Fin n) : Finset (Fin n) := if hx : x ∈ L then Classical.choose (hex x hx) else ∅
  have hE0 (x : Fin n) (hx : x ∈ L) : E0 x ⊆ X x ∧
      (∀ y ∈ E0 x, ∀ z ∈ E0 x, ¬ G.Adj y z) ∧ (E0 x).card = r x := by
    simpa only [E0, dif_pos hx] using (Classical.choose_spec (hex x hx))
  let Good (E : Fin n → Finset (Fin n)) : Prop := ∀ x ∈ L,
    E x ⊆ X x ∧ (∀ y ∈ E x, ∀ z ∈ E x, ¬ G.Adj y z) ∧ (E x).card = r x
  have hgood0 : Good E0 := hE0
  let A := insert b L
  let D (E : Fin n → Finset (Fin n)) :=
    A ∪ ((N b \ J) ∪ L.biUnion (fun x => Y x \ E x))
  let I (E : Fin n → Finset (Fin n)) (w : Fin n) :=
    if w = b then J else insert b (E w)
  have hAc : A.card = 4 := by
    rw [show A = insert b L from rfl, card_insert_of_notMem hbL, hLc]
  have leaf (w : Fin n) (hw : w ∈ A) (hne : w ≠ b) : w ∈ L :=
    (mem_insert.mp hw).resolve_left hne
  have hIb (E : Fin n → Finset (Fin n)) : I E b = J := by simp [I]
  have hIx (E : Fin n → Finset (Fin n)) (w : Fin n) (hw : w ≠ b) :
      I E w = insert b (E w) := by simp [I, hw]
  have hcert (E : Fin n → Finset (Fin n)) (hE : Good E) :
      Admissible G A (D E) (I E) := by
    refine ⟨subset_union_left, ?_, ?_, ?_, ?_⟩
    · intro w hw z hwz hzI
      by_cases hwb : w = b
      · apply mem_union.mpr
        right
        apply mem_union.mpr
        left
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwb ▸ hwz⟩,
          fun hzJ => hzI (by simpa only [hwb, hIb] using hzJ)⟩
      · have hwL := leaf w hw hwb
        by_cases hzT : z ∈ T w
        · rcases mem_insert.mp hzT with hzb | hzC
          · exact mem_union.mpr (Or.inl (by rw [hzb]; exact mem_insert_self b L))
          · obtain ⟨hbz, hwz'⟩ := (mem_filter.mp hzC).2
            exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, hbz⟩,
               fun hzJ => hJi w (hL hwL) z hzJ hwz'⟩))))
        · have hzY : z ∈ Y w := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwz⟩, hzT⟩
          have hzE : z ∉ E w := fun he => hzI (by
            rw [hIx E w hwb]
            exact mem_insert_of_mem he)
          exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
            (mem_biUnion.mpr ⟨w, hwL, mem_sdiff.mpr ⟨hzY, hzE⟩⟩))))
    · intro w hw z hz
      by_cases hwb : w = b
      · rw [hwb, hIb] at hz
        rw [hwb]
        exact tri b z (hJF z hz)
      · have hwL := leaf w hw hwb
        rw [hIx E w hwb] at hz
        rcases mem_insert.mp hz with hzb | hzE
        · rw [hzb]
          exact tri w b (hLF w hwL)
        · exact tri w z (mem_filter.mp (mem_sdiff.mp ((hE w hwL).1 hzE)).1).2
    · intro w hw y hy z hz
      by_cases hwb : w = b
      · rw [hwb, hIb] at hy hz
        exact hJi y hy z hz
      · have hwL := leaf w hw hwb
        rw [hIx E w hwb] at hy hz
        rcases mem_insert.mp hy with rfl | hyE
        · rcases mem_insert.mp hz with rfl | hzE
          · exact fun h => G.irrefl h
          · exact hXout w z ((hE w hwL).1 hzE)
        · rcases mem_insert.mp hz with rfl | hzE
          · exact fun h => hXout w y ((hE w hwL).1 hyE) h.symm
          · exact (hE w hwL).2.1 y hyE z hzE
    · intro w hw z hz hadj
      by_cases hwb : w = b
      · have hzb : z ≠ b := fun he => hadj.ne (hwb.trans he.symm)
        rw [hwb, hIb]
        exact hL (leaf z hz hzb)
      · rw [hIx E w hwb]
        by_cases hzb : z = b
        · exact mem_insert.mpr (Or.inl hzb)
        · exact (hJi w (hL (leaf w hw hwb)) z (hL (leaf z hz hzb)) hadj).elim
  have hcharge (E : Fin n → Finset (Fin n)) (hE : Good E) (x : Fin n) (hx : x ∈ L) :
      (Y x \ E x).card = q x := by
    have hEY : E x ⊆ Y x := fun z hz => hXY x ((hE x hx).1 hz)
    rw [card_sdiff_of_subset hEY]
    change (N x \ T x).card - (E x).card = q x
    rw [card_sdiff_of_subset (hTN x hx), hTc, (hE x hx).2.2]
    change (N x).card - (d x + 1) - r x = (N x).card - 1 - d x - r x
    omega
  have hbudget : 4 + (N b \ J).card + (∑ x ∈ L, q x) ≤ 26 := by
    have hbase : (N b \ (J \ L)).card = (N b \ J).card + 3 := by
      have hsub : J \ L ⊆ N b := fun z hz => hJN (mem_sdiff.mp hz).1
      have hle := card_le_card hJN
      have hle' := card_le_card hL
      rw [card_sdiff_of_subset hsub, card_sdiff_of_subset hJN,
        card_sdiff_of_subset hL, hLc]
      omega
    omega
  have hsize (E : Fin n → Finset (Fin n)) (hE : Good E) :
      (D E).card ≤ 4 + (N b \ J).card + (∑ x ∈ L, q x) := by
    have h1 := card_union_le A ((N b \ J) ∪ L.biUnion (fun x => Y x \ E x))
    have h2 := card_union_le (N b \ J) (L.biUnion (fun x => Y x \ E x))
    have h3 : (L.biUnion (fun x => Y x \ E x)).card ≤ ∑ x ∈ L, (Y x \ E x).card :=
      card_biUnion_le
    have hs : (∑ x ∈ L, (Y x \ E x).card) = ∑ x ∈ L, q x :=
      sum_congr rfl (hcharge E hE)
    rw [hs] at h3
    dsimp only [D]
    omega
  have hmin (E : Fin n → Finset (Fin n)) (hE : Good E) : 26 ≤ (D E).card := by
    by_contra hn
    exact hno25 ⟨A, D E, I E, hAc, by omega, hcert E hE⟩
  have hbound : 26 ≤ 4 + (N b \ J).card + ∑ x ∈ L, q x :=
    (hmin E0 hgood0).trans (hsize E0 hgood0)
  suffices hs : ∃ v w, v ≠ w ∧ ¬ G.Adj v w ∧ v ∉ D E0 ∧ w ∉ D E0 ∧
      (∃ u, F.Adj v u) ∧ ∃ u, F.Adj w u by
    exact ⟨A, D E0, I E0, hAc, (hsize E0 hgood0).trans hbudget, hcert E0 hgood0, hs⟩
  by_cases hJ5 : 5 ≤ J.card
  · have htwo : 1 < (J \ L).card := by
      rw [card_sdiff_of_subset hL, hLc]
      omega
    obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp htwo
    obtain ⟨hvJ, hvL⟩ := mem_sdiff.mp hv
    obtain ⟨hwJ, hwL⟩ := mem_sdiff.mp hw
    have retained (z : Fin n) (hzJ : z ∈ J) (hzL : z ∉ L) : z ∉ D E0 := by
      intro hzD
      rcases mem_union.mp hzD with hzA | hzD
      · rcases mem_insert.mp hzA with hzb | hzL'
        · exact (hJF z hzJ).ne hzb.symm
        · exact hzL hzL'
      · rcases mem_union.mp hzD with hzC | hzU
        · exact (mem_sdiff.mp hzC).2 hzJ
        · obtain ⟨x, hx, hzY⟩ := mem_biUnion.mp hzU
          exact hJi x (hL hx) z hzJ (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hzY).1).1).2
    exact ⟨v, w, hvw, hJi v hvJ w hwJ, retained v hvJ hvL, retained w hwJ hwL,
      ⟨b, (hJF v hvJ).symm⟩, b, (hJF w hwJ).symm⟩
  · have hJc : 3 ≤ J.card := by
      have := card_le_card hL
      omega
    have hsum : 14 ≤ ∑ x ∈ L, q x := by
      have hNb := hd b
      rw [card_sdiff_of_subset hJN] at hbound
      change (N b).card ≤ 11 at hNb
      omega
    have hexlarge : ∃ x ∈ L, 5 ≤ q x := by
      by_contra hn
      have hq : ∀ x ∈ L, q x ≤ 4 := by
        intro x hx
        by_contra hqx
        exact hn ⟨x, hx, by omega⟩
      have hs := sum_le_sum hq
      simp only [sum_const, hLc, smul_eq_mul] at hs
      omega
    obtain ⟨x, hx, hqx⟩ := hexlarge
    have hdx : d x ≤ 3 := by
      have hxdeg := hd x
      change (N x).card ≤ 11 at hxdeg
      dsimp only [q, r] at hqx
      split_ifs at hqx <;> omega
    have hrx : r x = 2 := by simp [r, show d x ≤ 4 by omega]
    have hX4 : 4 ≤ (X x).card := by have := hXsize x hx; omega
    let B := (A ∪ (N b \ J)) ∪ (L.erase x).biUnion (fun y => Y y \ E0 y)
    let Permitted (E : Finset (Fin n)) : Prop :=
      E ⊆ X x ∧ E.card = 2 ∧ ∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v
    let update (E : Finset (Fin n)) (y : Fin n) := if y = x then E else E0 y
    have hupdate (E : Finset (Fin n)) (hE : Permitted E) : Good (update E) := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        simpa only [update, if_pos rfl, hrx] using ⟨hE.1, hE.2.2, hE.2.1⟩
      · simpa only [update, if_neg hyx] using hE0 y hy
    have hDeq (E : Finset (Fin n)) : D (update E) = B ∪ (Y x \ E) := by
      ext v
      simp only [D, B, mem_union, mem_biUnion, mem_sdiff, mem_erase]
      constructor
      · rintro (hvA | hvC | ⟨y, hy, hvY, hvE⟩)
        · exact Or.inl (Or.inl (Or.inl hvA))
        · exact Or.inl (Or.inl (Or.inr hvC))
        · by_cases hyx : y = x
          · subst y
            exact Or.inr ⟨hvY, by simpa [update] using hvE⟩
          · exact Or.inl (Or.inr ⟨y, ⟨hyx, hy⟩, hvY, by simpa [update, hyx] using hvE⟩)
      · rintro (((hvA | hvC) | ⟨y, ⟨hyx, hy⟩, hvY, hvE⟩) | ⟨hvY, hvE⟩)
        · exact Or.inl hvA
        · exact Or.inr (Or.inl hvC)
        · exact Or.inr (Or.inr ⟨y, hy, hvY, by simpa [update, hyx] using hvE⟩)
        · exact Or.inr (Or.inr ⟨x, hx, hvY, by simpa [update] using hvE⟩)
    have hBbudget : B.card + ((Y x).card - 2) ≤ 26 := by
      have h1 := card_union_le (A ∪ (N b \ J)) ((L.erase x).biUnion (fun y => Y y \ E0 y))
      have h2 := card_union_le A (N b \ J)
      have h3 : ((L.erase x).biUnion (fun y => Y y \ E0 y)).card ≤
          ∑ y ∈ L.erase x, (Y y \ E0 y).card := card_biUnion_le
      have hs : (∑ y ∈ L.erase x, (Y y \ E0 y).card) = ∑ y ∈ L.erase x, q y :=
        sum_congr rfl (fun y hy => hcharge E0 hgood0 y (mem_erase.mp hy).2)
      rw [hs] at h3
      have hs' := sum_erase_add L q hx
      have hYx : (Y x).card - 2 = q x := by
        have hch := hcharge E0 hgood0 x hx
        rw [card_sdiff_of_subset (fun z hz => hXY x ((hE0 x hx).1 hz)), (hE0 x hx).2.2, hrx] at hch
        exact hch
      change B.card ≤ (A ∪ (N b \ J)).card + _ at h1
      omega
    have hBY : Disjoint B (Y x) := by
      apply star_pair_exchange B (Y x) Permitted
      · intro E hE
        exact ⟨fun z hz => hXY x (hE.1 hz), hE.2.1⟩
      · intro E hE
        rw [← hDeq]
        exact hmin (update E) (hupdate E hE)
      · exact hBbudget
      · intro z _
        obtain ⟨E, hEX, hEc, hzE, hEi⟩ := independent_pair_avoiding G (X x) hX4
          (fun u hu v hv w hw => fun ht => noTri x u v w hu hv hw ht.1 ht.2.1 ht.2.2) z
        exact ⟨E, ⟨hEX, hEc, hEi⟩, hzE⟩
    have hE0x : Permitted (E0 x) := ⟨(hE0 x hx).1, by rw [(hE0 x hx).2.2, hrx], (hE0 x hx).2.1⟩
    have hupdate0 : update (E0 x) = E0 := by
      funext y
      by_cases hyx : y = x <;> simp [update, hyx]
    have hsurvive := star_pair_survives B (Y x) (E0 x) hBY
      (fun z hz => hXY x ((hE0 x hx).1 hz))
    obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp
      (show 1 < (E0 x).card by rw [(hE0 x hx).2.2, hrx]; decide)
    have heq : D E0 = B ∪ (Y x \ E0 x) := by simpa only [hupdate0] using hDeq (E0 x)
    have retained (z : Fin n) (hz : z ∈ E0 x) : z ∉ D E0 := by
      rw [heq]
      exact Finset.disjoint_left.mp hsurvive hz
    exact ⟨v, w, hvw, (hE0 x hx).2.1 v hv w hw, retained v hv, retained w hw,
      ⟨x, (mem_filter.mp (mem_sdiff.mp ((hE0 x hx).1 hv)).1).2.symm⟩,
      x, (mem_filter.mp (mem_sdiff.mp ((hE0 x hx).1 hw)).1).2.symm⟩

/-- Convert any admissible cost-26 certificate with a survivor to the precise
interface used by the existing star-or-square construction. -/
theorem minimal_certificate_with_pair {n : ℕ} (G F : SimpleGraph (Fin n))
    (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n))
    (hAc : A.card = 4) (hDc : D.card ≤ 26) (h : Admissible G A D I)
    (hv : ∃ v w, v ≠ w ∧ ¬ G.Adj v w ∧ v ∉ D ∧ w ∉ D ∧
      (∃ u, F.Adj v u) ∧ ∃ u, F.Adj w u) :
    A.card = 4 ∧
    ((A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A).card ≤ 22 ∧
    (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
    (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
    (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w) ∧
    ∃ v w, v ≠ w ∧ ¬ G.Adj v w ∧
      v ∉ A ∪ A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w) ∧
      w ∉ A ∪ A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w) ∧
      (∃ u, F.Adj v u) ∧ ∃ u, F.Adj w u := by
  have hsub : A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w) ⊆ D := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_biUnion.mp hz
    obtain ⟨hzN, hzI⟩ := mem_sdiff.mp hzw
    exact h.2.1 w hw z (mem_filter.mp hzN).2 hzI
  refine ⟨hAc, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  · have hc := card_le_card (show
        (A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A ⊆ D \ A from
        fun z hz => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩)
    rw [card_sdiff_of_subset h.1, hAc] at hc
    omega
  · obtain ⟨v, w, hvw, hvwG, hvD, hwD, hvF, hwF⟩ := hv
    have retained (z : Fin n) (hzD : z ∉ D) :
        z ∉ A ∪ A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w) := by
      intro hz'
      exact hzD ((mem_union.mp hz').elim (fun ha => h.1 ha) (fun hs => hsub hs))
    exact ⟨v, w, hvw, hvwG, retained v hvD, retained w hwD, hvF, hwF⟩


end Erdos151AnchorPair


/- Two compatible F-active survivors in the exact square branch.
Base helpers and square budget are adapted from the existing parent reduction.
-/
open Finset SimpleGraph
open scoped Classical
namespace Erdos151SquarePairs

private lemma r34_and_triple_in_8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n) (P : Finset (Fin n))
    (hP : P ⊆ Finset.univ.filter (G.Adj w)) (h8 : 8 ≤ P.card)
    (halpha : ∀ I : Finset (Fin n), I ⊆ P →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 3) :
    P.card = 8 ∧ ∀ v ∈ P, ∃ I : Finset (Fin n), I ⊆ P ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 ∧ v ∈ I := by
  classical
  have noTri (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ P)
      (z : Fin n) (hz : z ∈ P) (hxy : G.Adj x y) (hxz : G.Adj x z)
      (hyz : G.Adj y z) : False := by
    have hwx := (Finset.mem_filter.mp (hP hx)).2
    have hwy := (Finset.mem_filter.mp (hP hy)).2
    have hwz := (Finset.mem_filter.mp (hP hz)).2
    have hwN : w ∉ ({x, y, z} : Finset (Fin n)) := by
      simp [hwx.ne, hwy.ne, hwz.ne]
    have hxN : x ∉ ({y, z} : Finset (Fin n)) := by simp [hxy.ne, hxz.ne]
    have hyN : y ∉ ({z} : Finset (Fin n)) := by simp [hyz.ne]
    apply hG ({w, x, y, z} : Finset (Fin n))
    constructor
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
    · rw [Finset.card_insert_of_notMem hwN, Finset.card_insert_of_notMem hxN,
        Finset.card_insert_of_notMem hyN]
      simp
  let N (S : Finset (Fin n)) (a : Fin n) := S.filter (G.Adj a)
  let M (S : Finset (Fin n)) (a : Fin n) := S.erase a \ N S a
  have memN (S : Finset (Fin n)) (a x : Fin n) :
      x ∈ N S a ↔ x ∈ S ∧ G.Adj a x := Finset.mem_filter
  have memM (S : Finset (Fin n)) (a x : Fin n) :
      x ∈ M S a ↔ x ∈ S ∧ x ≠ a ∧ ¬ G.Adj a x := by
    constructor
    · intro h
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp he
      exact ⟨hs, hne, fun hadj => hn ((memN S a x).mpr ⟨hs, hadj⟩)⟩
    · rintro ⟨hs, hne, hn⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, fun h => hn ((memN S a x).mp h).2⟩
  have cardM (S : Finset (Fin n)) (a : Fin n) (ha : a ∈ S) :
      (M S a).card = S.card - 1 - (N S a).card := by
    have hsub : N S a ⊆ S.erase a := by
      intro x hx
      obtain ⟨hxS, hax⟩ := (memN S a x).mp hx
      exact Finset.mem_erase.mpr ⟨hax.ne.symm, hxS⟩
    change (S.erase a \ N S a).card = _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem ha]
  have indN (S : Finset (Fin n)) (hSP : S ⊆ P) (a : Fin n) (ha : a ∈ S) :
      ∀ x ∈ N S a, ∀ y ∈ N S a, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxS, hax⟩ := (memN S a x).mp hx
    obtain ⟨hyS, hay⟩ := (memN S a y).mp hy
    exact noTri a (hSP ha) x (hSP hxS) y (hSP hyS) hax hay hxy
  have noEdge (S : Finset (Fin n)) (hSP : S ⊆ P) (h3 : 3 ≤ S.card) :
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hn
    have adj (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S)
        (hxy : x ≠ y) : G.Adj x y := by
      by_contra h
      exact hn ⟨x, hx, y, hy, hxy, h⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hp : ({x, y} : Finset (Fin n)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hx
      · exact hy
    have hr : 0 < (S \ ({x, y} : Finset (Fin n))).card := by
      rw [Finset.card_sdiff_of_subset hp, Finset.card_pair hxy]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hr
    obtain ⟨hzS, hzN⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hzN (by simp [h])
    have hzy : z ≠ y := fun h => hzN (by simp [h])
    exact noTri x (hSP hx) y (hSP hy) z (hSP hzS)
      (adj x hx y hy hxy) (adj x hx z hzS hzx.symm) (adj y hy z hzS hzy.symm)
  have triple (S : Finset (Fin n)) (hSP : S ⊆ P) (a : Fin n) (ha : a ∈ S)
      (hm : 3 ≤ (M S a).card) :
      ∃ I : Finset (Fin n), I ⊆ S ∧
        (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 ∧ a ∈ I := by
    have hMS : M S a ⊆ S := fun x hx => ((memM S a x).mp hx).1
    obtain ⟨x, hx, y, hy, hxy, hnot⟩ := noEdge (M S a) (fun u hu => hSP (hMS hu)) hm
    obtain ⟨hxS, hxa, hax⟩ := (memM S a x).mp hx
    obtain ⟨hyS, hya, hay⟩ := (memM S a y).mp hy
    have hxa' : ¬ G.Adj x a := fun h => hax h.symm
    have hya' : ¬ G.Adj y a := fun h => hay h.symm
    have hyx : ¬ G.Adj y x := fun h => hnot h.symm
    refine ⟨{a, x, y}, ?_, ?_, ?_, by simp⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hxS
      · exact hyS
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | assumption | exact (fun h => G.irrefl h)
    · have hn : a ∉ ({x, y} : Finset (Fin n)) := by simp [hxa.symm, hya.symm]
      rw [Finset.card_insert_of_notMem hn, Finset.card_pair hxy]
  have six (S : Finset (Fin n)) (hSP : S ⊆ P) (h6 : 6 ≤ S.card) :
      ∃ I : Finset (Fin n), I ⊆ S ∧
        (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    by_cases hn : 3 ≤ (N S a).card
    · obtain ⟨I, hIN, hIc⟩ := Finset.exists_subset_card_eq hn
      refine ⟨I, fun x hx => ((memN S a x).mp (hIN hx)).1, ?_, hIc⟩
      intro x hx y hy
      exact indN S hSP a ha x (hIN hx) y (hIN hy)
    · have hc := cardM S a ha
      obtain ⟨I, hi, hind, hic, _⟩ := triple S hSP a ha (by omega)
      exact ⟨I, hi, hind, hic⟩
  have sumConst (S : Finset (Fin n)) (j : ℕ) :
      Finset.sum S (fun _ => j) = S.card * j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih,
        Nat.add_mul, Nat.one_mul, Nat.add_comm j]
  have parity (S : Finset (Fin n)) :
      ∃ k : ℕ, Finset.sum S (fun x => (N S x).card) = 2 * k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨k, hk⟩ := ih
      have step (x : Fin n) : (N (insert a T) x).card =
          (N T x).card + (if G.Adj a x then 1 else 0) := by
        have hn : a ∉ T.filter (G.Adj x) := fun h => ha (Finset.mem_filter.mp h).1
        change ((insert a T).filter (G.Adj x)).card = (T.filter (G.Adj x)).card + _
        by_cases hax : G.Adj a x
        · have hxa := hax.symm
          have he : (insert a T).filter (G.Adj x) = insert a (T.filter (G.Adj x)) := by
            simp [Finset.filter_insert, hxa]
          rw [he, Finset.card_insert_of_notMem hn, if_pos hax]
        · have hxa : ¬ G.Adj x a := fun h => hax h.symm
          simp [Finset.filter_insert, hxa, hax]
      have hself : (N (insert a T) a).card = (N T a).card := by
        have hna : ¬ G.Adj a a := fun h => G.irrefl h
        simpa [hna] using step a
      have hcount : Finset.sum T (fun x => if G.Adj a x then (1 : ℕ) else 0) =
          (N T a).card := by
        calc
          _ = Finset.sum (N T a) (fun _ => (1 : ℕ)) := by
            change _ = Finset.sum (T.filter (G.Adj a)) (fun _ => (1 : ℕ))
            rw [Finset.sum_filter]
          _ = _ := by rw [sumConst, Nat.mul_one]
      have hsum : Finset.sum T (fun x => (N (insert a T) x).card) =
          Finset.sum T (fun x => (N T x).card) + (N T a).card := by
        calc
          _ = Finset.sum T (fun x => (N T x).card + (if G.Adj a x then 1 else 0)) :=
            Finset.sum_congr rfl (fun x _ => step x)
          _ = _ := by rw [Finset.sum_add_distrib, hcount]
      refine ⟨k + (N T a).card, ?_⟩
      rw [Finset.sum_insert ha, hself, hsum, hk]
      omega
  have hcard : P.card = 8 := by
    by_contra hne
    obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ P.card)
    have hdeg (a : Fin n) (ha : a ∈ Q) : (N Q a).card = 3 := by
      have hu : (N Q a).card ≤ 3 :=
        halpha (N Q a) (fun x hx => hQP ((memN Q a x).mp hx).1) (indN Q hQP a ha)
      by_contra hne'
      have hM := cardM Q a ha
      have hm : 6 ≤ (M Q a).card := by omega
      have hMP : M Q a ⊆ P := fun x hx => hQP ((memM Q a x).mp hx).1
      obtain ⟨I, hIM, hind, hIc⟩ := six (M Q a) hMP hm
      have hna : a ∉ I := fun h => ((memM Q a a).mp (hIM h)).2.1 rfl
      have hsub : insert a I ⊆ P := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hQP ha
        · exact hMP (hIM hx)
      have hIind : ∀ x ∈ insert a I, ∀ y ∈ insert a I, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hx' | hx
        · rcases Finset.mem_insert.mp hy with hy' | hy
          · rw [hx', hy'] at hxy
            exact G.irrefl hxy
          · rw [hx'] at hxy
            exact ((memM Q a y).mp (hIM hy)).2.2 hxy
        · rcases Finset.mem_insert.mp hy with hy' | hy
          · rw [hy'] at hxy
            exact ((memM Q a x).mp (hIM hx)).2.2 hxy.symm
          · exact hind x hx y hy hxy
      have hb := halpha (insert a I) hsub hIind
      rw [Finset.card_insert_of_notMem hna, hIc] at hb
      omega
    have hsum : Finset.sum Q (fun x => (N Q x).card) = 27 := by
      calc
        _ = Finset.sum Q (fun _ => (3 : ℕ)) := Finset.sum_congr rfl hdeg
        _ = _ := by rw [sumConst, hQ]
    obtain ⟨k, hk⟩ := parity Q
    omega
  refine ⟨hcard, ?_⟩
  intro v hv
  have hu : (N P v).card ≤ 3 :=
    halpha (N P v) (fun x hx => ((memN P v x).mp hx).1)
      (indN P (fun _ hx => hx) v hv)
  have hm := cardM P v hv
  exact triple P (fun _ hx => hx) v hv (by omega)

noncomputable def Eligible {n : ℕ} (G F : SimpleGraph (Fin n)) (w x y : Fin n) : Finset (Fin n) :=
  (univ.filter (F.Adj w)).filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)

theorem eligible_two {n : ℕ} (G F : SimpleGraph (Fin n)) (w x y : Fin n)
    (hFG : F ≤ G) (hwx : F.Adj w x) (hwy : F.Adj w y) (hxy : x ≠ y)
    (hU : (univ.filter (F.Adj w)).card = 8)
    (hC : ∀ t, F.Adj w t →
      (univ.filter (fun z => F.Adj w z ∧ F.Adj t z)) =
        (univ.filter (fun z => G.Adj w z ∧ G.Adj t z)))
    (hCx : (univ.filter (fun z => F.Adj w z ∧ F.Adj x z)).card = 3)
    (hCy : (univ.filter (fun z => F.Adj w z ∧ F.Adj y z)).card = 3)
    (hi : 2 ≤ ((univ.filter (fun z => F.Adj w z ∧ F.Adj x z)) ∩
        (univ.filter (fun z => F.Adj w z ∧ F.Adj y z))).card) :
    2 ≤ (Eligible G F w x y).card := by
  let U := univ.filter (F.Adj w)
  let Cx := univ.filter (fun z => F.Adj w z ∧ F.Adj x z)
  let Cy := univ.filter (fun z => F.Adj w z ∧ F.Adj y z)
  have hunion : (Cx ∪ Cy).card ≤ 4 := by
    have hh := card_union_add_card_inter Cx Cy
    change Cx.card = 3 at hCx
    change Cy.card = 3 at hCy
    change 2 ≤ (Cx ∩ Cy).card at hi
    omega
  have hsub : U ⊆ Eligible G F w x y ∪ ({x, y} ∪ (Cx ∪ Cy)) := by
    intro z hz
    by_cases hzx : z = x
    · subst z; simp
    by_cases hzy : z = y
    · subst z; simp
    by_cases hxz : G.Adj x z
    · apply mem_union.mpr ∘ Or.inr ∘ mem_union.mpr ∘ Or.inr ∘ mem_union.mpr ∘ Or.inl
      change z ∈ univ.filter (fun z => F.Adj w z ∧ F.Adj x z)
      rw [hC x hwx]
      exact mem_filter.mpr ⟨mem_univ _, hFG (mem_filter.mp hz).2, hxz⟩
    by_cases hyz : G.Adj y z
    · apply mem_union.mpr ∘ Or.inr ∘ mem_union.mpr ∘ Or.inr ∘ mem_union.mpr ∘ Or.inr
      change z ∈ univ.filter (fun z => F.Adj w z ∧ F.Adj y z)
      rw [hC y hwy]
      exact mem_filter.mpr ⟨mem_univ _, hFG (mem_filter.mp hz).2, hyz⟩
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz, hzx, hzy, hxz, hyz⟩))
  have hs := card_le_card hsub
  have hc1 := card_union_le (Eligible G F w x y) ({x, y} ∪ (Cx ∪ Cy))
  have hc2 := card_union_le ({x, y} : Finset (Fin n)) (Cx ∪ Cy)
  have hc3 : ({x, y} : Finset (Fin n)).card ≤ 2 := by simp [hxy]
  change U.card = 8 at hU
  omega

theorem eligible_clique {n : ℕ} (G F : SimpleGraph (Fin n)) (w x y : Fin n)
    (hwx : F.Adj w x) (hwy : F.Adj w y) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (halpha : ∀ J ⊆ univ.filter (F.Adj w),
      (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 3) :
    G.IsClique (↑(Eligible G F w x y) : Set (Fin n)) := by
  intro u hu v hv huv
  obtain ⟨huU, hux, huy, hxu, hyu⟩ := mem_filter.mp hu
  obtain ⟨hvU, hvx, hvy, hxv, hyv⟩ := mem_filter.mp hv
  by_contra hn
  have hsub : ({x, y, u, v} : Finset (Fin n)) ⊆ univ.filter (F.Adj w) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hwx⟩
    · exact mem_filter.mpr ⟨mem_univ _, hwy⟩
    · exact huU
    · exact hvU
  have hind : ∀ a ∈ ({x, y, u, v} : Finset (Fin n)),
      ∀ b ∈ ({x, y, u, v} : Finset (Fin n)), ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first | exact G.irrefl hab | exact hnxy hab | exact hnxy hab.symm | exact hxu hab | exact hxu hab.symm | exact hyu hab | exact hyu hab.symm | exact hxv hab | exact hxv hab.symm | exact hyv hab | exact hyv hab.symm | exact hn hab | exact hn hab.symm
  have hh := halpha {x, y, u, v} hsub hind
  have hc : ({x, y, u, v} : Finset (Fin n)).card = 4 := by
    simp [hxy, hux.symm, hvx.symm, huy.symm, hvy.symm, huv]
  omega

theorem eligible_cross {n : ℕ} (G F : SimpleGraph (Fin n)) (w t x y : Fin n)
    (hFG : F ≤ G)
    (hclosed : ∀ a b, F.Adj a b → ∀ z, G.Adj a z → G.Adj b z → F.Adj a z ∧ F.Adj b z)
    (hcl : G.IsClique (↑(Eligible G F w x y) : Set (Fin n))) :
    ∀ u ∈ Eligible G F w x y, ∀ v ∈ Eligible G F w x y,
      u ≠ v → G.Adj t u → G.Adj t v →
      u ∈ Eligible G F t x y ∧ v ∈ Eligible G F t x y := by
  intro u hu v hv huv htu htv
  obtain ⟨huU, hux, huy, hxu, hyu⟩ := mem_filter.mp hu
  obtain ⟨hvU, hvx, hvy, hxv, hyv⟩ := mem_filter.mp hv
  have hwu := (mem_filter.mp huU).2
  have hwv := (mem_filter.mp hvU).2
  have huvF := (hclosed w u hwu v (hFG hwv) (hcl hu hv huv)).2
  obtain ⟨hut, hvt⟩ := hclosed u v huvF t htu.symm htv.symm
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hut.symm⟩, hux, huy, hxu, hyu⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvt.symm⟩, hvx, hvy, hxv, hyv⟩⟩

def PoolGood {n : ℕ} (G : SimpleGraph (Fin n)) (a c : Fin n)
    (X Y : Finset (Fin n)) (z : Fin n) : Prop :=
  z ∈ X ∪ Y ∧ (G.Adj a z → z ∈ X) ∧ (G.Adj c z → z ∈ Y)

theorem two_pool_good {n : ℕ} (G : SimpleGraph (Fin n)) (a c : Fin n)
    (X Y : Finset (Fin n)) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hXa : ∀ z ∈ X, G.Adj a z) (hYc : ∀ z ∈ Y, G.Adj c z)
    (hXY : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj c u → G.Adj c v → u ∈ Y ∧ v ∈ Y)
    (hYX : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → G.Adj a u → G.Adj a v → u ∈ X ∧ v ∈ X) :
    ∃ u v, u ≠ v ∧ PoolGood G a c X Y u ∧ PoolGood G a c X Y v := by
  by_cases houtX : ∃ u ∈ X, ¬ G.Adj c u
  · obtain ⟨u, hu, hcu⟩ := houtX
    by_cases houtY : ∃ v ∈ Y, ¬ G.Adj a v
    · obtain ⟨v, hv, hav⟩ := houtY
      refine ⟨u, v, ?_, ⟨mem_union.mpr (Or.inl hu), fun _ => hu, fun h => (hcu h).elim⟩,
        ⟨mem_union.mpr (Or.inr hv), fun h => (hav h).elim, fun _ => hv⟩⟩
      intro heq
      exact hav (heq ▸ hXa u hu)
    · have hall : ∀ v ∈ Y, G.Adj a v := by
        intro v hv; by_contra hn; exact houtY ⟨v, hv, hn⟩
      obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (by omega : 1 < Y.card)
      obtain ⟨hvX, hwX⟩ := hYX v hv w hw hvw (hall v hv) (hall w hw)
      exact ⟨v, w, hvw,
        ⟨mem_union.mpr (Or.inr hv), fun _ => hvX, fun _ => hv⟩,
        ⟨mem_union.mpr (Or.inr hw), fun _ => hwX, fun _ => hw⟩⟩
  · have hall : ∀ u ∈ X, G.Adj c u := by
      intro u hu; by_contra hn; exact houtX ⟨u, hu, hn⟩
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < X.card)
    obtain ⟨huY, hvY⟩ := hXY u hu v hv huv (hall u hu) (hall v hv)
    exact ⟨u, v, huv,
      ⟨mem_union.mpr (Or.inl hu), fun _ => hu, fun _ => huY⟩,
      ⟨mem_union.mpr (Or.inl hv), fun _ => hv, fun _ => hvY⟩⟩

theorem compatible_pair_selection {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (A B : Finset (Fin n)) (X : Fin n → Finset (Fin n))
    (fallback : Fin n → Fin n)
    (hfb : ∀ w ∈ A, fallback w ∈ X w)
    (hXF : ∀ w ∈ A, ∀ z ∈ X w, F.Adj w z)
    (hXout : ∀ w ∈ A, ∀ z ∈ X w, z ∉ A)
    (hXcl : ∀ w ∈ A, ∀ u ∈ X w, ∀ v ∈ X w, u ≠ v → G.Adj u v)
    (hB : B.card = 4)
    (hcover : ∀ z ∈ B, ∃ w ∈ A, z ∈ X w)
    (hgood : ∀ z ∈ B, ∀ w ∈ A, G.Adj w z → z ∈ X w) :
    ∃ f : Fin n → Fin n, (∀ w ∈ A, f w ∈ X w) ∧
      ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧
        (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) ∧ u ∉ A ∧ v ∉ A ∧
        ∀ w ∈ A, (G.Adj w u → f w = u) ∧ (G.Adj w v → f w = v) := by
  obtain ⟨u, hu, v, hv, huv, hna⟩ :
      ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hn
    apply hG B
    refine ⟨?_, hB⟩
    intro u hu v hv huv
    by_contra hna
    exact hn ⟨u, hu, v, hv, huv, hna⟩
  obtain ⟨wu, hwu, huX⟩ := hcover u hu
  obtain ⟨wv, hwv, hvX⟩ := hcover v hv
  let f := fun w => if G.Adj w u then u else if G.Adj w v then v else fallback w
  have hnotboth : ∀ w ∈ A, G.Adj w v → ¬ G.Adj w u := by
    intro w hw hwv hwu
    exact hna (hXcl w hw u (hgood u hu w hw hwu) v (hgood v hv w hw hwv) huv)
  refine ⟨f, ?_, u, v, huv, hna,
    ⟨wu, (hXF wu hwu u huX).symm⟩, ⟨wv, (hXF wv hwv v hvX).symm⟩,
    hXout wu hwu u huX, hXout wv hwv v hvX, ?_⟩
  · intro w hw
    dsimp only [f]
    split_ifs with hwu hwv
    · exact hgood u hu w hw hwu
    · exact hgood v hv w hw hwv
    · exact hfb w hw
  · intro w hw
    constructor
    · intro hwu; simp [f, hwu]
    · intro hwv; simp [f, hnotboth w hw hwv, hwv]

set_option maxHeartbeats 5000000 in
theorem square_pair_retention {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (hwbound : let N (x : Fin n) := univ.filter (G.Adj x)
      let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
      ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6)
    (hcodes : ∀ b u, F.Adj b u →
      (univ.filter (fun z => F.Adj b z ∧ F.Adj u z)).card = 3 ∧
      (univ.filter (fun z => G.Adj b z ∧ G.Adj u z)).card = 3)
    (p a b c e : Fin n)
    (ha : F.Adj p a) (hb : F.Adj p b) (hc : F.Adj p c) (he : F.Adj p e)
    (hab : F.Adj a b) (hbc : F.Adj b c) (hce : F.Adj c e) (hea : F.Adj e a)
    (hac : a ≠ c) (hbe : b ≠ e) :
    ∃ (A : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧
      ((A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A).card ≤ 22 ∧
      (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w) ∧
      (((A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A).card ≤ 21 ∨
        ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) ∧
          u ∉ A ∧ v ∉ A ∧ ∀ w ∈ A,
            (G.Adj w u → u ∈ I w) ∧ (G.Adj w v → v ∈ I w)) := by
  classical
  let N (x : Fin n) := univ.filter (G.Adj x)
  let U (x : Fin n) := univ.filter (F.Adj x)
  let CF (x y : Fin n) := univ.filter (fun z => F.Adj x z ∧ F.Adj y z)
  let CG (x y : Fin n) := univ.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hnoK4 : ∀ w x y z : Fin n,
      G.Adj w x → G.Adj w y → G.Adj w z → G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
    intro w x y z hwx hwy hwz hxy hxz hyz
    have h4 : G.IsNClique 4 ({w, x, y, z} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first | exact (huv rfl).elim | exact hwx | exact hwx.symm | exact hwy | exact hwy.symm | exact hwz | exact hwz.symm | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz.ne]
        · simp [hxy.ne, hxz.ne]
        · simp [hwx.ne, hwy.ne, hwz.ne]
    exact hG ({w, x, y, z} : Finset (Fin n)) h4
  have hCF_eq_CG : ∀ x y, F.Adj x y → CF x y = CG x y := by
    intro x y hxy
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hxz, hyz⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hxz, hFG hyz⟩
    · rw [(hcodes x y hxy).1, (hcodes x y hxy).2]
  have halpha3 : ∀ v, ∀ J : Finset (Fin n),
      J ⊆ U v → (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 3 := by
    intro v J hJU hJind
    by_contra hgt
    have h4 : 4 ≤ J.card := by omega
    obtain ⟨L, hLJ, hLc⟩ := Finset.exists_subset_card_eq (show 3 ≤ J.card by omega)
    have hwb := hwbound v J L hJU hLJ hLc hJind
    dsimp only at hwb
    have hsum : 3 ≤ ∑ x ∈ L, ((11 - (N x).card) + ((CG v x).card +
        (if (CG v x).card ≤ 4 then 2 else if (CG v x).card ≤ 6 then 1 else 0) - 4)) := by
      calc 3 = ∑ _x ∈ L, (1 : ℕ) := by simp [hLc]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
            have hvx : F.Adj v x := (Finset.mem_filter.mp (hJU (hLJ hx))).2
            have hcg : (CG v x).card = 3 := (hcodes v x hvx).2
            simp [hcg]
    dsimp only [N, CG] at hsum
    omega
  have hU_card8 : ∀ v x, F.Adj v x → (U v).card = 8 := by
    intro v x hvx
    exact (r34_and_triple_in_8 G hG v (U v)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp hu).2⟩)
      (hf v x hvx) (fun J hJ hJind => halpha3 v J hJ hJind)).1
  have htriple : ∀ v x y, F.Adj v x → F.Adj v y → x ≠ y → ¬ G.Adj x y →
      ∃ z ∈ U v, z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
    intro v x y hvx hvy hxy hna
    have h8 : (U v).card = 8 := hU_card8 v x hvx
    have hcx : (CF v x).card = 3 := (hcodes v x hvx).1
    have hcy : (CF v y).card = 3 := (hcodes v y hvy).1
    have hne_inter : (CF v x ∩ CF v y).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let J := insert x (CF v y)
      have hxnot : x ∉ CF v y := by
        intro hx
        exact hna (hFG (Finset.mem_filter.mp hx).2.2).symm
      have hJU : J ⊆ U v := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
      have hJind : ∀ u ∈ J, ∀ w ∈ J, ¬ G.Adj u w := by
        intro u hu w hw huw
        rcases Finset.mem_insert.mp hu with hu' | hu <;>
        rcases Finset.mem_insert.mp hw with hw' | hw
        · rw [hu', hw'] at huw; exact G.irrefl huw
        · rw [hu'] at huw
          have hw' := Finset.mem_filter.mp hw
          have hmem_cg : w ∈ CG v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hw'.2.1, huw⟩
          rw [← hCF_eq_CG v x hvx] at hmem_cg
          have : w ∈ CF v x ∩ CF v y := Finset.mem_inter.mpr ⟨hmem_cg, hw⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · rw [hw'] at huw
          have hu' := Finset.mem_filter.mp hu
          have hmem_cg : u ∈ CG v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hu'.2.1, huw.symm⟩
          rw [← hCF_eq_CG v x hvx] at hmem_cg
          have : u ∈ CF v x ∩ CF v y := Finset.mem_inter.mpr ⟨hmem_cg, hu⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · have hu' := (Finset.mem_filter.mp hu).2
          have hw' := (Finset.mem_filter.mp hw).2
          exact hnoK4 v y u w (hFG hvy) (hFG hu'.1) (hFG hw'.1) (hFG hu'.2) (hFG hw'.2) huw
      have hJc : J.card = 4 := by rw [Finset.card_insert_of_notMem hxnot, hcy]
      have hle3 := halpha3 v J hJU hJind
      omega
    have hunion : (CF v x ∪ CF v y).card ≤ 5 := by
      have hi : 1 ≤ (CF v x ∩ CF v y).card := Finset.card_pos.mpr hne_inter
      have hu := Finset.card_union_add_card_inter (CF v x) (CF v y)
      omega
    let Bad := insert x (insert y (CF v x ∪ CF v y))
    have hBad : Bad.card ≤ 7 := by
      have h1 : Bad.card ≤ (insert y (CF v x ∪ CF v y)).card + 1 := Finset.card_insert_le _ _
      have h2 : (insert y (CF v x ∪ CF v y)).card ≤ (CF v x ∪ CF v y).card + 1 := Finset.card_insert_le _ _
      omega
    have hpos : 0 < (U v \ Bad).card := by
      have hsub := Finset.card_sdiff_add_card_inter (U v) Bad
      have hint : (U v ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hzU, hzBad⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hzBad (Finset.mem_insert.mpr (Or.inl h))
    have hzy : z ≠ y := fun h => hzBad (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
    have hnxz : ¬ G.Adj x z := by
      intro hxz
      have hmem : z ∈ CG v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp hzU).2, hxz⟩
      rw [← hCF_eq_CG v x hvx] at hmem
      exact hzBad (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hmem))))))
    have hnyz : ¬ G.Adj y z := by
      intro hyz
      have hmem : z ∈ CG v y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp hzU).2, hyz⟩
      rw [← hCF_eq_CG v y hvy] at hmem
      exact hzBad (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hmem))))))
    exact ⟨z, hzU, hzx, hzy, hnxz, hnyz⟩
  have hnac : ¬ G.Adj a c := fun h => hnoK4 p a b c (hFG ha) (hFG hb) (hFG hc) (hFG hab) h (hFG hbc)
  have hnbe : ¬ G.Adj b e := fun h => hnoK4 p a b e (hFG ha) (hFG hb) (hFG he) (hFG hab) (hFG hea.symm) h
  obtain ⟨za, hzaU, hzab, hzae, hnab_z, hnae_z⟩ := htriple a b e hab hea.symm hbe hnbe
  obtain ⟨zb, hzbU, hzba, hzbc, hnba_z, hnbc_z⟩ := htriple b a c hab.symm hbc hac hnac
  obtain ⟨zc, hzcU, hzcb, hzce, hncb_z, hnce_z⟩ := htriple c b e hbc.symm hce hbe hnbe
  obtain ⟨ze, hzeU, hzea, hzec, hnea_z, hnec_z⟩ := htriple e a c hea hce.symm hac hnac
  let A0 : Finset (Fin n) := {a, b, c, e}
  let M0 := univ.filter (fun z => G.Adj a z ∧ G.Adj b z ∧ G.Adj c z ∧ G.Adj e z)
  let Xa := Eligible G F a b e
  let Xb := Eligible G F b a c
  let Xc := Eligible G F c b e
  let Xe := Eligible G F e a c
  let Q := fun w => if w = a then Xa else if w = b then Xb else if w = c then Xc else Xe
  have hQa : Q a = Xa := by simp [Q]
  have hQb : Q b = Xb := by simp [Q, hab.ne.symm]
  have hQc : Q c = Xc := by simp [Q, hac.symm, hbc.ne.symm]
  have hQe : Q e = Xe := by simp [Q, hea.ne, hbe.symm, hce.ne.symm]
  have hzaX : za ∈ Xa := mem_filter.mpr ⟨hzaU, hzab, hzae, hnab_z, hnae_z⟩
  have hzbX : zb ∈ Xb := mem_filter.mpr ⟨hzbU, hzba, hzbc, hnba_z, hnbc_z⟩
  have hzcX : zc ∈ Xc := mem_filter.mpr ⟨hzcU, hzcb, hzce, hncb_z, hnce_z⟩
  have hzeX : ze ∈ Xe := mem_filter.mpr ⟨hzeU, hzea, hzec, hnea_z, hnec_z⟩
  let fallback := fun w => if w = a then za else if w = b then zb else if w = c then zc else ze
  have hfb : ∀ w ∈ A0, fallback w ∈ Q w := by
    intro w hw
    simp only [A0, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa [fallback, hQa] using hzaX
    · simpa [fallback, hab.ne.symm, hQb] using hzbX
    · simpa [fallback, hac.symm, hbc.ne.symm, hQc] using hzcX
    · simpa [fallback, hea.ne, hbe.symm, hce.ne.symm, hQe] using hzeX
  obtain ⟨f, hfQ, hretain⟩ : ∃ f : Fin n → Fin n,
      (∀ w ∈ A0, f w ∈ Q w) ∧
      (M0.card ≤ 1 ∨ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧
        (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) ∧ u ∉ A0 ∧ v ∉ A0 ∧
        ∀ w ∈ A0, (G.Adj w u → f w = u) ∧ (G.Adj w v → f w = v)) := by
    by_cases hsmall : M0.card ≤ 1
    · exact ⟨fallback, hfb, Or.inl hsmall⟩
    have hM0adj : ∀ w ∈ A0, ∀ z ∈ M0, G.Adj w z := by
      intro w hw z hz
      have hh := (mem_filter.mp hz).2
      simp only [A0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2.1
      · exact hh.2.2.2
    have hMI : ∀ w ∈ A0, ∀ x ∈ A0, ∀ y ∈ A0,
        F.Adj w x → F.Adj w y → 2 ≤ (CF w x ∩ CF w y).card := by
      intro w hw x hx y hy hwx hwy
      have hsub : M0 ⊆ CF w x ∩ CF w y := by
        intro z hz
        rw [hCF_eq_CG w x hwx, hCF_eq_CG w y hwy]
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hM0adj w hw z hz, hM0adj x hx z hz⟩,
          mem_filter.mpr ⟨mem_univ _, hM0adj w hw z hz, hM0adj y hy z hz⟩⟩
      have hh := card_le_card hsub
      omega
    have hclosed : ∀ x y, F.Adj x y → ∀ z,
        G.Adj x z → G.Adj y z → F.Adj x z ∧ F.Adj y z := by
      intro x y hxy z hxz hyz
      have hz : z ∈ CG x y := mem_filter.mpr ⟨mem_univ _, hxz, hyz⟩
      rw [← hCF_eq_CG x y hxy] at hz
      exact (mem_filter.mp hz).2
    have hXa2 : 2 ≤ Xa.card := eligible_two G F a b e hFG hab hea.symm hbe
      (hU_card8 a b hab) (fun t ht => hCF_eq_CG a t ht)
      (hcodes a b hab).1 (hcodes a e hea.symm).1
      (hMI a (by simp [A0]) b (by simp [A0]) e (by simp [A0]) hab hea.symm)
    have hXb2 : 2 ≤ Xb.card := eligible_two G F b a c hFG hab.symm hbc hac
      (hU_card8 b a hab.symm) (fun t ht => hCF_eq_CG b t ht)
      (hcodes b a hab.symm).1 (hcodes b c hbc).1
      (hMI b (by simp [A0]) a (by simp [A0]) c (by simp [A0]) hab.symm hbc)
    have hXc2 : 2 ≤ Xc.card := eligible_two G F c b e hFG hbc.symm hce hbe
      (hU_card8 c b hbc.symm) (fun t ht => hCF_eq_CG c t ht)
      (hcodes c b hbc.symm).1 (hcodes c e hce).1
      (hMI c (by simp [A0]) b (by simp [A0]) e (by simp [A0]) hbc.symm hce)
    have hXe2 : 2 ≤ Xe.card := eligible_two G F e a c hFG hea hce.symm hac
      (hU_card8 e a hea) (fun t ht => hCF_eq_CG e t ht)
      (hcodes e a hea).1 (hcodes e c hce.symm).1
      (hMI e (by simp [A0]) a (by simp [A0]) c (by simp [A0]) hea hce.symm)
    have hXaCl : G.IsClique (↑Xa : Set (Fin n)) := eligible_clique G F a b e hab hea.symm hbe hnbe (halpha3 a)
    have hXbCl : G.IsClique (↑Xb : Set (Fin n)) := eligible_clique G F b a c hab.symm hbc hac hnac (halpha3 b)
    have hXcCl : G.IsClique (↑Xc : Set (Fin n)) := eligible_clique G F c b e hbc.symm hce hbe hnbe (halpha3 c)
    have hXeCl : G.IsClique (↑Xe : Set (Fin n)) := eligible_clique G F e a c hea hce.symm hac hnac (halpha3 e)
    have hnei : ∀ w x y z, z ∈ Eligible G F w x y → G.Adj w z := by
      intro w x y z hz
      exact hFG (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨u1, u2, hu12, hu1, hu2⟩ := two_pool_good G a c Xa Xc hXa2 hXc2
      (hnei a b e) (hnei c b e)
      (eligible_cross G F a c b e hFG hclosed hXaCl)
      (eligible_cross G F c a b e hFG hclosed hXcCl)
    obtain ⟨v1, v2, hv12, hv1, hv2⟩ := two_pool_good G b e Xb Xe hXb2 hXe2
      (hnei b a c) (hnei e a c)
      (eligible_cross G F b e a c hFG hclosed hXbCl)
      (eligible_cross G F e b a c hFG hclosed hXeCl)
    have hacOut : ∀ z, PoolGood G a c Xa Xc z → ¬ G.Adj b z ∧ ¬ G.Adj e z := by
      intro z hz
      rcases mem_union.mp hz.1 with hz | hz
      · exact ⟨(mem_filter.mp hz).2.2.2.1, (mem_filter.mp hz).2.2.2.2⟩
      · exact ⟨(mem_filter.mp hz).2.2.2.1, (mem_filter.mp hz).2.2.2.2⟩
    have hbeOut : ∀ z, PoolGood G b e Xb Xe z → ¬ G.Adj a z ∧ ¬ G.Adj c z := by
      intro z hz
      rcases mem_union.mp hz.1 with hz | hz
      · exact ⟨(mem_filter.mp hz).2.2.2.1, (mem_filter.mp hz).2.2.2.2⟩
      · exact ⟨(mem_filter.mp hz).2.2.2.1, (mem_filter.mp hz).2.2.2.2⟩
    have hcrossne : ∀ z, PoolGood G a c Xa Xc z →
        ∀ t, PoolGood G b e Xb Xe t → z ≠ t := by
      intro z hz t ht heq
      subst t
      rcases mem_union.mp ht.1 with hzB | hzE
      · exact (hacOut z hz).1 (hnei b a c z hzB)
      · exact (hacOut z hz).2 (hnei e a c z hzE)
    let B : Finset (Fin n) := {u1, u2, v1, v2}
    have hBc : B.card = 4 := by
      simp [B, hu12, hv12, hcrossne u1 hu1 v1 hv1, hcrossne u1 hu1 v2 hv2,
        hcrossne u2 hu2 v1 hv1, hcrossne u2 hu2 v2 hv2]
    have hXF : ∀ w ∈ A0, ∀ z ∈ Q w, F.Adj w z := by
      intro w hw z hz
      simp only [A0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      all_goals simp only [hQa, hQb, hQc, hQe] at hz
      all_goals exact (mem_filter.mp (mem_filter.mp hz).1).2
    have hXout : ∀ w ∈ A0, ∀ z ∈ Q w, z ∉ A0 := by
      intro w hw z hz hzA
      have hfz := hXF w hw z hz
      simp only [A0, mem_insert, mem_singleton] at hw hzA
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hQa] at hz
        obtain ⟨_, hzb, hze, _, _⟩ := mem_filter.mp hz
        rcases hzA with rfl | rfl | rfl | rfl
        · exact F.irrefl hfz
        · exact hzb rfl
        · exact hnac (hFG hfz)
        · exact hze rfl
      · rw [hQb] at hz
        obtain ⟨_, hza, hzc, _, _⟩ := mem_filter.mp hz
        rcases hzA with rfl | rfl | rfl | rfl
        · exact hza rfl
        · exact F.irrefl hfz
        · exact hzc rfl
        · exact hnbe (hFG hfz)
      · rw [hQc] at hz
        obtain ⟨_, hzb, hze, _, _⟩ := mem_filter.mp hz
        rcases hzA with rfl | rfl | rfl | rfl
        · exact hnac (hFG hfz).symm
        · exact hzb rfl
        · exact F.irrefl hfz
        · exact hze rfl
      · rw [hQe] at hz
        obtain ⟨_, hza, hzc, _, _⟩ := mem_filter.mp hz
        rcases hzA with rfl | rfl | rfl | rfl
        · exact hza rfl
        · exact hnbe (hFG hfz).symm
        · exact hzc rfl
        · exact F.irrefl hfz
    have hXcl : ∀ w ∈ A0, ∀ u ∈ Q w, ∀ v ∈ Q w, u ≠ v → G.Adj u v := by
      intro w hw u hu v hv huv
      simp only [A0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hQa] at hu hv; exact hXaCl hu hv huv
      · rw [hQb] at hu hv; exact hXbCl hu hv huv
      · rw [hQc] at hu hv; exact hXcCl hu hv huv
      · rw [hQe] at hu hv; exact hXeCl hu hv huv
    have hcovAC : ∀ z, PoolGood G a c Xa Xc z → ∃ w ∈ A0, z ∈ Q w := by
      intro z hz
      rcases mem_union.mp hz.1 with hz | hz
      · exact ⟨a, by simp [A0], by rwa [hQa]⟩
      · exact ⟨c, by simp [A0], by rwa [hQc]⟩
    have hcovBE : ∀ z, PoolGood G b e Xb Xe z → ∃ w ∈ A0, z ∈ Q w := by
      intro z hz
      rcases mem_union.mp hz.1 with hz | hz
      · exact ⟨b, by simp [A0], by rwa [hQb]⟩
      · exact ⟨e, by simp [A0], by rwa [hQe]⟩
    have hgoodAC : ∀ z, PoolGood G a c Xa Xc z → ∀ w ∈ A0, G.Adj w z → z ∈ Q w := by
      intro z hz w hw hwz
      simp only [A0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hQa]; exact hz.2.1 hwz
      · exact ((hacOut z hz).1 hwz).elim
      · rw [hQc]; exact hz.2.2 hwz
      · exact ((hacOut z hz).2 hwz).elim
    have hgoodBE : ∀ z, PoolGood G b e Xb Xe z → ∀ w ∈ A0, G.Adj w z → z ∈ Q w := by
      intro z hz w hw hwz
      simp only [A0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ((hbeOut z hz).1 hwz).elim
      · rw [hQb]; exact hz.2.1 hwz
      · exact ((hbeOut z hz).2 hwz).elim
      · rw [hQe]; exact hz.2.2 hwz
    have hcover : ∀ z ∈ B, ∃ w ∈ A0, z ∈ Q w := by
      intro z hz
      simp only [B, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hcovAC _ hu1
      · exact hcovAC _ hu2
      · exact hcovBE _ hv1
      · exact hcovBE _ hv2
    have hgood : ∀ z ∈ B, ∀ w ∈ A0, G.Adj w z → z ∈ Q w := by
      intro z hz
      simp only [B, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hgoodAC _ hu1
      · exact hgoodAC _ hu2
      · exact hgoodBE _ hv1
      · exact hgoodBE _ hv2
    obtain ⟨f, hf, hpair⟩ := compatible_pair_selection G F hG A0 B Q fallback
      hfb hXF hXout hXcl hBc hcover hgood
    exact ⟨f, hf, Or.inr hpair⟩
  let za := f a
  let zb := f b
  let zc := f c
  let ze := f e
  have hzaX : za ∈ Xa := by simpa only [za, hQa] using hfQ a (by simp [A0])
  have hzbX : zb ∈ Xb := by simpa only [zb, hQb] using hfQ b (by simp [A0])
  have hzcX : zc ∈ Xc := by simpa only [zc, hQc] using hfQ c (by simp [A0])
  have hzeX : ze ∈ Xe := by simpa only [ze, hQe] using hfQ e (by simp [A0])
  obtain ⟨hzaU, hzab, hzae, hnab_z, hnae_z⟩ := mem_filter.mp hzaX
  obtain ⟨hzbU, hzba, hzbc, hnba_z, hnbc_z⟩ := mem_filter.mp hzbX
  obtain ⟨hzcU, hzcb, hzce, hncb_z, hnce_z⟩ := mem_filter.mp hzcX
  obtain ⟨hzeU, hzea, hzec, hnea_z, hnec_z⟩ := mem_filter.mp hzeX
  let A : Finset (Fin n) := {a, b, c, e}
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hce_ne : c ≠ e := hce.ne
  have hea_ne : e ≠ a := hea.ne
  have hAc : A.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hce_ne]
    · simp [hbc_ne, hbe]
    · simp [hab_ne, hac, hea_ne.symm]
  let I : Fin n → Finset (Fin n) := fun w =>
    if w = a then {b, e, za}
    else if w = b then {a, c, zb}
    else if w = c then {b, e, zc}
    else if w = e then {a, c, ze}
    else ∅
  have hIa : I a = {b, e, za} := by simp [I]
  have hIb : I b = {a, c, zb} := by simp [I, hab_ne.symm]
  have hIc : I c = {b, e, zc} := by simp [I, hac.symm, hbc_ne.symm]
  have hIe : I e = {a, c, ze} := by simp [I, hea_ne, hbe.symm, hce_ne.symm]
  have hIa_c : (I a).card = 3 := by
    rw [hIa, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzae.symm]
    · simp [hbe, hzab.symm]
  have hIb_c : (I b).card = 3 := by
    rw [hIb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzbc.symm]
    · simp [hac, hzba.symm]
  have hIc_c : (I c).card = 3 := by
    rw [hIc, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzce.symm]
    · simp [hbe, hzcb.symm]
  have hIe_c : (I e).card = 3 := by
    rw [hIe, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzec.symm]
    · simp [hac, hzea.symm]
  have hP : ∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z := by
    intro w hw x hx
    have htri (u v : Fin n) (huv : F.Adj u v) : G.Adj u v ∧ ∃ z, G.Adj u z ∧ G.Adj v z := by
      refine ⟨hFG huv, ?_⟩
      have hpos : 0 < (CF u v).card := by rw [(hcodes u v huv).1]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      exact ⟨z, hFG (Finset.mem_filter.mp hz).2.1, hFG (Finset.mem_filter.mp hz).2.2⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw] at hx ⊢; rw [hIa] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact htri a b hab
      · exact htri a e hea.symm
      · exact htri a za (Finset.mem_filter.mp hzaU).2
    · rw [hw] at hx ⊢; rw [hIb] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact htri b a hab.symm
      · exact htri b c hbc
      · exact htri b zb (Finset.mem_filter.mp hzbU).2
    · rw [hw] at hx ⊢; rw [hIc] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact htri c b hbc.symm
      · exact htri c e hce
      · exact htri c zc (Finset.mem_filter.mp hzcU).2
    · rw [hw] at hx ⊢; rw [hIe] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact htri e a hea
      · exact htri e c hce.symm
      · exact htri e ze (Finset.mem_filter.mp hzeU).2
  have hind : ∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y := by
    intro w hw x hx y hy hxy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw, hIa] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first | exact G.irrefl hxy | exact hnbe hxy | exact hnbe hxy.symm | exact hnab_z hxy | exact hnab_z hxy.symm | exact hnae_z hxy | exact hnae_z hxy.symm
    · rw [hw, hIb] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first | exact G.irrefl hxy | exact hnac hxy | exact hnac hxy.symm | exact hnba_z hxy | exact hnba_z hxy.symm | exact hnbc_z hxy | exact hnbc_z hxy.symm
    · rw [hw, hIc] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first | exact G.irrefl hxy | exact hnbe hxy | exact hnbe hxy.symm | exact hncb_z hxy | exact hncb_z hxy.symm | exact hnce_z hxy | exact hnce_z hxy.symm
    · rw [hw, hIe] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first | exact G.irrefl hxy | exact hnac hxy | exact hnac hxy.symm | exact hnea_z hxy | exact hnea_z hxy.symm | exact hnec_z hxy | exact hnec_z hxy.symm
  have hself : ∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w := by
    intro w hw x hx hwx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw hx
    rcases hw with hw | hw | hw | hw <;> rcases hx with hx | hx | hx | hx <;> rw [hw, hx] at hwx ⊢
    all_goals first | exact (G.irrefl hwx).elim | exact (hnac hwx).elim | exact (hnac hwx.symm).elim | exact (hnbe hwx).elim | exact (hnbe hwx.symm).elim | simp [hIa, hIb, hIc, hIe]
  let S (w : Fin n) := (N w) \ I w
  have hSc : ∀ w ∈ A, (S w).card ≤ 8 := by
    intro w hw
    have hsub : I w ⊆ N w := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP w hw x hx).1⟩
    have hsd := Finset.card_sdiff_of_subset hsub
    have hdw := hd w
    have hIc3 : (I w).card = 3 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw | hw <;> rw [hw]
      · exact hIa_c
      · exact hIb_c
      · exact hIc_c
      · exact hIe_c
    change ((N w) \ I w).card ≤ 8
    dsimp only [N] at hsd ⊢
    omega
  have hCF_sub : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → CF x y ⊆ S x ∩ S y := by
    intro x hx y hy hxy z hz
    obtain ⟨hxz, hyz⟩ := (Finset.mem_filter.mp hz).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hxz⟩, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hyz⟩, ?_⟩⟩
    · intro hzx
      exact hind x hx z hzx y (hself x hx y hy (hFG hxy)) (hFG hyz.symm)
    · intro hzy
      exact hind y hy z hzy x (hself y hy x hx (hFG hxy.symm)) (hFG hxz.symm)
  let M := S a ∩ S b ∩ S c ∩ S e
  have hM_le2 : M.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ M.card := by omega
    have hM_ab : M ⊆ CF a b := by
      intro z hz
      have hza : z ∈ S a := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1).1
      have hzb : z ∈ S b := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1).2
      have hmem : z ∈ CG a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hza).1).2,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzb).1).2⟩
      rwa [← hCF_eq_CG a b hab] at hmem
    have hM_ae : M ⊆ CF a e := by
      intro z hz
      have hza : z ∈ S a := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1).1
      have hze : z ∈ S e := (Finset.mem_inter.mp hz).2
      have hmem : z ∈ CG a e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hza).1).2,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).2⟩
      rwa [← hCF_eq_CG a e hea.symm] at hmem
    have hM_eq_ab : M = CF a b := Finset.eq_of_subset_of_card_le hM_ab (by rw [(hcodes a b hab).1]; omega)
    have hM_eq_ae : M = CF a e := Finset.eq_of_subset_of_card_le hM_ae (by rw [(hcodes a e hea.symm).1]; omega)
    have hMc : M.card = 3 := by rw [hM_eq_ab, (hcodes a b hab).1]
    let R := (U a) \ (insert b (insert e M))
    have hRc : 3 ≤ R.card := by
      have h8 : (U a).card = 8 := hU_card8 a b hab
      have h1 : (insert b (insert e M)).card ≤ (insert e M).card + 1 := Finset.card_insert_le _ _
      have h2 : (insert e M).card ≤ M.card + 1 := Finset.card_insert_le _ _
      have hsd := Finset.card_sdiff_add_card_inter (U a) (insert b (insert e M))
      change R.card + (U a ∩ insert b (insert e M)).card = (U a).card at hsd
      have hint : (U a ∩ insert b (insert e M)).card ≤ (insert b (insert e M)).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨T, hTR, hTc⟩ := Finset.exists_subset_card_eq hRc
    obtain ⟨x, hxT, y, hyT, hxy_ne, hnxy⟩ : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
      obtain ⟨x, hxT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp (show 0 < (T.erase x).card by rw [Finset.card_erase_of_mem hxT]; omega)
      have hyx : y ≠ x := (Finset.mem_erase.mp hyT).1
      have hyT' : y ∈ T := (Finset.mem_erase.mp hyT).2
      obtain ⟨z, hzT⟩ := Finset.card_pos.mp (show 0 < ((T.erase x).erase y).card by
        rw [Finset.card_erase_of_mem hyT, Finset.card_erase_of_mem hxT]; omega)
      have hzy : z ≠ y := (Finset.mem_erase.mp hzT).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzT).2).1
      have hzT' : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hzT).2).2
      by_cases hxy : G.Adj x y
      · by_cases hxz : G.Adj x z
        · exact ⟨y, hyT', z, hzT', hzy.symm, hnoK4 a x y z
            (hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTR hxT)).1).2)
            (hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTR hyT')).1).2)
            (hFG (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTR hzT')).1).2) hxy hxz⟩
        · exact ⟨x, hxT, z, hzT', hzx.symm, hxz⟩
      · exact ⟨x, hxT, y, hyT', hyx.symm, hxy⟩
    have hxR := Finset.mem_sdiff.mp (hTR hxT)
    have hyR := Finset.mem_sdiff.mp (hTR hyT)
    have hnb : ∀ t ∈ R, ¬ G.Adj b t := by
      intro t ht hbt
      have htR := Finset.mem_sdiff.mp ht
      have hmem : t ∈ CG a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp htR.1).2, hbt⟩
      rw [← hCF_eq_CG a b hab, ← hM_eq_ab] at hmem
      exact htR.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hmem))))
    have hne : ∀ t ∈ R, ¬ G.Adj e t := by
      intro t ht het
      have htR := Finset.mem_sdiff.mp ht
      have hmem : t ∈ CG a e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp htR.1).2, het⟩
      rw [← hCF_eq_CG a e hea.symm, ← hM_eq_ae] at hmem
      exact htR.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hmem))))
    let J : Finset (Fin n) := {b, e, x, y}
    have hJU : J ⊆ U a := by
      intro t ht
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea.symm⟩
      · exact hxR.1
      · exact hyR.1
    have hJind : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v := by
      intro u hu v hv huv
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv] at huv
      all_goals first | exact G.irrefl huv | exact hnbe huv | exact hnbe huv.symm | exact hnb x (hTR hxT) huv | exact hnb x (hTR hxT) huv.symm | exact hnb y (hTR hyT) huv | exact hnb y (hTR hyT) huv.symm | exact hne x (hTR hxT) huv | exact hne x (hTR hxT) huv.symm | exact hne y (hTR hyT) huv | exact hne y (hTR hyT) huv.symm | exact hnxy huv | exact hnxy huv.symm
    have hbx : b ≠ x := fun h => hxR.2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hby : b ≠ y := fun h => hyR.2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hex : e ≠ x := fun h => hxR.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))
    have hey : e ≠ y := fun h => hyR.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h.symm))))
    have hJc : J.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy_ne]
      · simp [hex, hey]
      · simp [hbe, hbx, hby]
    have hle3 := halpha3 a J hJU hJind
    omega
  let U4 := S a ∪ S b ∪ S c ∪ S e
  have hbi_sub : (A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A ⊆ U4 := by
    intro v hv
    obtain ⟨w, hwA, hvw⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hvw)))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hvw)))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hvw)))
    · exact Finset.mem_union.mpr (Or.inr hvw)
  have hind_sum : ∀ X : Finset (Fin n), X ⊆ U4 →
      X.card = ∑ v ∈ U4, (if v ∈ X then (1 : ℕ) else 0) := by
    intro X hX
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hX]
    simp
  have hpt : ∀ v ∈ U4,
      1 + (if v ∈ S a ∩ S b then (1 : ℕ) else 0) + (if v ∈ S b ∩ S c then 1 else 0) +
          (if v ∈ S c ∩ S e then 1 else 0) + (if v ∈ S e ∩ S a then 1 else 0) ≤
      (if v ∈ S a then (1 : ℕ) else 0) + (if v ∈ S b then 1 else 0) +
          (if v ∈ S c then 1 else 0) + (if v ∈ S e then 1 else 0) +
          (if v ∈ M then 1 else 0) := by
    intro v hv
    have hmemU : v ∈ S a ∨ v ∈ S b ∨ v ∈ S c ∨ v ∈ S e := by
      simp only [U4, Finset.mem_union] at hv; tauto
    by_cases h1 : v ∈ S a <;> by_cases h2 : v ∈ S b <;> by_cases h3 : v ∈ S c <;> by_cases h4 : v ∈ S e
    all_goals simp [M, h1, h2, h3, h4] at hmemU ⊢
  have hsum_le := Finset.sum_le_sum hpt
  have hU4_c : U4.card + (S a ∩ S b).card + (S b ∩ S c).card + (S c ∩ S e).card + (S e ∩ S a).card ≤
      (S a).card + (S b).card + (S c).card + (S e).card + M.card := by
    have h1 : (∑ _v ∈ U4, (1 : ℕ)) = U4.card := by simp
    have hSa := hind_sum (S a) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hv))))))
    have hSb := hind_sum (S b) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hv))))))
    have hSc' := hind_sum (S c) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hv))))
    have hSe := hind_sum (S e) (fun v hv => Finset.mem_union.mpr (Or.inr hv))
    have hSab := hind_sum (S a ∩ S b) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hv).1))))))
    have hSbc := hind_sum (S b ∩ S c) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).1))))))
    have hSce := hind_sum (S c ∩ S e) (fun v hv => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).1))))
    have hSea := hind_sum (S e ∩ S a) (fun v hv => Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).1))
    have hMsub := hind_sum M (fun v hv => Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv).2))
    simp only [Finset.sum_add_distrib] at hsum_le
    rw [h1, ← hSab, ← hSbc, ← hSce, ← hSea, ← hSa, ← hSb, ← hSc', ← hSe, ← hMsub] at hsum_le
    exact hsum_le
  have h1ab : 3 ≤ (S a ∩ S b).card := by
    rw [← (hcodes a b hab).1]
    exact Finset.card_le_card (hCF_sub a (by simp [A]) b (by simp [A]) hab)
  have h1bc : 3 ≤ (S b ∩ S c).card := by
    rw [← (hcodes b c hbc).1]
    exact Finset.card_le_card (hCF_sub b (by simp [A]) c (by simp [A]) hbc)
  have h1ce : 3 ≤ (S c ∩ S e).card := by
    rw [← (hcodes c e hce).1]
    exact Finset.card_le_card (hCF_sub c (by simp [A]) e (by simp [A]) hce)
  have h1ea : 3 ≤ (S e ∩ S a).card := by
    rw [← (hcodes e a hea).1]
    exact Finset.card_le_card (hCF_sub e (by simp [A]) a (by simp [A]) hea)
  have hSa8 := hSc a (by simp [A])
  have hSb8 := hSc b (by simp [A])
  have hSc8 := hSc c (by simp [A])
  have hSe8 := hSc e (by simp [A])
  have hU4_le22 : U4.card ≤ 22 := by omega
  refine ⟨A, I, hAc, (Finset.card_le_card hbi_sub).trans hU4_le22, hP, hind, hself, ?_⟩
  rcases hretain with hsmall | ⟨u, v, huv, hna, huF, hvF, huA, hvA, hkeep⟩
  · left
    have hMsub : M ⊆ M0 := by
      intro z hz
      have haS := (mem_inter.mp (mem_inter.mp (mem_inter.mp hz).1).1).1
      have hbS := (mem_inter.mp (mem_inter.mp (mem_inter.mp hz).1).1).2
      have hcS := (mem_inter.mp (mem_inter.mp hz).1).2
      have heS := (mem_inter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sdiff.mp haS).1).2,
        (mem_filter.mp (mem_sdiff.mp hbS).1).2,
        (mem_filter.mp (mem_sdiff.mp hcS).1).2,
        (mem_filter.mp (mem_sdiff.mp heS).1).2⟩
    have hm : M.card ≤ 1 := (card_le_card hMsub).trans hsmall
    have hu : U4.card ≤ 21 := by omega
    exact (card_le_card hbi_sub).trans hu
  · right
    refine ⟨u, v, huv, hna, huF, hvF, huA, hvA, ?_⟩
    intro w hw
    have hfmem : f w ∈ I w := by
      simp only [A, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp [hIa, za]
      · simp [hIb, zb]
      · simp [hIc, zc]
      · simp [hIe, ze]
    exact ⟨fun h => (hkeep w hw).1 h ▸ hfmem, fun h => (hkeep w hw).2 h ▸ hfmem⟩


end Erdos151SquarePairs


open Finset SimpleGraph
open scoped Classical
namespace Erdos151SquarePairs

theorem certificate_to_active_pair_deletion {n : ℕ} (G F : SimpleGraph (Fin n))
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ A ⊆ D ∧
      (∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w))
    (hcert : ∃ (A : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧
      ((A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A).card ≤ 22 ∧
      (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w) ∧
      (((A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A).card ≤ 21 ∨
        ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) ∧
          u ∉ A ∧ v ∉ A ∧ ∀ w ∈ A,
            (G.Adj w u → u ∈ I w) ∧ (G.Adj w v → v ∈ I w))) :
    ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card = 26 ∧ A ⊆ D ∧
      (∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w) ∧
      ∃ u v, u ∉ D ∧ v ∉ D ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) := by
  obtain ⟨A, I, hA, hC, hP, hind, hself, hret⟩ := hcert
  let C := (A.biUnion (fun w => (univ.filter (G.Adj w)) \ I w)) \ A
  let D := A ∪ C
  have hdis : Disjoint A C := disjoint_left.mpr (fun _ ha hc => (mem_sdiff.mp hc).2 ha)
  have hcard : D.card = 4 + C.card := by
    rw [show D = A ∪ C from rfl, card_union_of_disjoint hdis, hA]
  have hAD : A ⊆ D := subset_union_left
  have hcov : ∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D := by
    intro w hw x hwx hxI
    by_cases hxA : x ∈ A
    · exact mem_union.mpr (Or.inl hxA)
    · apply mem_union.mpr ∘ Or.inr
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw,
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwx⟩, hxI⟩⟩, hxA⟩
  have hnotcheap : ¬ D.card ≤ 25 := by
    intro hd
    exact hno25 ⟨A, D, I, hA, hd, hAD, hcov, hP, hind, hself⟩
  have hD : D.card = 26 := by
    change C.card ≤ 22 at hC
    omega
  have hout : ∀ z, z ∉ A → (∀ w ∈ A, G.Adj w z → z ∈ I w) → z ∉ D := by
    intro z hzA hkeep hzD
    rcases mem_union.mp hzD with hzA' | hzC
    · exact hzA hzA'
    · obtain ⟨w, hw, hzw⟩ := mem_biUnion.mp (mem_sdiff.mp hzC).1
      obtain ⟨hzN, hzI⟩ := mem_sdiff.mp hzw
      exact hzI (hkeep w hw (mem_filter.mp hzN).2)
  have hactive : ∃ u v, u ∉ D ∧ v ∉ D ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      (∃ t, F.Adj u t) ∧ (∃ t, F.Adj v t) := by
    rcases hret with hcheap | ⟨u, v, huv, hna, huF, hvF, huA, hvA, hkeep⟩
    · change C.card ≤ 21 at hcheap
      exact (hnotcheap (by omega)).elim
    · exact ⟨u, v, hout u huA (fun w hw => (hkeep w hw).1),
        hout v hvA (fun w hw => (hkeep w hw).2), huv, hna, huF, hvF⟩
  exact ⟨A, D, I, hA, hD, hAD, hcov, hP, hind, hself, hactive⟩

end Erdos151SquarePairs


/- A two-monochromatic-stars strengthening of the existing Bikov degree-seven extension.
The extension proof is adapted from the repository's H4.R1 reduction. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos151Pair

def Bikov : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

private theorem no_four {n : ℕ} (Q : SimpleGraph (Fin n)) (hQ : Q.CliqueFree 4)
    (v x y z : Fin n) (hvx : Q.Adj v x) (hvy : Q.Adj v y) (hvz : Q.Adj v z)
    (hxy : Q.Adj x y) (hxz : Q.Adj x z) (hyz : Q.Adj y z) : False := by
  apply hQ {v,x,y,z}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | assumption | exact Q.symm.symm _ _ (by assumption)
  · simp [hvx.ne, hvy.ne, hvz.ne, hxy.ne, hxz.ne, hyz.ne]

private theorem partition_triangle_colors
    (Ax Ay Az Bx By Bz : Prop)
    [Decidable Ax] [Decidable Ay] [Decidable Az]
    [Decidable Bx] [Decidable By] [Decidable Bz]
    (hx : Ax ∨ Bx) (hy : Ay ∨ By) (hz : Az ∨ Bz)
    (hnA : ¬ (Ax ∧ Ay ∧ Az)) (hnB : ¬ (Bx ∧ By ∧ Bz)) :
    ¬ (decide ((Ax ∧ ¬ Bx) ∧ (By ∧ ¬ Ay) ∨ (Bx ∧ ¬ Ax) ∧ (Ay ∧ ¬ By)) =
       decide ((Ax ∧ ¬ Bx) ∧ (Bz ∧ ¬ Az) ∨ (Bx ∧ ¬ Ax) ∧ (Az ∧ ¬ Bz)) ∧
       decide ((Ax ∧ ¬ Bx) ∧ (By ∧ ¬ Ay) ∨ (Bx ∧ ¬ Ax) ∧ (Ay ∧ ¬ By)) =
       decide ((Ay ∧ ¬ By) ∧ (Bz ∧ ¬ Az) ∨ (By ∧ ¬ Ay) ∧ (Az ∧ ¬ Bz))) := by
  by_cases hax : Ax <;> by_cases hay : Ay <;> by_cases haz : Az <;>
    by_cases hbx : Bx <;> by_cases hby : By <;> by_cases hbz : Bz <;>
    simp_all

theorem pair_monochromatic_coloring {n : ℕ} (hbik : Bikov) (Q : SimpleGraph (Fin n))
    (hQ4 : Q.CliqueFree 4) (hdeg : ∀ v : Fin n, (univ.filter (Q.Adj v)).card ≤ 7)
    (a b : Fin n) (_hab : a ≠ b) (hnab : ¬ Q.Adj a b) :
    ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧
      (∀ x y z, Q.Adj x y → Q.Adj x z → Q.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) ∧
      (∀ x, Q.Adj a x → c a x = true) ∧
      (∀ x, Q.Adj b x → c b x = true) := by
  classical
  -- Strong induction on the number of directed edges of F ≤ Q
  suffices ∀ (m : ℕ) (F : SimpleGraph (Fin n)), F ≤ Q →
      (univ.filter (fun p : Fin n × Fin n => F.Adj p.1 p.2)).card = m →
      ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧
        (∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) ∧
        (∀ x, Q.Adj a x → c a x = true) ∧
        (∀ x, Q.Adj b x → c b x = true) by
    exact this _ Q le_rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F hFQ hm
    by_cases hempty : ¬ ∃ v u, F.Adj v u ∧ v ≠ a ∧ v ≠ b ∧ ¬ Q.Adj a v ∧ ¬ Q.Adj b v
    · let X : Fin n → Prop := fun x => Q.Adj a x ∧ ¬ Q.Adj b x
      let Y : Fin n → Prop := fun x => Q.Adj b x ∧ ¬ Q.Adj a x
      let c : Fin n → Fin n → Bool := fun x y =>
        decide (x = a ∨ y = a ∨ x = b ∨ y = b ∨ (X x ∧ Y y) ∨ (Y x ∧ X y))
      have hlinkA : ∀ x y, Q.Adj a x → Q.Adj a y → c x y = false := by
        intro x y hax hay
        have hxa := hax.ne.symm
        have hya := hay.ne.symm
        have hxb : x ≠ b := fun he => hnab (he ▸ hax)
        have hyb : y ≠ b := fun he => hnab (he ▸ hay)
        simp [c, X, Y, hxa, hya, hxb, hyb, hax, hay]
      have hlinkB : ∀ x y, Q.Adj b x → Q.Adj b y → c x y = false := by
        intro x y hbx hby
        have hxb := hbx.ne.symm
        have hyb := hby.ne.symm
        have hxa : x ≠ a := fun he => hnab (he ▸ hbx.symm)
        have hya : y ≠ a := fun he => hnab (he ▸ hby.symm)
        simp [c, X, Y, hxa, hya, hxb, hyb, hbx, hby]
      have hredA : ∀ x, c a x = true ∧ c x a = true := by intro x; simp [c]
      have hredB : ∀ x, c b x = true ∧ c x b = true := by intro x; simp [c]
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro x y
        simp only [c]
        congr 1
        apply propext
        tauto
      · intro x y z hxy hxz hyz hmono
        by_cases hxa : x = a
        · subst x
          have hb := hlinkA y z (hFQ hxy) (hFQ hxz)
          have hh := hmono.2
          rw [(hredA y).1, hb] at hh
          exact Bool.noConfusion hh
        by_cases hya : y = a
        · subst y
          have hb := hlinkA x z (hFQ hxy.symm) (hFQ hyz)
          have hh := hmono.1
          rw [(hredA x).2, hb] at hh
          exact Bool.noConfusion hh
        by_cases hza : z = a
        · subst z
          have hb := hlinkA x y (hFQ hxz.symm) (hFQ hyz.symm)
          have hh := hmono.1
          rw [hb, (hredA x).2] at hh
          exact Bool.noConfusion hh
        by_cases hxb : x = b
        · subst x
          have hb := hlinkB y z (hFQ hxy) (hFQ hxz)
          have hh := hmono.2
          rw [(hredB y).1, hb] at hh
          exact Bool.noConfusion hh
        by_cases hyb : y = b
        · subst y
          have hb := hlinkB x z (hFQ hxy.symm) (hFQ hyz)
          have hh := hmono.1
          rw [(hredB x).2, hb] at hh
          exact Bool.noConfusion hh
        by_cases hzb : z = b
        · subst z
          have hb := hlinkB x y (hFQ hxz.symm) (hFQ hyz.symm)
          have hh := hmono.1
          rw [hb, (hredB x).2] at hh
          exact Bool.noConfusion hh
        have hAB : ∀ x y, F.Adj x y → x ≠ a → x ≠ b → Q.Adj a x ∨ Q.Adj b x := by
          intro x y hxy hxa hxb
          by_contra hn
          push Not at hn
          exact hempty ⟨x,y,hxy,hxa,hxb,hn.1,hn.2⟩
        have hxAB := hAB x y hxy hxa hxb
        have hyAB := hAB y x hxy.symm hya hyb
        have hzAB := hAB z x hxz.symm hza hzb
        have hnotA : ¬ (Q.Adj a x ∧ Q.Adj a y ∧ Q.Adj a z) := by
          rintro ⟨hax,hay,haz⟩
          exact no_four Q hQ4 a x y z hax hay haz (hFQ hxy) (hFQ hxz) (hFQ hyz)
        have hnotB : ¬ (Q.Adj b x ∧ Q.Adj b y ∧ Q.Adj b z) := by
          rintro ⟨hbx,hby,hbz⟩
          exact no_four Q hQ4 b x y z hbx hby hbz (hFQ hxy) (hFQ hxz) (hFQ hyz)
        have hp := partition_triangle_colors (Q.Adj a x) (Q.Adj a y) (Q.Adj a z)
          (Q.Adj b x) (Q.Adj b y) (Q.Adj b z) hxAB hyAB hzAB hnotA hnotB
        apply hp
        simpa only [c, X, Y, hxa, hya, hza, hxb, hyb, hzb, false_or] using hmono
      · intro x hx
        exact (hredA x).1
      · intro x hx
        exact (hredB x).1
    · push Not at hempty
      obtain ⟨v, u0, hvu0, hva, hvb, hnotav, hnotbv⟩ := hempty
      let F' : SimpleGraph (Fin n) := {
        Adj := fun x y => F.Adj x y ∧ x ≠ v ∧ y ≠ v
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => F.irrefl h.1⟩
      }
      have hF'Q : F' ≤ Q := fun x y h => hFQ h.1
      have hlt : (univ.filter (fun p : Fin n × Fin n => F'.Adj p.1 p.2)).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
        · intro heq
          have hmem : (v, u0) ∈ univ.filter (fun p : Fin n × Fin n => F.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu0⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2.2.1 rfl
      obtain ⟨c, hcsym, hc, hstar, hstarB⟩ := ih _ hlt F' hF'Q (by congr)
      let N := univ.filter (F.Adj v)
      have hNle : N.card ≤ 7 := le_trans (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFQ (Finset.mem_filter.mp hx).2⟩)) (hdeg v)
      let k := N.card
      let e : Fin k ≃ N := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let L : SimpleGraph (Fin k) := {
        Adj := fun i j => F.Adj (e i).val (e j).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => F.irrefl h⟩
      }
      have hLtf : L.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
        have hva : Q.Adj v (e a).val := hFQ (Finset.mem_filter.mp (e a).property).2
        have hvb : Q.Adj v (e b).val := hFQ (Finset.mem_filter.mp (e b).property).2
        have hvc : Q.Adj v (e c0).val := hFQ (Finset.mem_filter.mp (e c0).property).2
        have habQ : Q.Adj (e a).val (e b).val := hFQ hab
        have hacQ : Q.Adj (e a).val (e c0).val := hFQ hac
        have hbcQ : Q.Adj (e b).val (e c0).val := hFQ hbc
        have hcl : Q.IsNClique 4 ({v, (e a).val, (e b).val, (e c0).val} : Finset (Fin n)) := by
          have h1 := Q.ne_of_adj hva; have h2 := Q.ne_of_adj hvb; have h3 := Q.ne_of_adj hvc
          have h4 := Q.ne_of_adj habQ; have h5 := Q.ne_of_adj hacQ; have h6 := Q.ne_of_adj hbcQ
          refine ⟨?_, by simp [h1, h2, h3, h4, h5, h6]⟩
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact hva
          · exact hvb
          · exact hvc
          · exact hva.symm
          · exact (hxy rfl).elim
          · exact habQ
          · exact hacQ
          · exact hvb.symm
          · exact habQ.symm
          · exact (hxy rfl).elim
          · exact hbcQ
          · exact hvc.symm
          · exact hacQ.symm
          · exact hbcQ.symm
          · exact (hxy rfl).elim
        exact hQ4 _ hcl
      obtain ⟨d, hd⟩ := hbik k L hNle hLtf (fun i j => c (e i).val (e j).val)
        (fun i j => hcsym (e i).val (e j).val)
      let c' : Fin n → Fin n → Bool := fun x y =>
        if x = v then (if hy : y ∈ N then d (e.symm ⟨y, hy⟩) else false)
        else if y = v then (if hx : x ∈ N then d (e.symm ⟨x, hx⟩) else false)
        else c x y
      have hc'sym : ∀ x y, c' x y = c' y x := by
        intro x y
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst hxv; subst hyv; rfl
        · simp [c', hxv, hyv]
        · simp [c', hxv, hyv]
        · simp [c', hxv, hyv, hcsym x y]
      refine ⟨c', hc'sym, ?_, ?_, ?_⟩
      · intro x y z hxy hxz hyz hmono
        have hne_xy : x ≠ y := F.ne_of_adj hxy
        have hne_xz : x ≠ z := F.ne_of_adj hxz
        have hne_yz : y ≠ z := F.ne_of_adj hyz
        by_cases hxv : x = v
        · subst hxv
          have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
          have hiyz : L.Adj (e.symm ⟨y, hyN⟩) (e.symm ⟨z, hzN⟩) := by simpa [L] using hyz
          have h1 : c' x y = d (e.symm ⟨y, hyN⟩) := by simp [c', hyN]
          have h2 : c' x z = d (e.symm ⟨z, hzN⟩) := by simp [c', hzN]
          have h3 : c' y z = c y z := by simp [c', hne_xy.symm, hne_xz.symm]
          have hbad := hd (e.symm ⟨y, hyN⟩) (e.symm ⟨z, hzN⟩) hiyz
          simp only [Equiv.apply_symm_apply] at hbad
          exact hbad ⟨h1.symm.trans (hmono.2.trans h3), h2.symm.trans ((hmono.1.symm.trans hmono.2).trans h3)⟩
        · by_cases hyv : y = v
          · subst hyv
            have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
            have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
            have hixz : L.Adj (e.symm ⟨x, hxN⟩) (e.symm ⟨z, hzN⟩) := by simpa [L] using hxz
            have h1 : c' x y = d (e.symm ⟨x, hxN⟩) := by simp [c', hxv, hxN]
            have h2 : c' y z = d (e.symm ⟨z, hzN⟩) := by simp [c', hzN]
            have h3 : c' x z = c x z := by simp [c', hxv, hne_yz.symm]
            have hbad := hd (e.symm ⟨x, hxN⟩) (e.symm ⟨z, hzN⟩) hixz
            simp only [Equiv.apply_symm_apply] at hbad
            exact hbad ⟨h1.symm.trans (hmono.1.trans h3), h2.symm.trans ((hmono.2.symm.trans hmono.1).trans h3)⟩
          · by_cases hzv : z = v
            · subst hzv
              have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm⟩
              have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm⟩
              have hixy : L.Adj (e.symm ⟨x, hxN⟩) (e.symm ⟨y, hyN⟩) := by simpa [L] using hxy
              have h1 : c' x z = d (e.symm ⟨x, hxN⟩) := by simp [c', hxv, hxN]
              have h2 : c' y z = d (e.symm ⟨y, hyN⟩) := by simp [c', hyv, hyN]
              have h3 : c' x y = c x y := by simp [c', hxv, hyv]
              have hbad := hd (e.symm ⟨x, hxN⟩) (e.symm ⟨y, hyN⟩) hixy
              simp only [Equiv.apply_symm_apply] at hbad
              exact hbad ⟨h1.symm.trans (hmono.1.symm.trans h3), h2.symm.trans (hmono.2.symm.trans h3)⟩
            · have h1 : c' x y = c x y := by simp [c', hxv, hyv]
              have h2 : c' x z = c x z := by simp [c', hxv, hzv]
              have h3 : c' y z = c y z := by simp [c', hyv, hzv]
              rw [h1, h2, h3] at hmono
              exact hc x y z ⟨hxy, hxv, hyv⟩ ⟨hxz, hxv, hzv⟩ ⟨hyz, hyv, hzv⟩ hmono
      · intro x hx
        have hav : a ≠ v := Ne.symm hva
        have hxv : x ≠ v := by
          intro he
          exact hnotav (he ▸ hx)
        simpa only [c', if_neg hav, if_neg hxv] using hstar x hx

      · intro x hx
        have hbv : b ≠ v := Ne.symm hvb
        have hxv : x ≠ v := by
          intro he
          exact hnotbv (he ▸ hx)
        simpa only [c', if_neg hbv, if_neg hxv] using hstarB x hx

def Ramsey18 : Prop :=
  ∀ Q : SimpleGraph (Fin 18), Q.CliqueFree 3 → ∃ S, Q.IsNIndepSet 6 S

/-- Two nonadjacent vertices of retained degree at most three save the expensive
R(3,7) bound: six independent vertices on 18 nonneighbors suffice. -/
theorem independent_eight_of_two_low_degrees {n : ℕ} (h18 : Ramsey18)
    (P : SimpleGraph (Fin n)) (hPtf : P.CliqueFree 3)
    (R : Finset (Fin n)) (hRc : R.card = 27)
    (a b : Fin n) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (hnab : ¬ P.Adj a b)
    (had : (R.filter (P.Adj a)).card ≤ 3)
    (hbd : (R.filter (P.Adj b)).card ≤ 3) :
    ∃ S : Finset (Fin n), S ⊆ R ∧ P.IsNIndepSet 8 S := by
  classical
  let C := insert a (insert b ((R.filter (P.Adj a)) ∪ (R.filter (P.Adj b))))
  have hCsub : C ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hCc : C.card ≤ 8 := by
    have h1 := Finset.card_insert_le a (insert b ((R.filter (P.Adj a)) ∪ (R.filter (P.Adj b))))
    have h2 := Finset.card_insert_le b ((R.filter (P.Adj a)) ∪ (R.filter (P.Adj b)))
    have h3 := Finset.card_union_le (R.filter (P.Adj a)) (R.filter (P.Adj b))
    dsimp [C]
    omega
  have hrem : 18 ≤ (R \ C).card := by
    rw [Finset.card_sdiff_of_subset hCsub, hRc]
    omega
  obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hrem
  let e : Fin 18 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTc)).symm
  let Q : SimpleGraph (Fin 18) := {
    Adj := fun a b => P.Adj (e a).val (e b).val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => P.irrefl h⟩ }
  have hQtf : Q.CliqueFree 3 := by
    intro K hK
    apply hPtf (K.image (fun i => (e i).val))
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact hK.1 hi hj (fun he => hab (by rw [he]))
    · rw [Finset.card_image_of_injective K (fun i j he => e.injective (Subtype.ext he))]
      exact hK.2
  obtain ⟨S0, hS0⟩ := h18 Q hQtf
  let S := S0.image (fun i => (e i).val)
  have hST : S ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  have hSc : S.card = 6 := by
    rw [Finset.card_image_of_injective S0 (fun i j he => e.injective (Subtype.ext he))]
    exact hS0.2
  have hSi : P.IsIndepSet (S : Set (Fin n)) := by
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact hS0.1 hi hj (fun he => hab (by rw [he]))
  have haS : a ∉ S := by
    intro h
    exact (Finset.mem_sdiff.mp (hTsub (hST h))).2 (Finset.mem_insert_self _ _)
  have hbS : b ∉ S := by
    intro h
    exact (Finset.mem_sdiff.mp (hTsub (hST h))).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hnoA : ∀ x ∈ S, ¬ P.Adj a x := by
    intro x hx hadj
    obtain ⟨hxR, hxC⟩ := Finset.mem_sdiff.mp (hTsub (hST hx))
    exact hxC (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxR, hadj⟩))))
  have hnoB : ∀ x ∈ S, ¬ P.Adj b x := by
    intro x hx hadj
    obtain ⟨hxR, hxC⟩ := Finset.mem_sdiff.mp (hTsub (hST hx))
    exact hxC (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxR, hadj⟩))))
  refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact (Finset.mem_sdiff.mp (hTsub (hST hx))).1
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact (hxy rfl).elim
    · exact hnab
    · exact hnoA y hy
    · exact fun h => hnab h.symm
    · exact (hxy rfl).elim
    · exact hnoB y hy
    · exact fun h => hnoA x hx h.symm
    · exact fun h => hnoB x hx h.symm
    · exact hSi hx hy hxy
  · have haT : a ∉ insert b S := by simp [hab, haS]
    rw [Finset.card_insert_of_notMem haT, Finset.card_insert_of_notMem hbS, hSc]

/-- A resource-efficient residual bridge using the known R(3,6)<=18 bound.
Two nonadjacent F-active survivors will supply its low bare-degree vertices. -/
theorem residual_eight_from_two_bare_degrees {n : ℕ}
    (hbik : Bikov) (h18 : Ramsey18)
    (G : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4)
    (R : Finset (Fin n)) (hRc : R.card = 27)
    (hdeg : ∀ w ∈ R, (R.filter (G.Adj w)).card ≤ 7)
    (v w : Fin n) (hv : v ∈ R) (hw : w ∈ R)
    (hvw : v ≠ w) (hnvw : ¬ G.Adj v w)
    (hbare : (R.filter (fun u => G.Adj v u ∧
      ¬ ∃ z, G.Adj v z ∧ G.Adj u z)).card ≤ 3)
    (hbareW : (R.filter (fun u => G.Adj w u ∧
      ¬ ∃ z, G.Adj w z ∧ G.Adj u z)).card ≤ 3) :
    ∃ S : Finset (Fin n), S ⊆ R ∧ S.card = 8 ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) := by
  classical
  let Q : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ R ∧ y ∈ R ∧ G.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.2.2⟩ }
  have hQ4 : Q.CliqueFree 4 := by
    intro K hK
    exact hG4 K ⟨fun _ hx _ hy hxy => (hK.1 hx hy hxy).2.2, hK.2⟩
  have hQdeg : ∀ w, (univ.filter (Q.Adj w)).card ≤ 7 := by
    intro w
    by_cases hw : w ∈ R
    · have he : univ.filter (Q.Adj w) = R.filter (G.Adj w) := by
        ext x
        simp [Q, hw]
      rw [he]
      exact hdeg w hw
    · have he : univ.filter (Q.Adj w) = ∅ := by
        ext x
        simp [Q, hw]
      simp [he]
  have hnQ : ¬ Q.Adj v w := fun h => hnvw h.2.2
  obtain ⟨c, hsym, hcolor, hstar, hstarW⟩ :=
    pair_monochromatic_coloring hbik Q hQ4 (by convert hQdeg) v w hvw hnQ
  let P : SimpleGraph (Fin n) := {
    Adj := fun x y => Q.Adj x y ∧
      (c x y = false ∨ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim
      (fun hc => Or.inl ((hsym y x).trans hc))
      (fun hn => Or.inr (fun ⟨z, hyz, hxz⟩ => hn ⟨z, hxz, hyz⟩))⟩⟩
    loopless := ⟨fun _ h => Q.irrefl h.1⟩ }
  have hPtf : P.CliqueFree 3 := by
    intro K hK
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hK
    have hcxy : c x y = false := hxy.2.resolve_right
      (fun hn => hn ⟨z, hxz.1.2.2, hyz.1.2.2⟩)
    have hcxz : c x z = false := hxz.2.resolve_right
      (fun hn => hn ⟨y, hxy.1.2.2, hyz.1.2.2.symm⟩)
    have hcyz : c y z = false := hyz.2.resolve_right
      (fun hn => hn ⟨x, hxy.1.2.2.symm, hxz.1.2.2.symm⟩)
    exact hcolor x y z hxy.1 hxz.1 hyz.1
      ⟨hcxy.trans hcxz.symm, hcxy.trans hcyz.symm⟩
  have hPdeg : (R.filter (P.Adj v)).card ≤ 3 := by
    apply (Finset.card_le_card (show R.filter (P.Adj v) ⊆
      R.filter (fun u => G.Adj v u ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj u z) from ?_)).trans hbare
    intro u hu
    obtain ⟨huR, hpu⟩ := Finset.mem_filter.mp hu
    have hs : c v u = true := hstar u hpu.1
    have hnb : ¬ ∃ z, G.Adj v z ∧ G.Adj u z := hpu.2.resolve_left (by simp [hs])
    exact Finset.mem_filter.mpr ⟨huR, hpu.1.2.2, hnb⟩
  have hPdegW : (R.filter (P.Adj w)).card ≤ 3 := by
    apply (Finset.card_le_card (show R.filter (P.Adj w) ⊆
      R.filter (fun u => G.Adj w u ∧ ¬ ∃ z, G.Adj w z ∧ G.Adj u z) from ?_)).trans hbareW
    intro u hu
    obtain ⟨huR, hpu⟩ := Finset.mem_filter.mp hu
    have hs : c w u = true := hstarW u hpu.1
    have hnb : ¬ ∃ z, G.Adj w z ∧ G.Adj u z := hpu.2.resolve_left (by simp [hs])
    exact Finset.mem_filter.mpr ⟨huR, hpu.1.2.2, hnb⟩
  have hnP : ¬ P.Adj v w := fun h => hnvw h.1.2.2
  obtain ⟨S, hSR, hSi, hSc⟩ :=
    independent_eight_of_two_low_degrees h18 P hPtf R hRc v w hv hw hvw hnP
      (by convert hPdeg) (by convert hPdegW)
  have htrue : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x y = true := by
    intro x hx y hy hxy
    cases he : c x y
    · exact (hSi hx hy hxy.ne ⟨⟨hSR hx, hSR hy, hxy⟩, Or.inl he⟩).elim
    · rfl
  refine ⟨S, hSR, hSc, ?_, ?_⟩
  · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
    exact hcolor x y z ⟨hSR hx, hSR hy, hxy⟩ ⟨hSR hx, hSR hz, hxz⟩
      ⟨hSR hy, hSR hz, hyz⟩
      ⟨(htrue x hx y hy hxy).trans (htrue x hx z hz hxz).symm,
        (htrue x hx y hy hxy).trans (htrue y hy z hz hyz).symm⟩
  · intro x hx y hy hxy
    by_contra hn
    exact hSi hx hy hxy.ne ⟨⟨hSR hx, hSR hy, hxy⟩, Or.inr hn⟩

end Erdos151Pair


/- Clique-transversal assembly helpers for the exact H4.R1.H3 obligation.
The clique-transversal helpers are reused from its existing reduction.
The retention and residual-extension lemmas are supplied in the final assembly below. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos151Closing

theorem active_core_bare_degree_le_three {n : ℕ} (G F : SimpleGraph (Fin n))
    (hFG : F ≤ G)
    (hdegG : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hdegF : ∀ v, (∃ u, F.Adj v u) → 8 ≤ (univ.filter (F.Adj v)).card)
    (hcommon : ∀ v u, F.Adj v u →
      2 ≤ (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (v : Fin n) (hv : ∃ u, F.Adj v u) :
    (univ.filter (fun u => G.Adj v u ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj u z)).card ≤ 3 := by
  let A := univ.filter (F.Adj v)
  let B := univ.filter (fun u => G.Adj v u ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj u z)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have hfu : F.Adj v u := (Finset.mem_filter.mp huA).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hcommon v u hfu))
    have hp := (Finset.mem_filter.mp hz).2
    exact (Finset.mem_filter.mp huB).2.2 ⟨z, hFG hp.1, hFG hp.2⟩
  have hsub : A ∪ B ⊆ univ.filter (G.Adj v) := by
    intro u hu
    rcases Finset.mem_union.mp hu with ha | hb
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp ha).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
  have hsum : A.card + B.card ≤ 11 := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact (Finset.card_le_card hsub).trans (hdegG v)
  have ha : 8 ≤ A.card := hdegF v hv
  change B.card ≤ 3
  omega

private lemma transversal_le_of_free (G : SimpleGraph (Fin 53))
    (B : Finset (Fin 53)) (hB : 12 ≤ B.card)
    (hfree : ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    G.cliqueTransversalNumber ≤ 53 - 12 := by
  classical
  have hT : G.IsCliqueTransversal (Finset.univ \ B) := by
    intro K hK
    by_contra h
    apply hfree K hK
    intro x hx
    by_contra hxB
    exact h ⟨x, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩⟩
  have hm : (Finset.univ \ B).card ∈
      {j : ℕ | ∃ T : Finset (Fin 53), G.IsCliqueTransversal T ∧ T.card = j} :=
    ⟨_, hT, rfl⟩
  have hs := Nat.sInf_le hm
  change G.cliqueTransversalNumber ≤ (Finset.univ \ B).card at hs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)] at hs
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  omega

private lemma close_from_residual_8 (G : SimpleGraph (Fin 53))
    (Anch D S : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hAc : Anch.card = 4) (hAD : Anch ⊆ D)
    (hcov : ∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D)
    (hP : ∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hself : ∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w)
    (hSD : S ⊆ univ \ D) (hSc : S.card = 8)
    (hStf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (hStri : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) :
    cliqueTransversalNumber G ≤ 53 - 12 := by
  classical
  have hdisj : Disjoint Anch S := by
    rw [Finset.disjoint_left]
    intro x hxA hxS
    exact (Finset.mem_sdiff.mp (hSD hxS)).2 (hAD hxA)
  refine transversal_le_of_free G (Anch ∪ S) ?_ ?_
  · rw [Finset.card_union_of_disjoint hdisj, hAc, hSc]
  · intro K hK hKsub
    have hnot3 : K.card < 3 := by
      by_contra hge3
      push Not at hge3
      obtain ⟨t, htK, htc⟩ := Finset.exists_subset_card_eq hge3
      have hcl : G.IsNClique 3 t := ⟨fun _ hx _ hy hxy => hK.1.1 (htK hx) (htK hy) hxy, htc⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hcl
      have hx : x ∈ Anch ∪ S := hKsub (htK (by simp))
      have hy : y ∈ Anch ∪ S := hKsub (htK (by simp))
      have hz : z ∈ Anch ∪ S := hKsub (htK (by simp))
      have mem_I : ∀ w ∈ Anch, ∀ u ∈ Anch ∪ S, G.Adj w u → u ∈ I w := by
        intro w hw u hu hwu
        rcases Finset.mem_union.mp hu with huA | huS
        · exact hself w hw u huA hwu
        · by_contra huI
          exact (Finset.mem_sdiff.mp (hSD huS)).2 (hcov w hw u hwu huI)
      rcases Finset.mem_union.mp hx with hxA | hxS
      · exact hind x hxA y (mem_I x hxA y hy hxy) z (mem_I x hxA z hz hxz) hyz
      · rcases Finset.mem_union.mp hy with hyA | hyS
        · exact hind y hyA x (mem_I y hyA x hx hxy.symm) z (mem_I y hyA z hz hyz) hxz
        · rcases Finset.mem_union.mp hz with hzA | hzS
          · exact hind z hzA x (mem_I z hzA x hx hxz.symm) y (mem_I z hzA y hy hyz.symm) hxy
          · exact hStf x hxS y hyS z hzS ⟨hxy, hxz, hyz⟩
    have hcard2 : K.card = 2 := by have := hK.2; omega
    obtain ⟨x, y, hxy_ne, hKeq⟩ := Finset.card_eq_two.mp hcard2
    have hxK : x ∈ K := by simp [hKeq]
    have hyK : y ∈ K := by simp [hKeq]
    have hxy : G.Adj x y := hK.1.1 hxK hyK hxy_ne
    have htri : ∃ z, G.Adj x z ∧ G.Adj y z := by
      have hx := hKsub hxK
      have hy := hKsub hyK
      have mem_I : ∀ w ∈ Anch, ∀ u ∈ Anch ∪ S, G.Adj w u → u ∈ I w := by
        intro w hw u hu hwu
        rcases Finset.mem_union.mp hu with huA | huS
        · exact hself w hw u huA hwu
        · by_contra huI
          exact (Finset.mem_sdiff.mp (hSD huS)).2 (hcov w hw u hwu huI)
      rcases Finset.mem_union.mp hx with hxA | hxS
      · exact (hP x hxA y (mem_I x hxA y hy hxy)).2
      · rcases Finset.mem_union.mp hy with hyA | hyS
        · obtain ⟨z, hzy, hzx⟩ := (hP y hyA x (mem_I y hyA x hx hxy.symm)).2
          exact ⟨z, hzx, hzy⟩
        · exact hStri x hxS y hyS hxy
    obtain ⟨z, hxz, hyz⟩ := htri
    have hzK : z ∉ K := by
      intro hz
      simp only [hKeq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hxz
      · exact G.irrefl hyz
    have hcl' : G.IsClique (↑(insert z K) : Set (Fin 53)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, hKeq, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hxz.symm
      · exact hyz.symm
      · exact hxz
      · exact (hab rfl).elim
      · exact hxy
      · exact hyz
      · exact hxy.symm
      · exact (hab rfl).elim
    have hsub : K ⊆ insert z K := Finset.subset_insert z K
    have heq := hK.1.2 hcl' hsub
    exact hzK (heq (Finset.mem_insert_self z K))

/-- Exact interface needed from the rooted coloring argument. -/
def ResidualExtension : Prop :=
  ∀ (G : SimpleGraph (Fin 53)) (R : Finset (Fin 53)),
    G.CliqueFree 4 → R.card = 27 →
    (∀ v ∈ R, (R.filter (G.Adj v)).card ≤ 7) →
    ∀ v ∈ R,
    (R.filter (fun u => G.Adj v u ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj u z)).card ≤ 3 →
    ∃ S, S ⊆ R ∧ S.card = 8 ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)

/-- A cost-26 admissible certificate retaining one F-active vertex closes
the exact conclusion. No triangle-edge-count or Ramsey edge-count assumption is used. -/
theorem core_survives_closes (hext : ResidualExtension)
    (G F : SimpleGraph (Fin 53)) (hG4 : G.CliqueFree 4) (hFG : F ≤ G)
    (hdegG : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hdegF : ∀ v, (∃ u, F.Adj v u) → 8 ≤ (univ.filter (F.Adj v)).card)
    (hcommon : ∀ v u, F.Adj v u →
      2 ≤ (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (A D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hAc : A.card = 4) (hDc : D.card = 26) (hAD : A ⊆ D)
    (hcov : ∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D)
    (hP : ∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hself : ∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w)
    (hdegR : ∀ v ∈ univ \ D, ((univ \ D).filter (G.Adj v)).card ≤ 7)
    (v : Fin 53) (hvD : v ∉ D) (hvF : ∃ u, F.Adj v u) :
    cliqueTransversalNumber G ≤ 53 - 12 := by
  have hRc : (univ \ D).card = 27 := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hDc]
  have hbare := active_core_bare_degree_le_three G F hFG hdegG hdegF hcommon v hvF
  have hbareR : ((univ \ D).filter (fun u => G.Adj v u ∧
      ¬ ∃ z, G.Adj v z ∧ G.Adj u z)).card ≤ 3 := by
    apply le_trans (card_le_card ?_) hbare
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  obtain ⟨S, hSR, hSc, hStf, hSsup⟩ := hext G (univ \ D) hG4 hRc hdegR
    v (mem_sdiff.mpr ⟨mem_univ _, hvD⟩) hbareR
  exact close_from_residual_8 G A D S I hAc hAD hcov hP hind hself
    hSR hSc hStf hSsup

def ResidualPairExtension : Prop :=
  ∀ (G : SimpleGraph (Fin 53)) (R : Finset (Fin 53)),
    G.CliqueFree 4 → R.card = 27 →
    (∀ v ∈ R, (R.filter (G.Adj v)).card ≤ 7) →
    ∀ v ∈ R, ∀ w ∈ R, v ≠ w → ¬ G.Adj v w →
    (R.filter (fun u => G.Adj v u ∧ ¬ ∃ z, G.Adj v z ∧ G.Adj u z)).card ≤ 3 →
    (R.filter (fun u => G.Adj w u ∧ ¬ ∃ z, G.Adj w z ∧ G.Adj u z)).card ≤ 3 →
    ∃ S, S ⊆ R ∧ S.card = 8 ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)

theorem core_pair_survives_closes (hext : ResidualPairExtension)
    (G F : SimpleGraph (Fin 53)) (hG4 : G.CliqueFree 4) (hFG : F ≤ G)
    (hdegG : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hdegF : ∀ v, (∃ u, F.Adj v u) → 8 ≤ (univ.filter (F.Adj v)).card)
    (hcommon : ∀ v u, F.Adj v u →
      2 ≤ (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (A D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hAc : A.card = 4) (hDc : D.card = 26) (hAD : A ⊆ D)
    (hcov : ∀ w ∈ A, ∀ x, G.Adj w x → x ∉ I w → x ∈ D)
    (hP : ∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hself : ∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w)
    (hdegR : ∀ v ∈ univ \ D, ((univ \ D).filter (G.Adj v)).card ≤ 7)
    (v w : Fin 53) (hvD : v ∉ D) (hwD : w ∉ D) (hvw : v ≠ w) (hvwG : ¬ G.Adj v w)
    (hvF : ∃ u, F.Adj v u) (hwF : ∃ u, F.Adj w u) :
    cliqueTransversalNumber G ≤ 53 - 12 := by
  have hRc : (univ \ D).card = 27 := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hDc]
  have bareR (a : Fin 53) (ha : ∃ u, F.Adj a u) :
      ((univ \ D).filter (fun u => G.Adj a u ∧
        ¬ ∃ z, G.Adj a z ∧ G.Adj u z)).card ≤ 3 := by
    have hb := active_core_bare_degree_le_three G F hFG hdegG hdegF hcommon a ha
    apply le_trans (card_le_card ?_) hb
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  obtain ⟨S, hSR, hSc, hStf, hSsup⟩ := hext G (univ \ D) hG4 hRc hdegR
    v (mem_sdiff.mpr ⟨mem_univ _, hvD⟩) w (mem_sdiff.mpr ⟨mem_univ _, hwD⟩)
    hvw hvwG (bareR v hvF) (bareR w hwF)
  exact close_from_residual_8 G A D S I hAc hAD hcov hP hind hself
    hSR hSc hStf hSsup

end Erdos151Closing


open Finset SimpleGraph
open scoped Classical
namespace Erdos151PairAssembly

def PairRetentionResult {n : ℕ} (G F : SimpleGraph (Fin n)) : Prop :=
  ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
    A.card = 4 ∧ D.card ≤ 26 ∧ Erdos151AnchorPair.Admissible G A D I ∧
    ∃ v w, v ≠ w ∧ ¬ G.Adj v w ∧ v ∉ D ∧ w ∉ D ∧
      (∃ u, F.Adj v u) ∧ ∃ u, F.Adj w u

private lemma r34_and_triple_in_8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (w : Fin n) (P : Finset (Fin n))
    (hP : P ⊆ Finset.univ.filter (G.Adj w)) (h8 : 8 ≤ P.card)
    (halpha : ∀ I : Finset (Fin n), I ⊆ P →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 3) :
    P.card = 8 ∧ ∀ v ∈ P, ∃ I : Finset (Fin n), I ⊆ P ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 ∧ v ∈ I := by
  classical
  have noTri (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ P)
      (z : Fin n) (hz : z ∈ P) (hxy : G.Adj x y) (hxz : G.Adj x z)
      (hyz : G.Adj y z) : False := by
    have hwx := (Finset.mem_filter.mp (hP hx)).2
    have hwy := (Finset.mem_filter.mp (hP hy)).2
    have hwz := (Finset.mem_filter.mp (hP hz)).2
    have hwN : w ∉ ({x, y, z} : Finset (Fin n)) := by
      simp [hwx.ne, hwy.ne, hwz.ne]
    have hxN : x ∉ ({y, z} : Finset (Fin n)) := by simp [hxy.ne, hxz.ne]
    have hyN : y ∉ ({z} : Finset (Fin n)) := by simp [hyz.ne]
    apply hG ({w, x, y, z} : Finset (Fin n))
    constructor
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
    · rw [Finset.card_insert_of_notMem hwN, Finset.card_insert_of_notMem hxN,
        Finset.card_insert_of_notMem hyN]
      simp
  let N (S : Finset (Fin n)) (a : Fin n) := S.filter (G.Adj a)
  let M (S : Finset (Fin n)) (a : Fin n) := S.erase a \ N S a
  have memN (S : Finset (Fin n)) (a x : Fin n) :
      x ∈ N S a ↔ x ∈ S ∧ G.Adj a x := Finset.mem_filter
  have memM (S : Finset (Fin n)) (a x : Fin n) :
      x ∈ M S a ↔ x ∈ S ∧ x ≠ a ∧ ¬ G.Adj a x := by
    constructor
    · intro h
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp he
      exact ⟨hs, hne, fun hadj => hn ((memN S a x).mpr ⟨hs, hadj⟩)⟩
    · rintro ⟨hs, hne, hn⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, fun h => hn ((memN S a x).mp h).2⟩
  have cardM (S : Finset (Fin n)) (a : Fin n) (ha : a ∈ S) :
      (M S a).card = S.card - 1 - (N S a).card := by
    have hsub : N S a ⊆ S.erase a := by
      intro x hx
      obtain ⟨hxS, hax⟩ := (memN S a x).mp hx
      exact Finset.mem_erase.mpr ⟨hax.ne.symm, hxS⟩
    change (S.erase a \ N S a).card = _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem ha]
  have indN (S : Finset (Fin n)) (hSP : S ⊆ P) (a : Fin n) (ha : a ∈ S) :
      ∀ x ∈ N S a, ∀ y ∈ N S a, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxS, hax⟩ := (memN S a x).mp hx
    obtain ⟨hyS, hay⟩ := (memN S a y).mp hy
    exact noTri a (hSP ha) x (hSP hxS) y (hSP hyS) hax hay hxy
  have noEdge (S : Finset (Fin n)) (hSP : S ⊆ P) (h3 : 3 ≤ S.card) :
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hn
    have adj (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S)
        (hxy : x ≠ y) : G.Adj x y := by
      by_contra h
      exact hn ⟨x, hx, y, hy, hxy, h⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hp : ({x, y} : Finset (Fin n)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hx
      · exact hy
    have hr : 0 < (S \ ({x, y} : Finset (Fin n))).card := by
      rw [Finset.card_sdiff_of_subset hp, Finset.card_pair hxy]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hr
    obtain ⟨hzS, hzN⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hzN (by simp [h])
    have hzy : z ≠ y := fun h => hzN (by simp [h])
    exact noTri x (hSP hx) y (hSP hy) z (hSP hzS)
      (adj x hx y hy hxy) (adj x hx z hzS hzx.symm) (adj y hy z hzS hzy.symm)
  have triple (S : Finset (Fin n)) (hSP : S ⊆ P) (a : Fin n) (ha : a ∈ S)
      (hm : 3 ≤ (M S a).card) :
      ∃ I : Finset (Fin n), I ⊆ S ∧
        (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 ∧ a ∈ I := by
    have hMS : M S a ⊆ S := fun x hx => ((memM S a x).mp hx).1
    obtain ⟨x, hx, y, hy, hxy, hnot⟩ := noEdge (M S a) (fun u hu => hSP (hMS hu)) hm
    obtain ⟨hxS, hxa, hax⟩ := (memM S a x).mp hx
    obtain ⟨hyS, hya, hay⟩ := (memM S a y).mp hy
    have hxa' : ¬ G.Adj x a := fun h => hax h.symm
    have hya' : ¬ G.Adj y a := fun h => hay h.symm
    have hyx : ¬ G.Adj y x := fun h => hnot h.symm
    refine ⟨{a, x, y}, ?_, ?_, ?_, by simp⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hxS
      · exact hyS
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | assumption | exact (fun h => G.irrefl h)
    · have hn : a ∉ ({x, y} : Finset (Fin n)) := by simp [hxa.symm, hya.symm]
      rw [Finset.card_insert_of_notMem hn, Finset.card_pair hxy]
  have six (S : Finset (Fin n)) (hSP : S ⊆ P) (h6 : 6 ≤ S.card) :
      ∃ I : Finset (Fin n), I ⊆ S ∧
        (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    by_cases hn : 3 ≤ (N S a).card
    · obtain ⟨I, hIN, hIc⟩ := Finset.exists_subset_card_eq hn
      refine ⟨I, fun x hx => ((memN S a x).mp (hIN hx)).1, ?_, hIc⟩
      intro x hx y hy
      exact indN S hSP a ha x (hIN hx) y (hIN hy)
    · have hc := cardM S a ha
      obtain ⟨I, hi, hind, hic, _⟩ := triple S hSP a ha (by omega)
      exact ⟨I, hi, hind, hic⟩
  have sumConst (S : Finset (Fin n)) (j : ℕ) :
      Finset.sum S (fun _ => j) = S.card * j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih,
        Nat.add_mul, Nat.one_mul, Nat.add_comm j]
  have parity (S : Finset (Fin n)) :
      ∃ k : ℕ, Finset.sum S (fun x => (N S x).card) = 2 * k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨k, hk⟩ := ih
      have step (x : Fin n) : (N (insert a T) x).card =
          (N T x).card + (if G.Adj a x then 1 else 0) := by
        have hn : a ∉ T.filter (G.Adj x) := fun h => ha (Finset.mem_filter.mp h).1
        change ((insert a T).filter (G.Adj x)).card = (T.filter (G.Adj x)).card + _
        by_cases hax : G.Adj a x
        · have hxa := hax.symm
          have he : (insert a T).filter (G.Adj x) = insert a (T.filter (G.Adj x)) := by
            simp [Finset.filter_insert, hxa]
          rw [he, Finset.card_insert_of_notMem hn, if_pos hax]
        · have hxa : ¬ G.Adj x a := fun h => hax h.symm
          simp [Finset.filter_insert, hxa, hax]
      have hself : (N (insert a T) a).card = (N T a).card := by
        have hna : ¬ G.Adj a a := fun h => G.irrefl h
        simpa [hna] using step a
      have hcount : Finset.sum T (fun x => if G.Adj a x then (1 : ℕ) else 0) =
          (N T a).card := by
        calc
          _ = Finset.sum (N T a) (fun _ => (1 : ℕ)) := by
            change _ = Finset.sum (T.filter (G.Adj a)) (fun _ => (1 : ℕ))
            rw [Finset.sum_filter]
          _ = _ := by rw [sumConst, Nat.mul_one]
      have hsum : Finset.sum T (fun x => (N (insert a T) x).card) =
          Finset.sum T (fun x => (N T x).card) + (N T a).card := by
        calc
          _ = Finset.sum T (fun x => (N T x).card + (if G.Adj a x then 1 else 0)) :=
            Finset.sum_congr rfl (fun x _ => step x)
          _ = _ := by rw [Finset.sum_add_distrib, hcount]
      refine ⟨k + (N T a).card, ?_⟩
      rw [Finset.sum_insert ha, hself, hsum, hk]
      omega
  have hcard : P.card = 8 := by
    by_contra hne
    obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ P.card)
    have hdeg (a : Fin n) (ha : a ∈ Q) : (N Q a).card = 3 := by
      have hu : (N Q a).card ≤ 3 :=
        halpha (N Q a) (fun x hx => hQP ((memN Q a x).mp hx).1) (indN Q hQP a ha)
      by_contra hne'
      have hM := cardM Q a ha
      have hm : 6 ≤ (M Q a).card := by omega
      have hMP : M Q a ⊆ P := fun x hx => hQP ((memM Q a x).mp hx).1
      obtain ⟨I, hIM, hind, hIc⟩ := six (M Q a) hMP hm
      have hna : a ∉ I := fun h => ((memM Q a a).mp (hIM h)).2.1 rfl
      have hsub : insert a I ⊆ P := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hQP ha
        · exact hMP (hIM hx)
      have hIind : ∀ x ∈ insert a I, ∀ y ∈ insert a I, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hx' | hx
        · rcases Finset.mem_insert.mp hy with hy' | hy
          · rw [hx', hy'] at hxy
            exact G.irrefl hxy
          · rw [hx'] at hxy
            exact ((memM Q a y).mp (hIM hy)).2.2 hxy
        · rcases Finset.mem_insert.mp hy with hy' | hy
          · rw [hy'] at hxy
            exact ((memM Q a x).mp (hIM hx)).2.2 hxy.symm
          · exact hind x hx y hy hxy
      have hb := halpha (insert a I) hsub hIind
      rw [Finset.card_insert_of_notMem hna, hIc] at hb
      omega
    have hsum : Finset.sum Q (fun x => (N Q x).card) = 27 := by
      calc
        _ = Finset.sum Q (fun _ => (3 : ℕ)) := Finset.sum_congr rfl hdeg
        _ = _ := by rw [sumConst, hQ]
    obtain ⟨k, hk⟩ := parity Q
    omega
  refine ⟨hcard, ?_⟩
  intro v hv
  have hu : (N P v).card ≤ 3 :=
    halpha (N P v) (fun x hx => ((memN P v x).mp hx).1)
      (indN P (fun _ hx => hx) v hv)
  have hm := cardM P v hv
  exact triple P (fun _ hx => hx) v hv (by omega)


private theorem h12_positive_dense_link {n : ℕ} (F : SimpleGraph (Fin n))
    (he : ∃ b x, F.Adj b x)
    (hsey : 3 * (∑ v : Fin n, (univ.filter (F.Adj v)).card) ≤
      ∑ v : Fin n, ∑ u ∈ univ.filter (F.Adj v),
        (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card) :
    ∃ b : Fin n, (∃ x, F.Adj b x) ∧
      3 * (univ.filter (F.Adj b)).card ≤
        ∑ u ∈ univ.filter (F.Adj b),
          (univ.filter (fun z => F.Adj b z ∧ F.Adj u z)).card := by
  classical
  let a (v : Fin n) := 3 * (univ.filter (F.Adj v)).card
  let c (v : Fin n) := ∑ u ∈ univ.filter (F.Adj v),
    (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card
  by_contra hn
  have hlt (v : Fin n) (hv : ∃ x, F.Adj v x) : c v < a v := by
    have hnot : ¬ a v ≤ c v := fun h => hn ⟨v, hv, h⟩
    omega
  have hle (v : Fin n) : c v ≤ a v := by
    by_cases hv : ∃ x, F.Adj v x
    · exact (hlt v hv).le
    · have hz : univ.filter (F.Adj v) = (∅ : Finset (Fin n)) := by
        ext x
        have hx : ¬ F.Adj v x := fun h => hv ⟨x, h⟩
        simp [hx]
      simp [a, c, hz]
  obtain ⟨b, x, hbx⟩ := he
  have hs : (∑ v : Fin n, c v) < ∑ v : Fin n, a v :=
    Finset.sum_lt_sum (fun v _ => hle v) ⟨b, Finset.mem_univ b, hlt b ⟨x, hbx⟩⟩
  rw [Finset.mul_sum] at hsey
  exact (not_lt_of_ge (show (∑ v : Fin n, a v) ≤ ∑ v : Fin n, c v from hsey)) hs


private theorem h12_no_star_weight_bound {n : ℕ} (G F : SimpleGraph (Fin n))
    (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hnostar : let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let q (b x : Fin n) := (univ.filter (G.Adj x)).card - 1 - d b x -
        (if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0)
      ¬ ∃ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) ∧ L ⊆ J ∧ L.card = 3 ∧
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
        1 + ((univ.filter (G.Adj b)) \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26) :
    let N (x : Fin n) := univ.filter (G.Adj x)
    let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
    let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
    let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
    ∀ (b : Fin n) (J L : Finset (Fin n)),
      J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6 := by
  classical
  intro N d r w b J L hJ hL hLc hJi
  let q (v x : Fin n) := (N x).card - 1 - d v x - r v x
  have hJb : J ⊆ N b := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp (hJ hx)).2⟩
  have hterm (x : Fin n) (hx : x ∈ L) : q b x + w b x = 6 := by
    have hbx : F.Adj b x := (Finset.mem_filter.mp (hJ (hL hx))).2
    have hlow : 8 ≤ (N x).card := by
      have hsub : univ.filter (F.Adj x) ⊆ N x := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG (Finset.mem_filter.mp hz).2⟩
      exact (hf x b hbx.symm).trans (Finset.card_le_card hsub)
    have hu : (N x).card ≤ 11 := hd x
    have hmin : 2 ≤ d b x := by
      have hsub : (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)) ⊆
          univ.filter (fun z => G.Adj b z ∧ G.Adj x z) := by
        intro z hz
        obtain ⟨hbz, hxz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hbz, hFG hxz⟩
      exact (ht b x hbx).trans (Finset.card_le_card hsub)
    have hmax : d b x ≤ (N x).card - 1 := by
      have hbN : b ∈ N x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hbx.symm⟩
      have hsub : (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)) ⊆ (N x).erase b := by
        intro z hz
        obtain ⟨hbz, hxz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_erase.mpr ⟨hbz.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hbN] at hc
      exact hc
    have hrange : 4 ≤ d b x + r b x ∧ 1 + d b x + r b x ≤ (N x).card := by
      by_cases h4 : d b x ≤ 4
      · have hr : r b x = 2 := if_pos h4
        rw [hr]
        omega
      · by_cases h6 : d b x ≤ 6
        · have hr : r b x = 1 := (if_neg h4).trans (if_pos h6)
          rw [hr]
          omega
        · have hr : r b x = 0 := (if_neg h4).trans (if_neg h6)
          rw [hr]
          omega
    change ((N x).card - 1 - d b x - r b x) +
      ((11 - (N x).card) + (d b x + r b x - 4)) = 6
    obtain ⟨hrlo, hrhi⟩ := hrange
    omega
  have hs : (∑ x ∈ L, q b x) + (∑ x ∈ L, w b x) = 18 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ L, (6 : ℕ) := Finset.sum_congr rfl hterm
      _ = 18 := by simp [hLc]
  have hsub : J \ L ⊆ N b := fun x hx => hJb (Finset.mem_sdiff.mp hx).1
  have hbase : (N b \ (J \ L)).card = (N b).card - (J.card - 3) := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hL, hLc]
  have hfail : ¬ (1 + (N b \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26) := by
    intro hb
    apply hnostar
    exact ⟨b, J, L, hJ, hL, hLc, hJi, hb⟩
  rw [hbase] at hfail
  have hJle := Finset.card_le_card hJb
  have hLle := Finset.card_le_card hL
  have hble : (N b).card ≤ 11 := hd b
  omega

private theorem h12_weighted_three_count {α : Type*} [DecidableEq α]
    (J : Finset α) (w : α → ℕ) (P : α → Prop) [DecidablePred P]
    (hJ : 4 ≤ J.card) (hpos : ∀ x ∈ J, P x → 1 ≤ w x)
    (hbound : ∀ L : Finset α, L ⊆ J → L.card = 3 → J.card + (∑ x ∈ L, w x) ≤ 6) :
    J.card + (J.filter P).card ≤ 6 := by
  classical
  let B := J.filter P
  have hBJ : B ⊆ J := fun _ hx => (Finset.mem_filter.mp hx).1
  have hmass (T : Finset α) (hTB : T ⊆ B) : T.card ≤ ∑ x ∈ T, w x := by
    calc
      T.card = ∑ _x ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ T, w x := Finset.sum_le_sum (fun x hx =>
        hpos x (hBJ (hTB hx)) (Finset.mem_filter.mp (hTB hx)).2)
  have hBsmall : B.card < 3 := by
    by_contra hn
    obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ B.card)
    have h₁ := hbound T (fun x hx => hBJ (hTB hx)) hTc
    have h₂ := hmass T hTB
    omega
  have hspace : 3 - B.card ≤ (J \ B).card := by
    rw [Finset.card_sdiff_of_subset hBJ]
    omega
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hspace
  have hdisj : Disjoint B R := Finset.disjoint_left.mpr (fun _ hb hr =>
    (Finset.mem_sdiff.mp (hR hr)).2 hb)
  have hsub : B ∪ R ⊆ J := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun hb => hBJ hb)
      (fun hr => (Finset.mem_sdiff.mp (hR hr)).1)
  have hc : (B ∪ R).card = 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hRc]
    omega
  have hsum : (∑ x ∈ B, w x) ≤ ∑ x ∈ B ∪ R, w x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl hx)
    · intro x hx hnx
      exact Nat.zero_le _
  have h₁ := hbound (B ∪ R) hsub hc
  have h₂ := hmass B (fun _ hx => hx)
  change J.card + B.card ≤ 6
  omega

private theorem h12_link_discharge {n : ℕ} (F : SimpleGraph (Fin n))
    (ht : ∀ b u, F.Adj b u →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj u z)).card)
    (hlocal : let C (b u : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj u z)
      ∀ b u, F.Adj b u → 4 ≤ (C b u).card →
        (C b u).card + ((C b u).filter (fun z => 3 ≤ (C b z).card)).card ≤ 6) :
    let U (b : Fin n) := univ.filter (F.Adj b)
    let C (b u : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj u z)
    ∀ b, (∑ u ∈ U b, (C b u).card) ≤ 3 * (U b).card ∧
      ((∑ u ∈ U b, (C b u).card) = 3 * (U b).card →
        ∀ u ∈ U b,
          ((C b u).card = 2 → ∀ z ∈ C b u, 4 ≤ (C b z).card) ∧
          (4 ≤ (C b u).card →
            ((C b u).filter (fun z => (C b z).card = 2)).card = 2 * ((C b u).card - 3))) := by
  classical
  intro U C b
  let V := U b
  let K (u : Fin n) := C b u
  let d (u : Fin n) := (K u).card
  let L := V.filter (fun u => d u = 2)
  let H := V.filter (fun u => 4 ≤ d u)
  let q (u : Fin n) := ((K u).filter (fun z => d z = 2)).card
  let r (u : Fin n) := ((K u).filter (fun z => 3 ≤ d z)).card
  let g (z : Fin n) := ((K z).filter (fun u => u ∈ H)).card
  have hmem (u z : Fin n) : z ∈ K u ↔ F.Adj b z ∧ F.Adj u z := by
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hV (u : Fin n) (hu : u ∈ V) : F.Adj b u :=
    (Finset.mem_filter.mp hu).2
  have hKV (u : Fin n) : K u ⊆ V := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hmem u z).mp hz).1⟩
  have hdeg (u : Fin n) (hu : u ∈ V) : 2 ≤ d u := ht b u (hV u hu)
  have hL (u : Fin n) (hu : u ∈ L) : u ∈ V ∧ d u = 2 := Finset.mem_filter.mp hu
  have hH (u : Fin n) (hu : u ∈ H) : u ∈ V ∧ 4 ≤ d u := Finset.mem_filter.mp hu
  have hsym (u z : Fin n) (hu : u ∈ V) (hz : z ∈ V) :
      z ∈ K u ↔ u ∈ K z := by
    constructor
    · intro hzK
      exact (hmem z u).mpr ⟨hV u hu, ((hmem u z).mp hzK).2.symm⟩
    · intro huK
      exact (hmem u z).mpr ⟨hV z hz, ((hmem z u).mp huK).2.symm⟩
  have hpart (u : Fin n) : q u + r u = d u := by
    let A := (K u).filter (fun z => d z = 2)
    let B := (K u).filter (fun z => 3 ≤ d z)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr (by
      intro z ha hb
      have ha' : d z = 2 := (Finset.mem_filter.mp ha).2
      have hb' : 3 ≤ d z := (Finset.mem_filter.mp hb).2
      omega)
    have hAB : A ∪ B = K u := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with ha | hb
        · exact (Finset.mem_filter.mp ha).1
        · exact (Finset.mem_filter.mp hb).1
      · intro hz
        have hz2 := hdeg z (hKV u hz)
        by_cases he : d z = 2
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz, he⟩))
        · have hz3 : 3 ≤ d z := by omega
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz, hz3⟩))
    change A.card + B.card = (K u).card
    rw [← Finset.card_union_of_disjoint hdisj, hAB]
  have hqlo (u : Fin n) (hu : u ∈ H) : 2 * (d u - 3) ≤ q u := by
    obtain ⟨huV, hu4⟩ := hH u hu
    have hloc : d u + r u ≤ 6 := hlocal b u (hV u huV) hu4
    have hp := hpart u
    omega
  have hgle (z : Fin n) (hz : z ∈ L) : g z ≤ 2 := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun u => u ∈ H) (K z))
    change g z ≤ d z at hle
    rw [(hL z hz).2] at hle
    exact hle
  have hrow (u : Fin n) : q u = (∑ z ∈ L, (if z ∈ K u then (1 : ℕ) else 0)) := by
    have he : (K u).filter (fun z => d z = 2) = L.filter (fun z => z ∈ K u) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzK, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hKV u hzK, hz2⟩, hzK⟩
      · intro hz
        obtain ⟨hzL, hzK⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzK, (hL z hzL).2⟩
    rw [← Finset.sum_filter]
    change ((K u).filter (fun z => d z = 2)).card =
      (∑ _z ∈ L.filter (fun z => z ∈ K u), (1 : ℕ))
    rw [he]
    simp
  have hcol (z : Fin n) (hz : z ∈ L) :
      (∑ u ∈ H, (if z ∈ K u then (1 : ℕ) else 0)) = g z := by
    have he : H.filter (fun u => z ∈ K u) = (K z).filter (fun u => u ∈ H) := by
      ext u
      constructor
      · intro hu
        obtain ⟨huH, hzK⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨(hsym u z (hH u huH).1 (hL z hz).1).mp hzK, huH⟩
      · intro hu
        obtain ⟨huK, huH⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨huH, (hsym u z (hH u huH).1 (hL z hz).1).mpr huK⟩
    rw [← Finset.sum_filter, he]
    change (∑ _u ∈ (K z).filter (fun u => u ∈ H), (1 : ℕ)) =
      ((K z).filter (fun u => u ∈ H)).card
    simp
  have hinc : (∑ u ∈ H, q u) = (∑ z ∈ L, g z) := by
    calc
      _ = ∑ u ∈ H, ∑ z ∈ L, (if z ∈ K u then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun u _ => hrow u)
      _ = ∑ z ∈ L, ∑ u ∈ H, (if z ∈ K u then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl hcol
  have hpoint (u : Fin n) (hu : u ∈ V) :
      d u + (if d u = 2 then 1 else 0) = 3 + (if 4 ≤ d u then d u - 3 else 0) := by
    have hmin := hdeg u hu
    by_cases h2 : d u = 2 <;> by_cases h4 : 4 ≤ d u <;> simp [h2, h4] <;> omega
  have hleft : (∑ u ∈ V, (if d u = 2 then (1 : ℕ) else 0)) = L.card := by
    rw [← Finset.sum_filter]
    change (∑ _u ∈ L, (1 : ℕ)) = L.card
    simp
  have hright : (∑ u ∈ V, (if 4 ≤ d u then d u - 3 else 0)) =
      (∑ u ∈ H, (d u - 3)) := by
    rw [← Finset.sum_filter]
  have hthree : (∑ _u ∈ V, (3 : ℕ)) = 3 * V.card := by
    simp [Nat.mul_comm]
  have htwo : (∑ _z ∈ L, (2 : ℕ)) = 2 * L.card := by
    simp [Nat.mul_comm]
  have hbalance : (∑ u ∈ V, d u) + L.card = 3 * V.card + (∑ u ∈ H, (d u - 3)) := by
    calc
      _ = ∑ u ∈ V, (d u + (if d u = 2 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, hleft]
      _ = ∑ u ∈ V, (3 + (if 4 ≤ d u then d u - 3 else 0)) :=
        Finset.sum_congr rfl hpoint
      _ = _ := by rw [Finset.sum_add_distrib, hthree, hright]
  have hlo : 2 * (∑ u ∈ H, (d u - 3)) ≤ (∑ u ∈ H, q u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hqlo
  have hhi : (∑ u ∈ H, q u) ≤ 2 * L.card := by
    rw [hinc, ← htwo]
    exact Finset.sum_le_sum hgle
  constructor
  · change (∑ u ∈ V, d u) ≤ 3 * V.card
    omega
  · intro heq
    change (∑ u ∈ V, d u) = 3 * V.card at heq
    have hsumL : (∑ z ∈ L, g z) = (∑ _z ∈ L, (2 : ℕ)) := by
      rw [← hinc, htwo]
      omega
    have hsumH : (∑ u ∈ H, (2 * (d u - 3))) = (∑ u ∈ H, q u) := by
      rw [← Finset.mul_sum]
      omega
    have hg_eq (z : Fin n) (hz : z ∈ L) : g z = 2 := by
      by_contra hn
      have hlt : g z < 2 := lt_of_le_of_ne (hgle z hz) hn
      have hs : (∑ u ∈ L, g u) < (∑ _u ∈ L, (2 : ℕ)) :=
        Finset.sum_lt_sum hgle ⟨z, hz, hlt⟩
      exact (ne_of_lt hs) hsumL
    have hq_eq (u : Fin n) (hu : u ∈ H) : 2 * (d u - 3) = q u := by
      by_contra hn
      have hlt : 2 * (d u - 3) < q u := lt_of_le_of_ne (hqlo u hu) hn
      have hs : (∑ v ∈ H, (2 * (d v - 3))) < (∑ v ∈ H, q v) :=
        Finset.sum_lt_sum hqlo ⟨u, hu, hlt⟩
      exact (ne_of_lt hs) hsumH
    intro u hu
    change u ∈ V at hu
    constructor
    · intro hu2 z hz
      change d u = 2 at hu2
      change z ∈ K u at hz
      change 4 ≤ d z
      have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu, hu2⟩
      have hgu := hg_eq u huL
      by_contra hn
      have hzH : z ∉ H := fun hh => hn (hH z hh).2
      have hsub : (K u).filter (fun v => v ∈ H) ⊆ (K u).erase z := by
        intro v hv
        obtain ⟨hvK, hvH⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_erase.mpr ⟨fun he => hzH (he ▸ hvH), hvK⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at hle
      change g u ≤ d u - 1 at hle
      omega
    · intro hu4
      change 4 ≤ d u at hu4
      change q u = 2 * (d u - 3)
      exact (hq_eq u (Finset.mem_filter.mpr ⟨hu, hu4⟩)).symm

private theorem h12_tight_edge_codegrees {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hwbound : let N (x : Fin n) := univ.filter (G.Adj x)
      let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
      ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6)
    (htight : let U (b : Fin n) := univ.filter (F.Adj b)
      let C (b u : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj u z)
      ∀ b, (∑ u ∈ U b, (C b u).card) = 3 * (U b).card ∧
        ∀ u ∈ U b,
          ((C b u).card = 2 → ∀ z ∈ C b u, 4 ≤ (C b z).card) ∧
          (4 ≤ (C b u).card →
            ((C b u).filter (fun z => (C b z).card = 2)).card = 2 * ((C b u).card - 3))) :
    ∀ b u, F.Adj b u →
      (univ.filter (fun z => F.Adj b z ∧ F.Adj u z)).card = 3 ∧
      (univ.filter (fun z => G.Adj b z ∧ G.Adj u z)).card = 3 := by
  classical
  let N (x : Fin n) := univ.filter (G.Adj x)
  let U (x : Fin n) := univ.filter (F.Adj x)
  let C (b u : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj u z)
  let D (b u : Fin n) := univ.filter (fun z => G.Adj b z ∧ G.Adj u z)
  let d (b u : Fin n) := (D b u).card
  let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
  let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
  change ∀ b J L, J ⊆ U b → L ⊆ J → L.card = 3 →
    (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
    J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6 at hwbound
  have cm (b u z : Fin n) : z ∈ C b u ↔ F.Adj b z ∧ F.Adj u z := by
    simp [C]
  have um (b u : Fin n) : u ∈ U b ↔ F.Adj b u := by simp [U]
  have cs (b u : Fin n) : C b u = C u b := by
    ext z
    rw [cm, cm, and_comm]
  have csub (b u : Fin n) : C b u ⊆ U b := fun z hz =>
    (um b z).mpr ((cm b u z).mp hz).1
  have cle (b u : Fin n) : (C b u).card ≤ d b u := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hbz, huz⟩ := (cm b u z).mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hbz, hFG huz⟩
  have ind (b u : Fin n) (hbu : F.Adj b u) :
      ∀ x ∈ C b u, ∀ y ∈ C b u, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hbx, hux⟩ := (cm b u x).mp hx
    obtain ⟨hby, huy⟩ := (cm b u y).mp hy
    have e₁ := hFG hbu
    have e₂ := hFG hbx
    have e₃ := hFG hby
    have e₄ := hFG hux
    have e₅ := hFG huy
    have hbn : b ∉ ({u, x, y} : Finset (Fin n)) := by simp [e₁.ne, e₂.ne, e₃.ne]
    have hun : u ∉ ({x, y} : Finset (Fin n)) := by simp [e₄.ne, e₅.ne]
    have hxn : x ∉ ({y} : Finset (Fin n)) := by simp [hxy.ne]
    apply hG ({b, u, x, y} : Finset (Fin n))
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
    · rw [Finset.card_insert_of_notMem hbn, Finset.card_insert_of_notMem hun,
        Finset.card_insert_of_notMem hxn]
      simp
  have wrange (b x : Fin n) : (3 ≤ d b x → 1 ≤ w b x) ∧
      (4 ≤ d b x → 2 ≤ w b x) := by
    change (3 ≤ d b x → 1 ≤ (11 - (N x).card) + (d b x + r b x - 4)) ∧
      (4 ≤ d b x → 2 ≤ (11 - (N x).card) + (d b x + r b x - 4))
    by_cases h4 : d b x ≤ 4
    · simp only [r, if_pos h4]
      constructor <;> intro h <;> omega
    · by_cases h6 : d b x ≤ 6
      · simp only [r, if_neg h4, if_pos h6]
        constructor <;> intro h <;> omega
      · simp only [r, if_neg h4, if_neg h6]
        constructor <;> intro h <;> omega
  have low_forces (b u z : Fin n) (huz : F.Adj u z)
      (hz2 : (C u z).card = 2) (hb : b ∈ C u z) : 4 ≤ (C b z).card := by
    have hz2' : (C z u).card = 2 := by rw [cs z u]; exact hz2
    have hb' : b ∈ C z u := by rw [cs z u]; exact hb
    rw [cs b z]
    exact ((htight z).2 u ((um z u).mpr huz.symm)).1 hz2' b hb'
  have nohigh (b u : Fin n) (hbu : F.Adj b u) : ¬ 4 ≤ (C b u).card := by
    intro hh
    have hh' : 4 ≤ (C u b).card := by rw [cs u b]; exact hh
    let S := (C u b).filter (fun z => (C u z).card = 2)
    have hSc : S.card = 2 * ((C u b).card - 3) :=
      ((htight u).2 b ((um u b).mpr hbu.symm)).2 hh'
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have large (z : Fin n) (hz : z ∈ S) : z ∈ C b u ∧ 2 ≤ w b z := by
      obtain ⟨hzC, hz2⟩ := Finset.mem_filter.mp hz
      obtain ⟨huz, hbz⟩ := (cm u b z).mp hzC
      have hz4 := low_forces b u z huz hz2 ((cm u z b).mpr ⟨hbu.symm, hbz.symm⟩)
      exact ⟨(cm b u z).mpr ⟨hbz, huz⟩, (wrange b z).2 (hz4.trans (cle b z))⟩
    obtain ⟨hxJ, hxw⟩ := large x hx
    obtain ⟨hyJ, hyw⟩ := large y hy
    let J := C b u
    let P : Finset (Fin n) := {x, y}
    have hPJ : P ⊆ J := by
      intro v hv
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hxJ
      · exact hyJ
    have hPc : P.card = 2 := Finset.card_pair hxy
    have hJ4 : 4 ≤ J.card := hh
    obtain ⟨t, ht'⟩ := Finset.card_pos.mp (show 0 < (J \ P).card by
      rw [Finset.card_sdiff_of_subset hPJ, hPc]
      omega)
    obtain ⟨htJ, htP⟩ := Finset.mem_sdiff.mp ht'
    have hLJ : insert t P ⊆ J := by
      intro v hv
      exact (Finset.mem_insert.mp hv).elim (fun h => h.symm ▸ htJ) (fun h => hPJ h)
    have hLc : (insert t P).card = 3 := by
      rw [Finset.card_insert_of_notMem htP, hPc]
    have hbd := hwbound b J (insert t P) (csub b u) hLJ hLc (ind b u hbu)
    have hpw : (∑ z ∈ P, w b z) = w b x + w b y := by
      simp [P, Finset.sum_insert, hxy]
    rw [Finset.sum_insert htP, hpw] at hbd
    omega
  have cubic (b u : Fin n) (hbu : F.Adj b u) : (C b u).card = 3 := by
    have hmin : 2 ≤ (C b u).card := ht b u hbu
    have hn := nohigh b u hbu
    by_contra hne
    have hc2 : (C b u).card = 2 := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (C b u).card by omega)
    have hz4 := ((htight b).2 u ((um b u).mpr hbu)).1 hc2 z hz
    exact nohigh b z ((cm b u z).mp hz).1 hz4
  have weight_one (b v : Fin n) (hbv : F.Adj b v) (x : Fin n) (hx : x ∈ C b v) :
      w b x ≤ 1 := by
    let J := C b v
    have hj : J.card = 3 := cubic b v hbv
    have hlo (z : Fin n) (hz : z ∈ J) : 1 ≤ w b z := by
      have hz3 := cubic b z ((cm b v z).mp hz).1
      exact (wrange b z).1 ((le_of_eq hz3.symm).trans (cle b z))
    have hbd := hwbound b J J (csub b v) (fun _ hz => hz) hj (ind b v hbv)
    by_contra hn
    have hlt : 1 < w b x := by omega
    have hs : (∑ _z ∈ J, (1 : ℕ)) < ∑ z ∈ J, w b z :=
      Finset.sum_lt_sum hlo ⟨x, hx, hlt⟩
    simp [hj] at hs
    omega
  intro b u hbu
  have hu3 := cubic b u hbu
  refine ⟨hu3, ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C b u).card by omega)
  obtain ⟨hbv, huv⟩ := (cm b u v).mp hv
  have hwu := weight_one b v hbv u ((cm b v u).mpr ⟨hbu, huv.symm⟩)
  have hlo := cle b u
  change d b u = 3
  by_contra hn
  have hh : 4 ≤ d b u := by omega
  have hw := (wrange b u).2 hh
  omega

private theorem h12_square_in_cubic_link {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (p : Fin n) (hp : ∃ x, F.Adj p x)
    (hwbound : let N (x : Fin n) := univ.filter (G.Adj x)
      let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
      ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6)
    (hcodes : ∀ b u, F.Adj b u →
      (univ.filter (fun z => F.Adj b z ∧ F.Adj u z)).card = 3 ∧
      (univ.filter (fun z => G.Adj b z ∧ G.Adj u z)).card = 3) :
    ∃ a b c e : Fin n, F.Adj p a ∧ F.Adj p b ∧ F.Adj p c ∧ F.Adj p e ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj c e ∧ F.Adj e a ∧ a ≠ c ∧ b ≠ e := by
  let U := univ.filter (F.Adj p)
  let K (x : Fin n) := univ.filter (fun z => F.Adj p z ∧ F.Adj x z)
  have um (x : Fin n) : x ∈ U ↔ F.Adj p x := by simp [U]
  have km (x z : Fin n) : z ∈ K x ↔ F.Adj p z ∧ F.Adj x z := by simp [K]
  have ksub (x : Fin n) : K x ⊆ U := fun z hz => (um z).mpr ((km x z).mp hz).1
  have kcard (x : Fin n) (hx : x ∈ U) : (K x).card = 3 :=
    (hcodes p x ((um x).mp hx)).1
  have h8 : 8 ≤ U.card := by
    obtain ⟨x, hx⟩ := hp
    exact hf p x hx
  have hsub : U ⊆ univ.filter (G.Adj p) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG ((um x).mp hx)⟩
  have halpha (J : Finset (Fin n)) (hJ : J ⊆ U)
      (hind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) : J.card ≤ 3 := by
    by_contra hn
    obtain ⟨L, hL, hLc⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ J.card)
    let N (x : Fin n) := univ.filter (G.Adj x)
    let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
    let r (b x : Fin n) : ℕ :=
      if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
    let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
    have hbd := hwbound p J L hJ hL hLc hind
    change J.card + (11 - (N p).card) + (∑ x ∈ L, w p x) ≤ 6 at hbd
    have hwt (x : Fin n) (hx : x ∈ L) : 1 ≤ w p x := by
      have hx3 : d p x = 3 := (hcodes p x ((um x).mp (hJ (hL hx)))).2
      change 1 ≤ (11 - (N x).card) + (d p x + r p x - 4)
      simp [r, hx3]
    have hsum : (∑ _x ∈ L, (1 : ℕ)) ≤ ∑ x ∈ L, w p x := Finset.sum_le_sum hwt
    simp [hLc] at hsum
    omega
  have hUc : U.card = 8 := (r34_and_triple_in_8 G hG p U hsub h8 halpha).1
  have noTri (x y z : Fin n) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (hxy : F.Adj x y) (hxz : F.Adj x z) (hyz : F.Adj y z) : False := by
    have hpx : G.Adj p x := hFG ((um x).mp hx)
    have hpy : G.Adj p y := hFG ((um y).mp hy)
    have hpz : G.Adj p z := hFG ((um z).mp hz)
    have hxy' : G.Adj x y := hFG hxy
    have hxz' : G.Adj x z := hFG hxz
    have hyz' : G.Adj y z := hFG hyz
    have hpN : p ∉ ({x, y, z} : Finset (Fin n)) := by
      simp [hpx.ne, hpy.ne, hpz.ne]
    have hxN : x ∉ ({y, z} : Finset (Fin n)) := by
      simp [hxy'.ne, hxz'.ne]
    have hyN : y ∉ ({z} : Finset (Fin n)) := by
      simp [hyz'.ne]
    apply hG ({p, x, y, z} : Finset (Fin n))
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
    · rw [Finset.card_insert_of_notMem hpN, Finset.card_insert_of_notMem hxN,
        Finset.card_insert_of_notMem hyN]
      simp
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let M (y : Fin n) := (K y).erase a
  let W := U \ insert a (K a)
  have hKaNot : a ∉ K a := by
    intro h
    exact F.irrefl ((km a a).mp h).2
  have hInsSub : insert a (K a) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ksub a hx
  have hWcard : W.card = 4 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset hInsSub,
      Finset.card_insert_of_notMem hKaNot, kcard a ha, hUc]
  have hMcard (y : Fin n) (hy : y ∈ K a) : (M y).card = 2 := by
    have hyU : y ∈ U := ksub a hy
    have hay : a ∈ K y := by
      apply (km y a).mpr
      exact ⟨(um a).mp ha, ((km a y).mp hy).2.symm⟩
    change ((K y).erase a).card = 2
    rw [Finset.card_erase_of_mem hay, kcard y hyU]
  have hMsub (y : Fin n) (hy : y ∈ K a) : M y ⊆ W := by
    intro t ht
    change t ∈ (K y).erase a at ht
    obtain ⟨hta, htKy⟩ := Finset.mem_erase.mp ht
    have htU : t ∈ U := ksub y htKy
    have hnot : t ∉ K a := by
      intro htKa
      have hay : F.Adj a y := ((km a y).mp hy).2
      have hat : F.Adj a t := ((km a t).mp htKa).2
      have hyt : F.Adj y t := ((km y t).mp htKy).2
      exact noTri a y t ha (ksub a hy) htU hay hat hyt
    exact Finset.mem_sdiff.mpr
      ⟨htU, fun htIns => by
        rcases Finset.mem_insert.mp htIns with hta' | htKa'
        · exact hta hta'
        · exact hnot htKa'⟩
  by_contra hnsq
  let V := (K a).biUnion M
  have hdisj (y : Fin n) (hy : y ∈ K a) (z : Fin n) (hz : z ∈ K a)
      (hyz : y ≠ z) : Disjoint (M y) (M z) := by
    apply Finset.disjoint_left.mpr
    intro t hty htz
    change t ∈ (K y).erase a at hty
    change t ∈ (K z).erase a at htz
    obtain ⟨hta, htKy⟩ := Finset.mem_erase.mp hty
    obtain ⟨_, htKz⟩ := Finset.mem_erase.mp htz
    have hpa : F.Adj p a := (um a).mp ha
    have hpy : F.Adj p y := ((km a y).mp hy).1
    have hpt : F.Adj p t := ((km y t).mp htKy).1
    have hpz : F.Adj p z := ((km a z).mp hz).1
    have hay : F.Adj a y := ((km a y).mp hy).2
    have hyt : F.Adj y t := ((km y t).mp htKy).2
    have htz' : F.Adj t z := ((km z t).mp htKz).2.symm
    have haz : F.Adj a z := ((km a z).mp hz).2
    exact hnsq ⟨a, y, t, z, hpa, hpy, hpt, hpz, hay, hyt, htz',
      haz.symm, hta.symm, hyz⟩
  have hbi : V.card = ∑ y ∈ K a, (M y).card := by
    dsimp [V]
    apply Finset.card_biUnion
    intro y hy z hz hyz
    exact hdisj y hy z hz hyz
  have sumConst (S : Finset (Fin n)) (j : ℕ) :
      Finset.sum S (fun _ => j) = S.card * j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, ih,
        Nat.add_mul, Nat.one_mul]
      omega
  have hsum : ∑ y ∈ K a, (M y).card = 6 := by
    calc
      _ = ∑ y ∈ K a, (2 : ℕ) :=
        Finset.sum_congr rfl (fun y hy => hMcard y hy)
      _ = (K a).card * 2 := sumConst (K a) 2
      _ = 6 := by rw [kcard a ha]
  have hsubW : V ⊆ W := by
    intro t ht
    obtain ⟨y, hy, hty⟩ := Finset.mem_biUnion.mp ht
    exact hMsub y hy hty
  have hle := Finset.card_le_card hsubW
  rw [hbi, hsum, hWcard] at hle
  omega


private theorem h12_certificate_of_tight_links {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (p : Fin n) (hp : ∃ x, F.Adj p x)
    (hwbound : let N (x : Fin n) := univ.filter (G.Adj x)
      let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
      ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6)
    (htight : let U (b : Fin n) := univ.filter (F.Adj b)
      let C (b u : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj u z)
      ∀ b, (∑ u ∈ U b, (C b u).card) = 3 * (U b).card ∧
        ∀ u ∈ U b,
          ((C b u).card = 2 → ∀ z ∈ C b u, 4 ≤ (C b z).card) ∧
          (4 ≤ (C b u).card →
            ((C b u).filter (fun z => (C b z).card = 2)).card = 2 * ((C b u).card - 3)))
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Erdos151AnchorPair.Admissible G A D I) :
    PairRetentionResult G F := by
  classical
  have hcodes := h12_tight_edge_codegrees G F hG hFG ht hwbound htight
  obtain ⟨a, b, c, e, ha, hb, hc, he, hab, hbc, hce, hea, hac, hbe⟩ :=
    h12_square_in_cubic_link G F hG hFG hf p hp hwbound hcodes
  obtain ⟨A, D, I, hA, hD, hAD, hcov, hP, hind, hself, v, w, hvD, hwD, hvw, hvwG, hvF, hwF⟩ :=
    Erdos151SquarePairs.certificate_to_active_pair_deletion G F hno25
      (Erdos151SquarePairs.square_pair_retention G F hG hFG hd hf hwbound hcodes
        p a b c e ha hb hc he hab hbc hce hea hac hbe)
  exact ⟨A, D, I, hA, hD.le, ⟨hAD, hcov, hP, hind, hself⟩, v, w, hvw, hvwG, hvD, hwD, hvF, hwF⟩


private theorem h12_overlap_from_weight_bound {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hsey : 3 * (∑ v : Fin n, (univ.filter (F.Adj v)).card) ≤
      ∑ v : Fin n, ∑ u ∈ univ.filter (F.Adj v),
        (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (p : Fin n) (hp : ∃ x, F.Adj p x)
    (hpavg : 3 * (univ.filter (F.Adj p)).card ≤
      ∑ u ∈ univ.filter (F.Adj p),
        (univ.filter (fun z => F.Adj p z ∧ F.Adj u z)).card)
    (hwbound : let N (x : Fin n) := univ.filter (G.Adj x)
      let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
      ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6)
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Erdos151AnchorPair.Admissible G A D I) :
    PairRetentionResult G F := by
  classical
  let N (x : Fin n) := univ.filter (G.Adj x)
  let U (x : Fin n) := univ.filter (F.Adj x)
  let C (b x : Fin n) := univ.filter (fun z => F.Adj b z ∧ F.Adj x z)
  let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
  let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
  let w (b x : Fin n) := (11 - (N x).card) + (d b x + r b x - 4)
  change ∀ b J L, J ⊆ U b → L ⊆ J → L.card = 3 →
    (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
    J.card + (11 - (N b).card) + (∑ x ∈ L, w b x) ≤ 6 at hwbound
  have hpos (b z : Fin n) (hz : 3 ≤ (C b z).card) : 1 ≤ w b z := by
    have hsub : C b z ⊆ univ.filter (fun t => G.Adj b t ∧ G.Adj z t) := by
      intro t ht'
      obtain ⟨hbt, hzt⟩ := (Finset.mem_filter.mp ht').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG hbt, hFG hzt⟩
    have hlo : 3 ≤ d b z := hz.trans (Finset.card_le_card hsub)
    change 1 ≤ (11 - (N z).card) + (d b z + r b z - 4)
    by_cases h₄ : d b z ≤ 4
    · simp only [r, if_pos h₄]
      omega
    · by_cases h₆ : d b z ≤ 6
      · simp only [r, if_neg h₄, if_pos h₆]
        omega
      · simp only [r, if_neg h₄, if_neg h₆]
        omega
  have hlocal (b u : Fin n) (hbu : F.Adj b u) (hlarge : 4 ≤ (C b u).card) :
      (C b u).card + ((C b u).filter (fun z => 3 ≤ (C b z).card)).card ≤ 6 := by
    have hJ : C b u ⊆ U b := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
    have hind : ∀ z ∈ C b u, ∀ t ∈ C b u, ¬ G.Adj z t := by
      intro z hz t ht' hzt
      obtain ⟨hbz, huz⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨hbt, hut⟩ := (Finset.mem_filter.mp ht').2
      have e₁ := hFG hbu
      have e₂ := hFG hbz
      have e₃ := hFG hbt
      have e₄ := hFG huz
      have e₅ := hFG hut
      have hbN : b ∉ ({u, z, t} : Finset (Fin n)) := by simp [e₁.ne, e₂.ne, e₃.ne]
      have huN : u ∉ ({z, t} : Finset (Fin n)) := by simp [e₄.ne, e₅.ne]
      have hzN : z ∉ ({t} : Finset (Fin n)) := by simp [hzt.ne]
      apply hG ({b, u, z, t} : Finset (Fin n))
      constructor
      · intro a ha c hc hac
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl | rfl <;>
          first | exact (hac rfl).elim | assumption | exact G.symm.symm _ _ (by assumption)
      · rw [Finset.card_insert_of_notMem hbN, Finset.card_insert_of_notMem huN,
          Finset.card_insert_of_notMem hzN]
        simp
    apply h12_weighted_three_count (C b u) (w b) (fun z => 3 ≤ (C b z).card) hlarge
    · intro z _ hz
      exact hpos b z hz
    · intro L hL hLc
      have h := hwbound b (C b u) L hJ hL hLc hind
      omega
  have hlinks := h12_link_discharge F ht hlocal
  have hupper (b : Fin n) : (∑ u ∈ U b, (C b u).card) ≤ 3 * (U b).card :=
    (hlinks b).1
  rw [Finset.mul_sum] at hsey
  change (∑ b : Fin n, 3 * (U b).card) ≤ ∑ b : Fin n, ∑ u ∈ U b, (C b u).card at hsey
  have htight (b : Fin n) : (∑ u ∈ U b, (C b u).card) = 3 * (U b).card := by
    apply Nat.le_antisymm (hupper b)
    by_contra hn
    have hlt : (∑ u ∈ U b, (C b u).card) < 3 * (U b).card := by omega
    have hs : (∑ v : Fin n, ∑ u ∈ U v, (C v u).card) <
        ∑ v : Fin n, 3 * (U v).card :=
      Finset.sum_lt_sum (fun v _ => hupper v) ⟨b, Finset.mem_univ _, hlt⟩
    exact (not_lt_of_ge hsey) hs
  exact h12_certificate_of_tight_links G F hG hFG hd hf ht p hp hwbound
    (fun b => ⟨htight b, (hlinks b).2 (htight b)⟩) hno25


private theorem h12_residual_overlap_certificate {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hsey : 3 * (∑ v : Fin n, (univ.filter (F.Adj v)).card) ≤
      ∑ v : Fin n, ∑ u ∈ univ.filter (F.Adj v),
        (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (p : Fin n) (hp : ∃ x, F.Adj p x)
    (hpavg : 3 * (univ.filter (F.Adj p)).card ≤
      ∑ u ∈ univ.filter (F.Adj p),
        (univ.filter (fun z => F.Adj p z ∧ F.Adj u z)).card)
    (hnostar : let d (b x : Fin n) := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
      let q (b x : Fin n) := (univ.filter (G.Adj x)).card - 1 - d b x -
        (if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0)
      ¬ ∃ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ univ.filter (F.Adj b) ∧ L ⊆ J ∧ L.card = 3 ∧
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
        1 + ((univ.filter (G.Adj b)) \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26)
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Erdos151AnchorPair.Admissible G A D I) :
    PairRetentionResult G F := by
  classical
  exact h12_overlap_from_weight_bound G F hG hFG hd hf ht hsey p hp hpavg
    (h12_no_star_weight_bound G F hFG hd hf ht hnostar) hno25

theorem retaining_certificate {n : ℕ} (G F : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (he : ∃ b x, F.Adj b x)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (hsey : 3 * (∑ v : Fin n, (univ.filter (F.Adj v)).card) ≤
      ∑ v : Fin n, ∑ u ∈ univ.filter (F.Adj v),
        (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card)
    (hno25 : ¬ ∃ (A D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      A.card = 4 ∧ D.card ≤ 25 ∧ Erdos151AnchorPair.Admissible G A D I) :
    PairRetentionResult G F := by
  classical
  let d (b x : Fin n) : ℕ := (univ.filter (fun z => G.Adj b z ∧ G.Adj x z)).card
  let q (b x : Fin n) : ℕ := (univ.filter (G.Adj x)).card - 1 - d b x -
    (if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0)
  by_cases hs : ∃ (b : Fin n) (J L : Finset (Fin n)),
      J ⊆ univ.filter (F.Adj b) ∧ L ⊆ J ∧ L.card = 3 ∧
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
      1 + ((univ.filter (G.Adj b)) \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26
  · obtain ⟨b, J, L, hJ, hL, hLc, hJi, hb⟩ := hs
    exact Erdos151AnchorPair.star_pair_retention G F hG hFG hd hf ht hno25 b J L hJ hL hLc hJi hb
  · obtain ⟨b, hbe, hb⟩ := h12_positive_dense_link F he hsey
    exact h12_residual_overlap_certificate G F hG hFG hd hf ht hsey b hbe hb hs hno25

theorem exact_h3_from_dependencies (hbik : Erdos151Pair.Bikov)
    (h18 : Erdos151Pair.Ramsey18) :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro G hG4 _hH53 hdegG hF hno25 _hex26 hall
  obtain ⟨F, hFG, he, hdegF, ht, hsey⟩ := hF
  have hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card :=
    fun b x hbx => hdegF b ⟨x, hbx⟩
  obtain ⟨A, D, I, hA, hDle, hadm, v, w, hvw, hvwG, hvD, hwD, hvF, hwF⟩ :=
    retaining_certificate G F hG4 hFG he hdegG hf ht hsey hno25
  have hD : D.card = 26 := by
    have hnot : ¬ D.card ≤ 25 := fun hD25 => hno25 ⟨A, D, I, hA, hD25, hadm⟩
    omega
  obtain ⟨hAD, hcov, hP, hind, hself⟩ := hadm
  have hdegR := (hall A D I hA hD hAD hcov hP hind hself).1
  apply Erdos151Closing.core_pair_survives_closes ?_ G F hG4 hFG hdegG hdegF ht
    A D I hA hD hAD hcov hP hind hself hdegR v w hvD hwD hvw hvwG hvF hwF
  intro Q R hQ4 hR hdegR a ha b hb hab hnab hbareA hbareB
  exact Erdos151Pair.residual_eight_from_two_bare_degrees hbik h18
    Q hQ4 R hR hdegR a b ha hb hab hnab hbareA hbareB

end Erdos151PairAssembly



theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  exact Erdos151PairAssembly.exact_h3_from_dependencies
    OMA.bikov_link_extension_seven OMA.ramsey36_fin18
