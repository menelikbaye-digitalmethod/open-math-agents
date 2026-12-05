import OMAStatements.S_oeis_a191873
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.ByContra

/-!
Alekseyev's A191873 conjecture equates the zero-diagonal and unrestricted
Zarankiewicz maxima and relates them to the first forcing weight.
Source: https://oeis.org/A191873
Related sequences: https://oeis.org/A072567 and https://oeis.org/A001197
Official statement credit: @LDJAI
Original proof credit: @grp06
Previous shortened proof: @MMexicann
-/

open OMA.S_oeis_a191873

namespace OMA.A191873Proof

private theorem filter_eq_of_deciders {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) : @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  have h : d₁ = d₂ := funext (fun x => Subsingleton.elim (d₁ x) (d₂ x))
  cases h
  rfl

private theorem emptyDiagonal {n : ℕ} {A : Board n} (hA : rectangleFree A)
    (hrow : ∀ i, ∃ j, (i, j) ∉ A) (hcol : ∀ j, ∃ i, (i, j) ∉ A) :
    ∃ B : Board n, rectangleFree B ∧ (∀ i, (i, i) ∉ B) ∧ B.card = A.card := by
  classical
  let R : Fin n → Fin n → Prop := fun i j => (i, j) ∉ A
  have hall : ∀ S : Finset (Fin n),
      S.card ≤ (Finset.univ.filter (fun j => ∃ i ∈ S, R i j)).card := by
    intro S
    let N : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i ∈ S, R i j)
    change S.card ≤ N.card
    have neighbor (j : Fin n) : j ∈ N ↔ ∃ i ∈ S, R i j := by simp [N]
    have hS : S.card ≤ n := by simpa using S.card_le_univ
    by_contra! hlt
    have hSlarge : 1 < S.card := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      obtain ⟨j, hj⟩ := hrow i
      have hNpos : 0 < N.card := Finset.card_pos.mpr ⟨j, (neighbor j).2 ⟨i, hi, hj⟩⟩
      omega
    let M : Finset (Fin n) := Finset.univ \ N
    have hM : M.card = n - N.card := by
      simp [M, Finset.card_sdiff_of_subset (Finset.subset_univ N)]
    have occupied (r c : Fin n) (hr : r ∈ S) (hc : c ∈ M) : (r, c) ∈ A := by
      by_contra h
      exact (Finset.mem_sdiff.mp hc).2 ((neighbor c).2 ⟨r, hr, h⟩)
    have hMlarge : 1 < M.card := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
      obtain ⟨i, hi⟩ := hcol j
      have hSlt : S.card < n := by
        simpa using S.card_lt_iff_ne_univ.mpr (by
          intro e
          exact hi (occupied i j (e ▸ Finset.mem_univ i) hj))
      omega
    obtain ⟨i, k, hi, hk, hik⟩ := Finset.one_lt_card_iff.mp hSlarge
    obtain ⟨j, l, hj, hl, hjl⟩ := Finset.one_lt_card_iff.mp hMlarge
    exact hA i k j l hik hjl (occupied i j hi hj) (occupied i l hi hl)
      (occupied k j hk hj) (occupied k l hk hl)
  have matching : ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ i, R i (f i) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    intro S
    refine (hall S).trans (le_of_eq ?_)
    exact congrArg Finset.card (filter_eq_of_deciders Finset.univ (fun j => ∃ i ∈ S, R i j) _ _)
  obtain ⟨f, hf, hz⟩ := matching
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let p : Equiv.Perm (Fin n × Fin n) := (Equiv.refl (Fin n)).prodCongr e
  let B := A.map p.symm.toEmbedding
  have memB (i j : Fin n) : (i, j) ∈ B ↔ (i, e j) ∈ A := by
    change (i, j) ∈ A.map p.symm.toEmbedding ↔ p (i, j) ∈ A
    simpa only [Equiv.symm_symm] using
      (Finset.mem_map_equiv (s := A) (f := p.symm) (b := (i, j)))
  refine ⟨B, ?_, ?_, Finset.card_map _⟩
  · intro i k j l hik hjl hij hil hkj hkl
    exact hA i k (e j) (e l) hik (fun h => hjl (e.injective h))
      ((memB i j).1 hij) ((memB i l).1 hil) ((memB k j).1 hkj) ((memB k l).1 hkl)
  · intro i hi
    have hm : (i, f i) ∈ A := (memB i i).1 hi
    exact hz i hm

open Fin.NatCast in
private theorem cyclic {n : ℕ} (hn : 3 ≤ n) : 2 * n ∈ weights n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have one_ne : (1 : Fin n) ≠ 0 := by
    intro h
    simpa [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] using congrArg Fin.val h
  have two_ne : (2 : Fin n) ≠ 0 := by
    intro h
    simpa [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 2 < n by omega)] using congrArg Fin.val h
  have fixed (i : Fin n) : i + 1 ≠ i := fun h =>
    one_ne (add_left_cancel (h.trans (add_zero i).symm))
  have cycle (i : Fin n) : i + 1 + 1 ≠ i := by
    intro h
    rw [add_assoc, one_add_one_eq_two] at h
    exact two_ne (add_left_cancel (h.trans (add_zero i).symm))
  let D : Fin n × Bool → Fin n × Fin n := fun (i, b) => (i, if b then i + 1 else i)
  have hD : Function.Injective D := by
    rintro ⟨i, b⟩ ⟨k, c⟩ h
    simp only [D, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases b <;> cases c <;> simp_all [Ne.symm (fixed i)]
  let A : Board n := Finset.univ.map ⟨D, hD⟩
  have cols {i j : Fin n} (h : (i, j) ∈ A) : j = i ∨ j = i + 1 := by
    obtain ⟨⟨k, b⟩, _, heq⟩ := Finset.mem_map.mp h
    change D (k, b) = (i, j) at heq
    simp only [D, Prod.mk.injEq] at heq
    obtain ⟨rfl, h⟩ := heq
    cases b <;> simp_all
  have overlap {i k : Fin n} (hik : i ≠ k) {j : Fin n}
      (hj : j = i ∨ j = i + 1) (hk : j = k ∨ j = k + 1) :
      (j = i ∧ i = k + 1) ∨ (j = k ∧ k = i + 1) := by
    have cancel : i + 1 ≠ k + 1 := fun h => hik (add_right_cancel h)
    grind
  refine ⟨A, ?_, by simp [A, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]⟩
  intro i k j l hik hjl hij hil hkj hkl
  have ht := cycle i
  have hj := overlap hik (cols hij) (cols hkj)
  have hl := overlap hik (cols hil) (cols hkl)
  grind

private theorem fullRowBound {n : ℕ} {A : Board n} (hA : rectangleFree A)
    {r : Fin n} (hr : ∀ j, (r, j) ∈ A) : A.card ≤ 2 * n - 1 := by
  classical
  let tag (p : Fin n × Fin n) : Fin n ⊕ Fin n :=
    if p.1 = r then .inl p.2 else .inr p.1
  have h : A.card ≤ ((Finset.univ : Finset (Fin n)).disjSum (Finset.univ.erase r)).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro p _
      by_cases hp : p.1 = r <;> simp [tag, hp]
    · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl heq
      by_cases hi : i = r <;> by_cases hk : k = r <;> simp [tag, hi, hk] at heq
      · exact Prod.ext (hi.trans hk.symm) heq
      · subst k
        refine Prod.ext rfl ?_
        by_contra hjl
        exact hA i r j l hi hjl hij hkl (hr j) (hr l)
  simp [Finset.card_erase_of_mem (Finset.mem_univ r)] at h
  omega

private theorem fullColBound {n : ℕ} {A : Board n} (hA : rectangleFree A)
    {c : Fin n} (hc : ∀ i, (i, c) ∈ A) : A.card ≤ 2 * n - 1 := by
  let e := Equiv.prodComm (Fin n) (Fin n)
  let B := A.map e.toEmbedding
  have memB (i j : Fin n) : (i, j) ∈ B ↔ (j, i) ∈ A :=
    Finset.mem_map_equiv
  have hB : rectangleFree B := by
    intro i k j l hik hjl hij hil hkj hkl
    exact hA j l i k hjl hik ((memB i j).1 hij) ((memB k j).1 hkj)
      ((memB i l).1 hil) ((memB k l).1 hkl)
  have h := fullRowBound hB (fun j => (memB c j).2 (hc j))
  simpa only [B, Finset.card_map] using h

private theorem weightBound {n : ℕ} (A : Board n) : A.card ≤ n * n := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using A.card_le_univ

private theorem strictWeightBound {n : ℕ} (hn : 3 ≤ n) {A : Board n}
    (hA : rectangleFree A) : A.card < n * n := by
  have hne : A ≠ Finset.univ := by
    rintro rfl
    let i : Fin n := ⟨0, by omega⟩
    let k : Fin n := ⟨1, by omega⟩
    have hik : i ≠ k := fun e => Nat.zero_ne_one (congrArg Fin.val e)
    exact hA i k i k hik hik (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
  simpa only [Fintype.card_prod, Fintype.card_fin] using A.card_lt_iff_ne_univ.mpr hne

theorem solve (n : ℕ) (hn : 3 ≤ n) :
    ∃ d z k : ℕ, IsGreatest (diagonalWeights n) d ∧ IsGreatest (weights n) z ∧
      IsLeast (forcingWeights n) k ∧ d = z ∧ z = k-1 := by
  classical
  let P : ℕ → Prop := fun w => w ∈ weights n
  have bound {w : ℕ} (hw : P w) : w ≤ n * n := by
    obtain ⟨A, _, hcard⟩ := hw
    exact hcard ▸ weightBound A
  let z := Nat.findGreatest P (n * n)
  have cyc : P (2 * n) := cyclic hn
  have hz : P z := Nat.findGreatest_spec (bound cyc) cyc
  have maximal {w : ℕ} (hw : P w) : w ≤ z := Nat.le_findGreatest (bound hw) hw
  have hlarge := maximal cyc
  obtain ⟨A, hA, hcard⟩ := hz
  have hrow (i : Fin n) : ∃ j, (i, j) ∉ A := by
    by_contra! hfull
    have hsmall := fullRowBound hA hfull
    omega
  have hcol (j : Fin n) : ∃ i, (i, j) ∉ A := by
    by_contra! hfull
    have hsmall := fullColBound hA hfull
    omega
  obtain ⟨B, hB, hdiag, hBA⟩ := emptyDiagonal hA hrow hcol
  refine ⟨z, z, z + 1, ?_, ⟨⟨A, hA, hcard⟩, ?_⟩, ?_, rfl, by omega⟩
  · refine ⟨⟨B, hB, hdiag, hBA.trans hcard⟩, ?_⟩
    intro w hw
    obtain ⟨C, hC, _, hCcard⟩ := hw
    exact maximal ⟨C, hC, hCcard⟩
  · intro w hw
    exact maximal hw
  · have hstrict : z < n * n := hcard ▸ strictWeightBound hn hA
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · intro C hCcard hC
      have hc : z + 1 ≤ z := maximal ⟨C, hC, hCcard⟩
      omega
    · intro w hw
      change w ≤ n * n ∧ ∀ C : Board n, C.card = w → ¬rectangleFree C at hw
      by_contra h
      have hwle : w ≤ A.card := by omega
      obtain ⟨C, hCA, hCcard⟩ := Finset.exists_subset_card_eq hwle
      have hC : rectangleFree C := by
        intro i k j l hik hjl hij hil hkj hkl
        exact hA i k j l hik hjl (hCA hij) (hCA hil) (hCA hkj) (hCA hkl)
      exact hw.2 C hCcard hC

end OMA.A191873Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a191873.main :=
  OMA.A191873Proof.solve
