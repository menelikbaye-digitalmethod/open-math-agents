-- Credit: @devallibus
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1

/-!
Chvátal bipartite closure and traceability for the tight-scattering triangle case of
Written on the Wall II #199 whenever `α(G) ≤ 2 κ(G)`.

For a graph with `|V| = 2 α(G) - 1`, letting `I` be a maximum independent set and
`U = Iᶜ`, every vertex in `I` has degree at least `κ` in `U`, and every vertex in `U`
has at most `κ + 1` neighbors in `I` by the induced-star bound. Adding a universal
vertex to `U` yields a balanced bipartite graph on `(α, α)` vertices whose Hamiltonicity
is equivalent to traceability of `G[U, I]`. Applying edge-maximal non-Hamiltonian
bipartite closure yields `j ∈ {1, …, α - 1 - κ}` and at least `j` vertices of `U` with
degree at most `j` in `I`, whose total deficit `j(κ + 1 - j) ≥ κ` exceeds the global
deficit budget `α - 1 - κ ≤ κ - 1` whenever `α ≤ 2 κ`.

This extends the resolved tight-scattering range from `2 α ≤ 3 κ + 1` to `α ≤ 2 κ`,
splitting the remaining `2 κ < α` case into:
- `H1`: the boundary `α(G) = 2 κ(G) + 1`;
- `H2`: the super-linear regime `2 κ(G) + 1 < α(G)`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1

section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).val = (a.val + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.val_add, Fin.val_one]

omit [DecidableEq A] [DecidableEq B] in
private theorem bipart_ham_univ {n : ℕ} [NeZero n] (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ (univ : Finset (A × B)) ∧ (f (i + 1), g i) ∈ (univ : Finset (A × B)) := by
  exact ⟨(Fintype.equivFinOfCardEq hA).symm, (Fintype.equivFinOfCardEq hB).symm, fun _ => by simp⟩

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Reversing the cycle direction swaps forward and backward edges of a bipartite Hamiltonian cycle. -/
private theorem bipart_ham_reverse {n : ℕ} [NeZero n] {E : Finset (A × B)}
    (f : Fin n ≃ A) (g : Fin n ≃ B)
    (h : ∀ i : Fin n, (f i, g i) ∈ E ∧ (f (i + 1), g i) ∈ E) :
    ∃ (f' : Fin n ≃ A) (g' : Fin n ≃ B),
      (∀ i : Fin n, f' i = f (-i)) ∧
      (∀ i : Fin n, g' i = g (-(i + 1))) ∧
      ∀ i : Fin n, (f' i, g' i) ∈ E ∧ (f' (i + 1), g' i) ∈ E := by
  let revF : Fin n ≃ Fin n :=
    ⟨fun i => -i, fun i => -i, fun i => neg_neg i, fun i => neg_neg i⟩
  let revG : Fin n ≃ Fin n :=
    ⟨fun i => -(i + 1), fun i => -i - 1,
     fun i => by dsimp; rw [neg_neg, add_sub_cancel_right],
     fun i => by dsimp; rw [sub_add_cancel, neg_neg]⟩
  refine ⟨revF.trans f, revG.trans g, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
  have hi := h (-(i + 1))
  have hstep : -(i + 1) + 1 = -i := by rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  rw [hstep] at hi
  exact ⟨hi.2, hi.1⟩

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Rotating a bipartite Hamiltonian cycle shifts any chosen index to `0`. -/
private theorem bipart_ham_rotate {n : ℕ} [NeZero n] {E : Finset (A × B)}
    (f : Fin n ≃ A) (g : Fin n ≃ B) (k : Fin n)
    (h : ∀ i : Fin n, (f i, g i) ∈ E ∧ (f (i + 1), g i) ∈ E) :
    ∃ (f' : Fin n ≃ A) (g' : Fin n ≃ B),
      (∀ i : Fin n, f' i = f (k + i)) ∧
      (∀ i : Fin n, g' i = g (k + i)) ∧
      ∀ i : Fin n, (f' i, g' i) ∈ E ∧ (f' (i + 1), g' i) ∈ E := by
  let rot : Fin n ≃ Fin n :=
    ⟨fun i => k + i, fun i => i - k, fun i => add_sub_cancel_left k i, fun i => add_sub_cancel k i⟩
  refine ⟨rot.trans f, rot.trans g, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
  have hi := h (k + i)
  have hstep : k + (i + 1) = (k + i) + 1 := (add_assoc k i 1).symm
  simpa [rot, hstep] using hi

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Crossover surgery: if a bipartite Hamiltonian path from `g 0` to `f 0` has edges
`(f 0, g k)` and `(f (k + 1), g 0)` with `1 ≤ k ≤ n - 2`, reversing the prefix `0..k`
closes a Hamiltonian cycle in `E`. -/
private theorem bipart_ham_crossover {n : ℕ} [NeZero n] (hn : 2 ≤ n) {E : Finset (A × B)}
    (f : Fin n ≃ A) (g : Fin n ≃ B)
    (hback : ∀ i : Fin n, (f (i + 1), g i) ∈ E)
    (hfwd : ∀ i : Fin n, i ≠ 0 → (f i, g i) ∈ E)
    (k : Fin n) (_hk0 : 1 ≤ k.val) (hkn : k.val + 1 < n)
    (he1 : (f 0, g k) ∈ E) (he2 : (f (k + 1), g 0) ∈ E) :
    ∃ (f' : Fin n ≃ A) (g' : Fin n ≃ B),
      ∀ i : Fin n, (f' i, g' i) ∈ E ∧ (f' (i + 1), g' i) ∈ E := by
  let sfFun : Fin n → Fin n := fun j =>
    if h1 : 1 ≤ j.val ∧ j.val ≤ k.val then ⟨k.val + 1 - j.val, by omega⟩ else j
  have hsf_inv : ∀ j : Fin n, sfFun (sfFun j) = j := by
    intro j
    dsimp [sfFun]
    split_ifs with h1 h2
    · apply Fin.ext; dsimp; omega
    · exfalso; apply h2; dsimp; omega
    · rfl
  let sgFun : Fin n → Fin n := fun j =>
    if h1 : j.val ≤ k.val then ⟨k.val - j.val, by omega⟩ else j
  have hsg_inv : ∀ j : Fin n, sgFun (sgFun j) = j := by
    intro j
    dsimp [sgFun]
    split_ifs with h1 h2
    · apply Fin.ext; dsimp; omega
    · exfalso; apply h2; dsimp; omega
    · rfl
  let sf : Fin n ≃ Fin n := ⟨sfFun, sfFun, hsf_inv, hsf_inv⟩
  let sg : Fin n ≃ Fin n := ⟨sgFun, sgFun, hsg_inv, hsg_inv⟩
  refine ⟨sf.trans f, sg.trans g, fun j => ?_⟩
  constructor
  · -- Edge (f (sf j), g (sg j))
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst j
      have hsf0 : sf 0 = 0 := by
        simp [sf, sfFun]
      have hsg0 : sg 0 = k := by
        apply Fin.ext; simp [sg, sgFun]
      simpa [hsf0, hsg0] using he1
    · by_cases hjk : j.val ≤ k.val
      · have hsfj : sf j = ⟨k.val + 1 - j.val, by omega⟩ := by
          dsimp [sf, sfFun]; rw [dif_pos ⟨by omega, hjk⟩]
        have hsgj : sg j = ⟨k.val - j.val, by omega⟩ := by
          dsimp [sg, sgFun]; rw [dif_pos hjk]
        have hstep : sg j + 1 = sf j := by
          rw [hsfj, hsgj]
          apply Fin.ext
          rw [fin_val_add_one hn]
          dsimp
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        change (f (sf j), g (sg j)) ∈ E
        rw [← hstep]
        exact hback (sg j)
      · have hsfj : sf j = j := by
          dsimp [sf, sfFun]; rw [dif_neg (by omega)]
        have hsgj : sg j = j := by
          dsimp [sg, sgFun]; rw [dif_neg hjk]
        change (f (sf j), g (sg j)) ∈ E
        rw [hsfj, hsgj]
        exact hfwd j (fun he => hj0 (congrArg Fin.val he))
  · -- Edge (f (sf (j + 1)), g (sg j))
    by_cases hjlt : j.val < k.val
    · have hj1_val : (j + 1).val = j.val + 1 := by
        rw [fin_val_add_one hn, Nat.mod_eq_of_lt (by omega)]
      have hsf1 : sf (j + 1) = ⟨k.val - j.val, by omega⟩ := by
        dsimp [sf, sfFun]; rw [dif_pos (by omega)]
        apply Fin.ext; dsimp; omega
      have hsgj : sg j = ⟨k.val - j.val, by omega⟩ := by
        dsimp [sg, sgFun]; rw [dif_pos (by omega)]
      have hne0 : sg j ≠ 0 := by
        intro he
        have hv : (sg j).val = 0 := congrArg Fin.val he
        rw [hsgj] at hv
        dsimp at hv
        omega
      change (f (sf (j + 1)), g (sg j)) ∈ E
      rw [hsf1, ← hsgj]
      exact hfwd (sg j) hne0
    · by_cases hjeq : j.val = k.val
      · have hj_eq : j = k := Fin.ext hjeq
        subst j
        have hk1_val : (k + 1).val = k.val + 1 := by
          rw [fin_val_add_one hn, Nat.mod_eq_of_lt hkn]
        have hsf1 : sf (k + 1) = k + 1 := by
          dsimp [sf, sfFun]; rw [dif_neg (by omega)]
        have hsgk : sg k = 0 := by
          apply Fin.ext; dsimp [sg, sgFun]; rw [dif_pos le_rfl]; simp
        change (f (sf (k + 1)), g (sg k)) ∈ E
        rw [hsf1, hsgk]
        exact he2
      · have hjgt : k.val < j.val := by omega
        have hsgj : sg j = j := by
          dsimp [sg, sgFun]; rw [dif_neg (by omega)]
        have hsf1 : sf (j + 1) = j + 1 := by
          by_cases hlast : j.val + 1 = n
          · have h0 : j + 1 = 0 := by
              apply Fin.ext
              rw [fin_val_add_one hn, hlast, Nat.mod_self]; rfl
            rw [h0]
            simp [sf, sfFun]
          · have hj1_val : (j + 1).val = j.val + 1 := by
              rw [fin_val_add_one hn, Nat.mod_eq_of_lt (by omega)]
            dsimp [sf, sfFun]; rw [dif_neg (by omega)]
        change (f (sf (j + 1)), g (sg j)) ∈ E
        rw [hsf1, hsgj]
        exact hback j

/-- Ore degree-sum bound for an edge-maximal non-Hamiltonian balanced bipartite graph. -/
private theorem bipart_ore_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n) {E : Finset (A × B)}
    (hno : ¬ ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ E ∧ (f (i + 1), g i) ∈ E)
    {a : A} {b : B} (hnot : (a, b) ∉ E)
    (hins : ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ insert (a, b) E ∧ (f (i + 1), g i) ∈ insert (a, b) E) :
    (univ.filter fun y : B => (a, y) ∈ E).card +
      (univ.filter fun x : A => (x, b) ∈ E).card ≤ n := by
  have hne : NeZero n := ⟨by omega⟩
  obtain ⟨f₀, g₀, h₀⟩ := hins
  -- (a, b) must appear among the 2n edges of (f₀, g₀), otherwise (f₀, g₀) is in E.
  have hhit : (∃ k : Fin n, (f₀ k, g₀ k) = (a, b)) ∨ (∃ k : Fin n, (f₀ (k + 1), g₀ k) = (a, b)) := by
    by_contra! hmiss
    apply hno
    refine ⟨f₀, g₀, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := h₀ i
    exact ⟨(mem_insert.mp h1).resolve_left (hmiss.1 i),
           (mem_insert.mp h2).resolve_left (hmiss.2 i)⟩
  -- Normalize so that (f 0, g 0) = (a, b).
  have hnorm : ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      f 0 = a ∧ g 0 = b ∧
      ∀ i : Fin n, (f i, g i) ∈ insert (a, b) E ∧ (f (i + 1), g i) ∈ insert (a, b) E := by
    rcases hhit with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨f, g, hf, hg, hfg⟩ := bipart_ham_rotate f₀ g₀ k h₀
      exact ⟨f, g, by simpa [hf] using (Prod.mk.inj hk).1,
             by simpa [hg] using (Prod.mk.inj hk).2, hfg⟩
    · obtain ⟨f₁, g₁, hf₁, hg₁, hfg₁⟩ := bipart_ham_reverse f₀ g₀ h₀
      obtain ⟨f, g, hf, hg, hfg⟩ := bipart_ham_rotate f₁ g₁ (-(k + 1)) hfg₁
      have he1 : f 0 = f₀ (k + 1) := by
        rw [hf 0, add_zero, hf₁, neg_neg]
      have he2 : g 0 = g₀ k := by
        rw [hg 0, add_zero, hg₁]
        have : -(-(k + 1) + 1) = k := by rw [neg_add, neg_neg, add_assoc, add_neg_cancel, add_zero]
        rw [this]
      exact ⟨f, g, he1.trans (Prod.mk.inj hk).1, he2.trans (Prod.mk.inj hk).2, hfg⟩
  obtain ⟨f, g, hf0, hg0, hfg⟩ := hnorm
  have hback (i : Fin n) : (f (i + 1), g i) ∈ E := by
    apply (mem_insert.mp (hfg i).2).resolve_left
    intro heq
    have hg_eq : i = 0 := g.injective ((Prod.mk.inj heq).2.trans hg0.symm)
    subst hg_eq
    have hf_eq : (0 : Fin n) + 1 = 0 := f.injective ((Prod.mk.inj heq).1.trans hf0.symm)
    have hv : ((0 : Fin n) + 1).val = 0 := congrArg Fin.val hf_eq
    rw [fin_val_add_one hn] at hv
    dsimp at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hfwd (i : Fin n) (hi : i ≠ 0) : (f i, g i) ∈ E := by
    apply (mem_insert.mp (hfg i).1).resolve_left
    intro heq
    exact hi (f.injective ((Prod.mk.inj heq).1.trans hf0.symm))
  -- Map each i with (a, g i) ∈ E to f (i + 1) ∈ A; this image is disjoint from N(b).
  let S : Finset (Fin n) := univ.filter (fun i : Fin n => (a, g i) ∈ E)
  let T : Finset A := S.image (fun i : Fin n => f (i + 1))
  let Nb : Finset A := univ.filter (fun x : A => (x, b) ∈ E)
  have hScard : S.card = (univ.filter fun y : B => (a, y) ∈ E).card := by
    have heq : S.image g = univ.filter (fun y : B => (a, y) ∈ E) := by
      ext y
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hy => ⟨g.symm y, by simpa using hy, by simp⟩⟩
    rw [← heq, card_image_of_injective _ g.injective]
  have hTcard : T.card = S.card := by
    apply card_image_of_injective
    intro i j hij
    have h1 := f.injective hij
    exact add_right_cancel h1
  have hdis : Disjoint T Nb := by
    apply Finset.disjoint_left.mpr
    intro x hxT hxNb
    obtain ⟨k, hkS, rfl⟩ := mem_image.mp hxT
    have hak : (a, g k) ∈ E := (mem_filter.mp hkS).2
    have hkb : (f (k + 1), b) ∈ E := (mem_filter.mp hxNb).2
    have hk0 : k ≠ 0 := fun h => hnot (by simpa [h, hg0] using hak)
    have hk_pos : 1 ≤ k.val := by
      have : k.val ≠ 0 := fun hv => hk0 (Fin.ext hv)
      omega
    have hk_lt : k.val + 1 < n := by
      by_contra! hge
      have hlast : k.val + 1 = n := by omega
      have hk1 : k + 1 = 0 := by
        apply Fin.ext
        rw [fin_val_add_one hn, hlast, Nat.mod_self]; rfl
      rw [hk1, hf0] at hkb
      exact hnot hkb
    exact hno (bipart_ham_crossover hn f g hback hfwd k hk_pos hk_lt (hf0.symm ▸ hak) (hg0.symm ▸ hkb))
  have hcardA : Fintype.card A = n := (Fintype.card_congr f).symm.trans (Fintype.card_fin n)
  have hsum := card_le_univ (T ∪ Nb)
  rw [card_union_of_disjoint hdis, hTcard, hScard, hcardA] at hsum
  exact hsum

/-- Chvátal bipartite closure theorem: if a balanced bipartite graph on `(n, n)` vertices
(`n ≥ 2`) has no Hamiltonian cycle, then there is a non-edge `(a, b)` with degree `j`
and a set `J ⊆ A` of size at least `j` whose vertices all have degree at most `j`
(and at least one vertex `b ∈ B` whose degree is at most `n - j`). -/
private theorem bipart_chvatal_obstruction {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (E : Finset (A × B))
    (hno : ¬ ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ E ∧ (f (i + 1), g i) ∈ E) :
    ∃ (j : ℕ) (b : B) (J : Finset A),
      J.Nonempty ∧
      j ≤ n - (univ.filter fun x : A => (x, b) ∈ E).card ∧
      j ≤ J.card ∧
      (∀ x ∈ J, (x, b) ∉ E) ∧
      (∀ x ∈ J, (univ.filter fun y : B => (x, y) ∈ E).card ≤ j) := by
  classical
  let Fam : Finset (Finset (A × B)) := univ.filter (fun E' =>
    E ⊆ E' ∧ ¬ ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ E' ∧ (f (i + 1), g i) ∈ E')
  have hFam : Fam.Nonempty := ⟨E, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hno⟩⟩
  obtain ⟨Estar, hEstar_mem, hEstar_max⟩ := Fam.exists_max_image Finset.card hFam
  obtain ⟨hEsub, hEno⟩ := (mem_filter.mp hEstar_mem).2
  let NonEdges : Finset (A × B) := univ.filter (fun p => p ∉ Estar)
  have hNonEmpty : NonEdges.Nonempty := by
    by_contra! hempty
    have heq : Estar = univ := by
      ext p
      simp only [mem_univ, iff_true]
      by_contra hp
      have : p ∈ NonEdges := mem_filter.mpr ⟨mem_univ _, hp⟩
      rw [hempty] at this
      simp at this
    exact hEno (heq ▸ bipart_ham_univ hA hB)
  let degA (x : A) : ℕ := (univ.filter fun y : B => (x, y) ∈ Estar).card
  let degB (y : B) : ℕ := (univ.filter fun x : A => (x, y) ∈ Estar).card
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := NonEdges.exists_max_image (fun p => degA p.1 + degB p.2) hNonEmpty
  have hab_not : (a, b) ∉ Estar := (mem_filter.mp hab_mem).2
  have hins : ∃ (f : Fin n ≃ A) (g : Fin n ≃ B),
      ∀ i : Fin n, (f i, g i) ∈ insert (a, b) Estar ∧ (f (i + 1), g i) ∈ insert (a, b) Estar := by
    by_contra hno'
    have hmem' : insert (a, b) Estar ∈ Fam :=
      mem_filter.mpr ⟨mem_univ _, hEsub.trans (subset_insert _ _), hno'⟩
    have hle := hEstar_max (insert (a, b) Estar) hmem'
    rw [card_insert_of_notMem hab_not] at hle
    omega
  have hore : degA a + degB b ≤ n := bipart_ore_bound hn hEno hab_not hins
  let J : Finset A := univ.filter (fun x : A => (x, b) ∉ Estar)
  have hJcard : J.card + degB b = n := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset A)) (fun x => (x, b) ∈ Estar)
    rw [card_univ, hA] at hpart
    dsimp [J, degB]
    omega
  have hdegB_mono : (univ.filter fun x : A => (x, b) ∈ E).card ≤ degB b :=
    card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, hEsub (mem_filter.mp hx).2⟩)
  refine ⟨degA a, b, J, ⟨a, mem_filter.mpr ⟨mem_univ _, hab_not⟩⟩, by omega, by omega, ?_, ?_⟩
  · intro x hx hxb
    exact (mem_filter.mp hx).2 (hEsub hxb)
  · intro x hx
    have hx_not : (x, b) ∉ Estar := (mem_filter.mp hx).2
    have hx_mem : (x, b) ∈ NonEdges := mem_filter.mpr ⟨mem_univ _, hx_not⟩
    have hle := hab_max (x, b) hx_mem
    have hmono : (univ.filter fun y : B => (x, y) ∈ E).card ≤ degA x :=
      card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _, hEsub (mem_filter.mp hy).2⟩)
    dsimp at hle
    omega

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] in
/-- Extract a Hamiltonian path of `G` from a Hamiltonian cycle of the augmented bipartite graph
on `(Option U, I)` where `none` is the universal dummy vertex. -/
private theorem hamiltonian_of_augmented_bipart_cycle
    (I U : Finset V) (hdis : Disjoint U I) (hcover : ∀ x : V, x ∈ U ∨ x ∈ I)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hU : U.card + 1 = n) (hI : I.card = n)
    (f : Fin n ≃ Option U) (g : Fin n ≃ I)
    (hcyc : ∀ i : Fin n,
      (match f i with | none => True | some u => G.Adj u.val (g i).val) ∧
      (match f (i + 1) with | none => True | some u => G.Adj u.val (g i).val)) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hne : NeZero n := ⟨by omega⟩
  -- Rotate so f' 0 = none!
  let k : Fin n := f.symm none
  let rot : Fin n ≃ Fin n :=
    ⟨fun i => k + i, fun i => i - k, fun i => add_sub_cancel_left k i, fun i => add_sub_cancel k i⟩
  let f' : Fin n ≃ Option U := rot.trans f
  let g' : Fin n ≃ I := rot.trans g
  have hf'0 : f' 0 = none := by simp [f', rot, k]
  have hcyc' (i : Fin n) :
      (match f' i with | none => True | some u => G.Adj u.val (g' i).val) ∧
      (match f' (i + 1) with | none => True | some u => G.Adj u.val (g' i).val) := by
    have hi := hcyc (k + i)
    have hstep : k + (i + 1) = (k + i) + 1 := (add_assoc k i 1).symm
    simpa [f', g', rot, hstep] using hi
  -- For any i ≠ 0, f' i = some u for some u : U.
  have hf'_some (i : Fin n) (hi : i ≠ 0) : (f' i).isSome := by
    cases h : f' i with
    | none => exact (hi (f'.injective (h.trans hf'0.symm))).elim
    | some _ => rfl
  -- Define vertex list of length 2*n - 1:
  -- at even index 2*r (r < n): (g' ⟨r, _⟩).val
  -- at odd index 2*r + 1 (r < n - 1): ((f' ⟨r + 1, _⟩).get _).val
  let vert (t : Fin (2 * n - 1)) : V :=
    if ht : t.val % 2 = 0 then
      (g' ⟨t.val / 2, by omega⟩).val
    else
      ((f' ⟨t.val / 2 + 1, by omega⟩).get (hf'_some ⟨t.val / 2 + 1, by omega⟩ (by
        intro he; have := congrArg Fin.val he; simp at this))).val
  let L : List V := List.ofFn vert
  have hLlen : L.length = 2 * n - 1 := List.length_ofFn
  have hLne : L ≠ [] := by
    intro he
    have h0 : L.length = 0 := by rw [he]; rfl
    omega
  have hvert_in (t : Fin (2 * n - 1)) :
      (t.val % 2 = 0 → vert t ∈ I) ∧ (t.val % 2 ≠ 0 → vert t ∈ U) := by
    constructor
    · intro h; simp only [vert, dif_pos h]; exact (g' _).property
    · intro h; simp only [vert, dif_neg h]; exact ((f' _).get _).property
  have hvert_inj : Function.Injective vert := by
    intro s t hst
    by_cases hs : s.val % 2 = 0 <;> by_cases ht : t.val % 2 = 0
    · simp only [vert, dif_pos hs, dif_pos ht] at hst
      have h1 := g'.injective (Subtype.ext hst)
      have hv := congrArg Fin.val h1
      dsimp at hv
      exact Fin.ext (by omega)
    · exfalso
      exact Finset.disjoint_left.mp hdis ((hvert_in t).2 ht) (hst ▸ (hvert_in s).1 hs)
    · exfalso
      exact Finset.disjoint_left.mp hdis ((hvert_in s).2 hs) (hst.symm ▸ (hvert_in t).1 ht)
    · simp only [vert, dif_neg hs, dif_neg ht] at hst
      have hget : ((f' ⟨s.val / 2 + 1, by omega⟩).get _) = ((f' ⟨t.val / 2 + 1, by omega⟩).get _) :=
        Subtype.ext hst
      have hopt : f' ⟨s.val / 2 + 1, by omega⟩ = f' ⟨t.val / 2 + 1, by omega⟩ := by
        rw [← Option.some_get (hf'_some ⟨s.val / 2 + 1, by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this)),
            ← Option.some_get (hf'_some ⟨t.val / 2 + 1, by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this)),
            hget]
      have hv := congrArg Fin.val (f'.injective hopt)
      dsimp at hv
      exact Fin.ext (by omega)
  have hLnd : L.Nodup := List.nodup_ofFn.mpr hvert_inj
  have hLchain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.getElem_ofFn]
    by_cases heven : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [vert, dif_pos heven, dif_neg hodd]
      let r : Fin n := ⟨i / 2, by omega⟩
      have hr1 : r + 1 = ⟨(i + 1) / 2 + 1, by omega⟩ := by
        apply Fin.ext
        rw [fin_val_add_one hn]
        dsimp [r]
        rw [hdiv, Nat.mod_eq_of_lt (by omega)]
      have hc := (hcyc' r).2
      rw [hr1] at hc
      generalize_proofs hp1 hp2 hp3 at hc ⊢
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hp3
      simp only [hu] at hc
      simp only [hu, Option.get_some]
      exact hc.symm
    · have heven' : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [vert, dif_neg heven, dif_pos heven']
      let r : Fin n := ⟨i / 2 + 1, by omega⟩
      have hc := (hcyc' r).1
      have hreq : (⟨(i + 1) / 2, by omega⟩ : Fin n) = r := Fin.ext hdiv
      rw [hreq]
      generalize_proofs hp1 hp2
      have hreq' : (⟨i / 2 + 1, hp1⟩ : Fin n) = r := rfl
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hp2
      have hu' : f' r = some u := hreq' ▸ hu
      simp only [hu'] at hc
      simp only [hu, Option.get_some]
      exact hc
  have hLmem (x : V) : x ∈ L := by
    rw [List.mem_ofFn]
    rcases hcover x with hxU | hxI
    · let idx := f'.symm (some ⟨x, hxU⟩)
      have hidx0 : idx ≠ 0 := by
        intro he
        have := congrArg f' he
        rw [Equiv.apply_symm_apply, hf'0] at this
        simp at this
      have hpos : 1 ≤ idx.val := by
        have : idx.val ≠ 0 := fun hv => hidx0 (Fin.ext hv)
        omega
      refine ⟨⟨2 * idx.val - 1, by omega⟩, ?_⟩
      have hodd : (2 * idx.val - 1) % 2 ≠ 0 := by omega
      simp only [vert, dif_neg hodd]
      have hidx_eq : (⟨(2 * idx.val - 1) / 2 + 1, by omega⟩ : Fin n) = idx := by
        apply Fin.ext; dsimp; omega
      generalize_proofs hp1 hp2
      have hval : f' ⟨(2 * idx.val - 1) / 2 + 1, hp1⟩ = some ⟨x, hxU⟩ := by
        rw [hidx_eq]
        exact Equiv.apply_symm_apply f' _
      simp [hval]
    · let idx := g'.symm ⟨x, hxI⟩
      refine ⟨⟨2 * idx.val, by omega⟩, ?_⟩
      have heven : (2 * idx.val) % 2 = 0 := by omega
      simp only [vert, dif_pos heven]
      have hidx_eq : (⟨(2 * idx.val) / 2, by omega⟩ : Fin n) = idx := by
        apply Fin.ext; dsimp; omega
      rw [hidx_eq]
      simp [idx]
  let p := Walk.ofSupport L hLne hLchain
  have hp := Walk.support_ofSupport hLne hLchain
  have hpath : p.IsPath := Walk.IsPath.mk' (hp.symm ▸ hLnd)
  exact ⟨_, _, p, hpath.isHamiltonian_of_mem (fun x => hp.symm ▸ hLmem x)⟩

/-- Tight-scattering traceability for `α(G) ≤ 2 κ(G)` via Chvátal bipartite closure. -/
theorem traceable_of_tight_indep_le_two_kappa
    (_hG : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card V = 2 * G.indepNum - 1)
    (hle : G.indepNum ≤ 2 * vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let k := vertexConnectivity G
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let U : Finset V := Iᶜ
  have hIcard : I.card = G.indepNum := hI.card_eq
  have hUI : U.card + I.card = Fintype.card V := card_compl_add_card I
  have hUcard : U.card = G.indepNum - 1 := by omega
  have hcover (x : V) : x ∈ U ∨ x ∈ I := by
    by_cases hx : x ∈ I
    · exact Or.inr hx
    · exact Or.inl (mem_compl.mpr hx)
  have hdis : Disjoint U I := Finset.disjoint_left.mpr (fun _ hxU hxI => (mem_compl.mp hxU) hxI)
  let n := G.indepNum
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hcardOpt : Fintype.card (Option U) = n := by
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  have hcardI : Fintype.card I = n := by
    rw [Fintype.card_coe]
    exact hIcard
  let E : Finset (Option U × I) := univ.filter (fun p =>
    match p.1 with
    | none => True
    | some u => G.Adj u.val p.2.val)
  by_cases hcyc : ∃ (f : Fin n ≃ Option U) (g : Fin n ≃ I),
      ∀ i : Fin n, (f i, g i) ∈ E ∧ (f (i + 1), g i) ∈ E
  · obtain ⟨f, g, hfg⟩ := hcyc
    exact hamiltonian_of_augmented_bipart_cycle I U hdis hcover hn2 (by omega) hIcard f g (fun i =>
      ⟨(mem_filter.mp (hfg i).1).2, (mem_filter.mp (hfg i).2).2⟩)
  · exfalso
    obtain ⟨j, b, J, hJ_ne, hj_hi, hj_card, hJ_not, hJ_deg⟩ :=
      bipart_chvatal_obstruction hn2 hcardOpt hcardI E hcyc
    -- Every b ∈ I has degree ≥ k + 1 in E (its ≥ k neighbors in U plus `none`).
    have hdeg_b : k + 1 ≤ (univ.filter fun x : Option U => (x, b) ∈ E).card := by
      let embB : {y // y ∈ G.neighborFinset b.val} → Option U := fun y =>
        some (⟨y.val, mem_compl.mpr (fun hyI =>
          hI.isIndepSet b.property hyI ((G.mem_neighborFinset b.val y.val).mp y.property).ne
            ((G.mem_neighborFinset b.val y.val).mp y.property))⟩ : U)
      have hembB_inj : Function.Injective embB := by
        intro y₁ y₂ he
        dsimp [embB] at he
        exact Subtype.ext (congrArg (Subtype.val : U → V) (Option.some.inj he))
      have hsub : insert none ((G.neighborFinset b.val).attach.image embB) ⊆
          univ.filter (fun x : Option U => (x, b) ∈ E) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
        · obtain ⟨y, _, rfl⟩ := mem_image.mp hx
          exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
            ((G.mem_neighborFinset b.val y.val).mp y.property).symm⟩⟩
      have hnone_not : none ∉ (G.neighborFinset b.val).attach.image embB := by
        simp [embB]
      have hcard_le := card_le_card hsub
      rw [card_insert_of_notMem hnone_not, card_image_of_injective _ hembB_inj, card_attach] at hcard_le
      have hconn := connectivity_le_neighbor_card (G := G) b.val
      change k ≤ (G.neighborFinset b.val).card at hconn
      omega
    -- Every u ∈ U has |N_I(u)| ≤ k + 1 by the induced-star bound.
    have hdeg_u_le (u : U) : (univ.filter fun y : I => (some u, y) ∈ E).card ≤ k + 1 := by
      let S : Finset V := (univ.filter fun y : I => (some u, y) ∈ E).image Subtype.val
      have hScard : S.card = (univ.filter fun y : I => (some u, y) ∈ E).card :=
        card_image_of_injective _ Subtype.val_injective
      have hSubI : (S : Set V) ⊆ (I : Set V) := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_image.mp hx
        exact y.property
      have hstar := star_bound u.val S (hI.isIndepSet.mono hSubI) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp (mem_filter.mp hy).2).2)
      change largestInducedTreeSize G - 2 ≤ k at ht
      omega
    -- Double-counting total edges between U and I:
    have hE_sum : (∑ u : U, (univ.filter fun y : I => (some u, y) ∈ E).card) =
        ∑ y : I, (univ.filter fun u : U => (some u, y) ∈ E).card := by
      have hL (u : U) : (univ.filter fun y : I => (some u, y) ∈ E).card =
          ∑ y : I, if (some u, y) ∈ E then (1 : ℕ) else 0 := by simp
      have hR (y : I) : (univ.filter fun u : U => (some u, y) ∈ E).card =
          ∑ u : U, if (some u, y) ∈ E then (1 : ℕ) else 0 := by simp
      simp_rw [hL, hR]
      exact Finset.sum_comm
    have hE_lo : n * k ≤ ∑ u : U, (univ.filter fun y : I => (some u, y) ∈ E).card := by
      rw [hE_sum]
      calc
        n * k = ∑ _y : I, k := by rw [sum_const, card_univ, hcardI, smul_eq_mul]
        _ ≤ ∑ y : I, (univ.filter fun u : U => (some u, y) ∈ E).card := by
          apply sum_le_sum
          intro y _
          let embY : {x // x ∈ G.neighborFinset y.val} → U := fun x =>
            ⟨x.val, mem_compl.mpr (fun hxI =>
              hI.isIndepSet y.property hxI ((G.mem_neighborFinset y.val x.val).mp x.property).ne
                ((G.mem_neighborFinset y.val x.val).mp x.property))⟩
          have hembY_inj : Function.Injective embY := fun x₁ x₂ he => by
            dsimp [embY] at he
            exact Subtype.ext (congrArg (Subtype.val : U → V) he)
          have hsub : (G.neighborFinset y.val).attach.image embY ⊆
              univ.filter (fun u : U => (some u, y) ∈ E) := by
            intro u hu
            obtain ⟨x, _, rfl⟩ := mem_image.mp hu
            exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
              ((G.mem_neighborFinset y.val x.val).mp x.property).symm⟩⟩
          have hc := card_le_card hsub
          rw [card_image_of_injective _ hembY_inj, card_attach] at hc
          have hconn := connectivity_le_neighbor_card (G := G) y.val
          change k ≤ (G.neighborFinset y.val).card at hconn
          exact hconn.trans hc
    -- Total deficit Δ = ∑ u : U, (k + 1 - deg_E(some u)) ≤ U.card - k ≤ k - 1!
    let D (u : U) : ℕ := k + 1 - (univ.filter fun y : I => (some u, y) ∈ E).card
    have hbal (u : U) : (univ.filter fun y : I => (some u, y) ∈ E).card + D u = k + 1 :=
      Nat.add_sub_of_le (hdeg_u_le u)
    have hsumD : (∑ u : U, (univ.filter fun y : I => (some u, y) ∈ E).card) + ∑ u : U, D u =
        U.card * (k + 1) := by
      rw [← sum_add_distrib, sum_congr rfl (fun u _ => hbal u)]
      simp
    have hDelta_le : ∑ u : U, D u ≤ k - 1 := by
      have h1 : n * k = U.card * k + k := by
        have : n = U.card + 1 := by omega
        rw [this]; ring
      have h2 : U.card * (k + 1) = U.card * k + U.card := by ring
      omega
    -- `none` is adjacent to b in E, so `none ∉ J`, hence J injects into U!
    have hnone_E : (none, b) ∈ E := mem_filter.mpr ⟨mem_univ _, trivial⟩
    have hnone_notJ : none ∉ J := fun h => hJ_not none h hnone_E
    let JU : Finset U := univ.filter (fun u : U => some u ∈ J)
    have hJU_card : JU.card = J.card := by
      have heq : JU.image some = J := by
        ext x
        cases x with
        | none => simp [hnone_notJ]
        | some u => simp [JU]
      rw [← heq, card_image_of_injective _ (Option.some_injective _)]
    -- Case j = 0: impossible since any x ∈ J would have D(x) = k + 1 > k - 1 ≥ Δ!
    have hj_hi' : j ≤ k - 1 := by omega
    by_cases hj0 : j = 0
    · obtain ⟨u, hu⟩ := card_pos.mp (hJU_card ▸ card_pos.mpr hJ_ne)
      have hle' := hJ_deg (some u) (mem_filter.mp hu).2
      have hDu_bal := hbal u
      have hDu : D u = k + 1 := by omega
      have hsingle : D u ≤ ∑ w : U, D w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ u)
      omega
    · have hj_pos : 1 ≤ j := by omega
      have hsumJU : j * (k + 1 - j) ≤ ∑ u ∈ JU, D u := by
        calc
          j * (k + 1 - j) ≤ JU.card * (k + 1 - j) := Nat.mul_le_mul_right _ (by omega)
          _ = ∑ _u ∈ JU, (k + 1 - j) := by simp
          _ ≤ ∑ u ∈ JU, D u := by
            apply sum_le_sum
            intro u hu
            have hle' := hJ_deg (some u) (mem_filter.mp hu).2
            have hDu_bal := hbal u
            omega
      have hsubD : ∑ u ∈ JU, D u ≤ ∑ u : U, D u :=
        sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hquad : k ≤ j * (k + 1 - j) := by
        have h1 : k = (j - 1) + (k - j) + 1 := by omega
        have h2 : j * (k + 1 - j) = ((j - 1) + 1) * ((k - j) + 1) := by
          congr 1 <;> omega
        have h3 : ((j - 1) + 1) * ((k - j) + 1) = (j - 1) * (k - j) + (j - 1) + (k - j) + 1 := by ring
        omega
      omega

end

/-- The boundary tight-scattering triangle case `α(G) = 2 κ(G) + 1`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.CliqueFree 3 →
    Fintype.card V = 2 * G.indepNum - 1 →
    G.indepNum = 2 * vertexConnectivity G + 1 →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The large-independence tight-scattering triangle case `2 κ(G) + 1 < α(G)`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.CliqueFree 3 →
    Fintype.card V = 2 * G.indepNum - 1 →
    2 * vertexConnectivity G + 1 < G.indepNum →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hbound hlarge V _ _ G hG hGc hk halpha ht hscatter htri hcard h3k
  by_cases hle : G.indepNum ≤ 2 * vertexConnectivity G
  · exact traceable_of_tight_indep_le_two_kappa hG hk halpha ht hcard hle
  · by_cases heq : G.indepNum = 2 * vertexConnectivity G + 1
    · exact hbound G hG hGc hk halpha ht hscatter htri hcard heq
    · exact hlarge G hG hGc hk halpha ht hscatter htri hcard (by omega)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H1_R1
