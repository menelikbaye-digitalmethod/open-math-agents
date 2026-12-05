import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R1

/-!
Independent relabelings of an odd-order symmetric square preserve its diagonal transversal.
Orthogonal mates are equivalent to partitions into transversals. For the remaining squares a
near-transversal extends if its missing row and column contain a symbol not yet used.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1

open LatinSquare

theorem odd_involution_fixed {n : ℕ} (hn : Odd n) {f : Fin n → Fin n} (hf : Function.Involutive f) :
    ∃ vertex, f vertex = vertex := by
  classical
  by_contra! hno
  let lower := Finset.univ.filter fun vertex : Fin n => vertex < f vertex
  let upper := Finset.univ.filter fun vertex : Fin n => ¬ vertex < f vertex
  have himage : lower.image f = upper := by
    ext vertex
    simp only [lower, upper, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨source, hlt, rfl⟩
      rw [hf source]; exact not_lt_of_ge hlt.le
    · intro hnlt
      refine ⟨f vertex, ?_, hf vertex⟩
      rw [hf vertex]; exact lt_of_le_of_ne (le_of_not_gt hnlt) (hno vertex)
  have heq : lower.card = upper.card := by rw [← himage, Finset.card_image_of_injective _ hf.injective]
  have hsum : lower.card + upper.card = n := by
    simpa [lower, upper] using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun vertex => vertex < f vertex))
  obtain ⟨half, hhalf⟩ := hn
  omega

theorem symmetric_relabel_transversal {n : ℕ} (hn : Odd n) (L : LatinSquare n)
    (rows cols : Equiv.Perm (Fin n)) (hsym : ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) :
    ∃ σ, IsTransversal L σ := by
  classical
  have diag : Function.Surjective (fun vertex => L.mat (rows vertex) (cols vertex)) := by
    intro symbol
    have uniqueRow (i : Fin n) : Function.Injective (fun j => L.mat (rows i) (cols j)) :=
      (L.row_injective (rows i)).comp cols.injective
    have chooseRow (i : Fin n) : ∃ j, L.mat (rows i) (cols j) = symbol :=
      Finite.surjective_of_injective (uniqueRow i) symbol
    let mate (i : Fin n) := (chooseRow i).choose
    have hits (i : Fin n) : L.mat (rows i) (cols (mate i)) = symbol := (chooseRow i).choose_spec
    have invol : Function.Involutive mate := by
      intro i; apply uniqueRow (mate i)
      exact (hits (mate i)).trans ((hsym (mate i) i).trans (hits i)).symm
    obtain ⟨i, hi⟩ := odd_involution_fixed hn invol
    exact ⟨i, by simpa only [hi] using hits i⟩
  have hdiag := Finite.injective_iff_surjective.mpr diag
  refine ⟨fun i => cols (rows.symm i), cols.injective.comp rows.symm.injective, ?_⟩
  intro i j h
  apply rows.symm.injective; apply hdiag
  simpa using h

theorem mate_iff_partition {n : ℕ} (L : LatinSquare n) :
    (∃ M : LatinSquare n, L.Orthogonal M) ↔
    ∃ trans : Fin n → Fin n → Fin n, (∀ symbol, IsTransversal L (trans symbol)) ∧
      ∀ row, Function.Bijective (fun symbol => trans symbol row) := by
  classical
  constructor
  · rintro ⟨M, orth⟩
    have rowSurj (row : Fin n) := Finite.surjective_of_injective (M.row_injective row)
    let trans (symbol row : Fin n) := (rowSurj row symbol).choose
    have hits (symbol row : Fin n) : M.mat row (trans symbol row) = symbol := (rowSurj row symbol).choose_spec
    refine ⟨trans, ?_, ?_⟩
    · intro symbol
      constructor
      · intro i j heq
        apply M.col_injective (trans symbol i)
        change M.mat i (trans symbol i) = M.mat j (trans symbol i)
        rw [hits, heq, hits]
      · intro i j heq
        have cells : (i, trans symbol i) = (j, trans symbol j) :=
          orth (Prod.ext heq ((hits symbol i).trans (hits symbol j).symm))
        exact congrArg Prod.fst cells
    · intro row
      apply Finite.injective_iff_bijective.mp
      intro a b heq
      exact (hits a row).symm.trans ((congrArg (M.mat row) heq).trans (hits b row))
  · rintro ⟨trans, htrans, hpartition⟩
    let owner (row col : Fin n) := ((hpartition row).2 col).choose
    have owns (row col : Fin n) : trans (owner row col) row = col := ((hpartition row).2 col).choose_spec
    let M : LatinSquare n := {
      mat := owner
      row_injective := by
        intro row i j heq
        exact (owns row i).symm.trans ((congrArg (fun symbol => trans symbol row) heq).trans (owns row j))
      col_injective := by
        intro col i j heq
        change owner i col = owner j col at heq
        apply (htrans (owner i col)).1
        rw [owns, heq, owns] }
    refine ⟨M, ?_⟩
    rintro ⟨i, j⟩ ⟨k, m⟩ heq
    have hsym : L.mat i j = L.mat k m := congrArg Prod.fst heq
    have howner : owner i j = owner k m := congrArg Prod.snd heq
    have hi : i = k := by
      apply (htrans (owner i j)).2
      change L.mat i (trans (owner i j) i) = L.mat k (trans (owner i j) k)
      rw [owns, howner, owns]; exact hsym
    subst k
    exact Prod.ext rfl ((owns i j).symm.trans ((congrArg (fun symbol => trans symbol i) howner).trans (owns i m)))

theorem complete_near {n : ℕ} (L : LatinSquare n) (ρ σ : Fin (n - 1) → Fin n) (near : IsNearTransversal L ρ σ)
    (row col : Fin n) (notrow : ∀ index, ρ index ≠ row) (notcol : ∀ index, σ index ≠ col)
    (unused : ∀ index, L.mat (ρ index) (σ index) ≠ L.mat row col) : ∃ full, IsTransversal L full := by
  classical
  cases n with
  | zero => exact Fin.elim0 row
  | succ n =>
    let rows : Fin (n + 1) → Fin (n + 1) := Fin.snoc ρ row
    let cols : Fin (n + 1) → Fin (n + 1) := Fin.snoc σ col
    have extend {f : Fin n → Fin (n + 1)} {extra : Fin (n + 1)} (hf : Function.Injective f)
        (he : ∀ index, f index ≠ extra) : Function.Injective (Fin.snoc f extra : Fin (n + 1) → Fin (n + 1)) := by
      apply Fin.snoc_injective_of_injective hf
      rintro ⟨index, h⟩; exact he index h
    have rowsInj : Function.Injective rows := extend near.1 notrow
    have colsInj : Function.Injective cols := extend near.2.1 notcol
    have symbolsInj : Function.Injective (fun i => L.mat (rows i) (cols i)) := by
      have h := extend near.2.2 unused
      have eqf : (fun i => L.mat (rows i) (cols i)) = Fin.snoc (fun j => L.mat (ρ j) (σ j)) (L.mat row col) := by
        funext i; induction i using Fin.lastCases <;> simp [rows, cols]
      rw [eqf]; exact h
    let rowEquiv := Equiv.ofBijective rows (Finite.injective_iff_bijective.mp rowsInj)
    refine ⟨fun i => cols (rowEquiv.symm i), colsInj.comp rowEquiv.symm.injective, ?_⟩
    intro i j h
    apply rowEquiv.symm.injective; apply symbolsInj
    change L.mat (rowEquiv (rowEquiv.symm i)) (cols (rowEquiv.symm i)) =
      L.mat (rowEquiv (rowEquiv.symm j)) (cols (rowEquiv.symm j))
    simpa using h

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → (∃ ρ σ, IsNearTransversal L ρ σ) →
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ index, ρ index ≠ row) ∧ (∀ index, σ index ≠ col) ∧
      ∀ index, L.mat (ρ index) (σ index) ≠ L.mat row col

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1.H2 := by
  classical
  intro getNear complete n odd L nongroup
  by_cases symmetric : ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)
  · obtain ⟨rows, cols, h⟩ := symmetric
    exact symmetric_relabel_transversal odd L rows cols h
  by_cases mate : ∃ M : LatinSquare n, L.Orthogonal M
  · obtain ⟨trans, htrans, _⟩ := (mate_iff_partition L).mp mate
    have hn : 0 < n := by obtain ⟨half, hhalf⟩ := odd; omega
    exact ⟨trans ⟨0, hn⟩, htrans ⟨0, hn⟩⟩
  have near := getNear n odd L nongroup symmetric mate
  obtain ⟨ρ, σ, row, col, hnear, hr, hc, hsym⟩ := complete n odd L nongroup symmetric mate near
  exact complete_near L ρ σ hnear row col hr hc hsym

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1
