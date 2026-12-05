import OMAStatements.S_mo_494943
import Mathlib

namespace OMA.Proof_mo_494943

def outM : Fin 9 → Finset (Fin 30)
  | 0 => {1, 2, 4, 6, 8}
  | 1 => {0, 2, 3, 6, 7}
  | 2 => {0, 1, 4, 7, 8}
  | 3 => {0, 5, 6, 7, 8}
  | 4 => {1, 3, 6, 7, 8}
  | 5 => {2, 4, 6, 7, 8}
  | 6 => {2, 3, 4, 7, 8}
  | 7 => {0, 3, 4, 6, 8}
  | 8 => {1, 3, 4, 6, 7}

def embed21 (k : ZMod 21) : Fin 30 :=
  ⟨9 + k.val, by have hk := k.val_lt; omega⟩

def counterOut (v : Fin 30) : Finset (Fin 30) :=
  if h : v.val < 9 then
    outM ⟨v.val, h⟩
  else
    let k : ℕ := v.val - 9
    {0, 1, 2, ⟨9 + (k + 1) % 21, by omega⟩, ⟨9 + (k + 2) % 21, by omega⟩}

lemma counterOut_isOutRegular5 : OMA.S_mo_494943.IsOutRegular5 counterOut := by
  intro v
  fin_cases v <;> decide

def okM (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Fin 3) : Bool :=
  (c0 == c1 || c0 == c2 || c0 == c4 || c0 == c6 || c0 == c8) &&
  (c1 == c0 || c1 == c2 || c1 == c3 || c1 == c6 || c1 == c7) &&
  (c2 == c0 || c2 == c1 || c2 == c4 || c2 == c7 || c2 == c8) &&
  (c3 == c0 || c3 == c5 || c3 == c6 || c3 == c7 || c3 == c8) &&
  (c4 == c1 || c4 == c3 || c4 == c6 || c4 == c7 || c4 == c8) &&
  (c5 == c2 || c5 == c4 || c5 == c6 || c5 == c7 || c5 == c8) &&
  (c6 == c2 || c6 == c3 || c6 == c4 || c6 == c7 || c6 == c8) &&
  (c7 == c0 || c7 == c3 || c7 == c4 || c7 == c6 || c7 == c8) &&
  (c8 == c1 || c8 == c3 || c8 == c4 || c8 == c6 || c8 == c7)

lemma okM_false : ∀ c3 c4 c5 c6 c7 c8 : Fin 3,
    okM 0 1 2 c3 c4 c5 c6 c7 c8 = false := by
  decide

lemma exists_missing_or_distinct : ∀ a b c : Fin 3,
    (∃ x : Fin 3, a ≠ x ∧ b ≠ x ∧ c ≠ x) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  decide

lemma perm_spec : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    let π := fun x : Fin 3 => if x = a then (0 : Fin 3) else if x = b then 1 else 2
    π a = 0 ∧ π b = 1 ∧ π c = 2 ∧ ∀ x y : Fin 3, π x = π y ↔ x = y := by
  decide

lemma exists_missing_color_on_S (f : Fin 30 → Fin 3)
    (hgood : ∀ v, ∃ w ∈ counterOut v, f w = f v) :
    ∃ c : Fin 3, f 0 ≠ c ∧ f 1 ≠ c ∧ f 2 ≠ c := by
  rcases exists_missing_or_distinct (f 0) (f 1) (f 2) with hmiss | ⟨h01, h02, h12⟩
  · exact hmiss
  · exfalso
    have hps := perm_spec (f 0) (f 1) (f 2) h01 h02 h12
    dsimp only at hps
    set π : Fin 3 → Fin 3 := fun x => if x = f 0 then 0 else if x = f 1 then 1 else 2
    rcases hps with ⟨hπ0, hπ1, hπ2, hπinj⟩
    let g : Fin 9 → Fin 3 := fun i => π (f ⟨i.val, by omega⟩)
    have hg0 : g 0 = 0 := hπ0
    have hg1 : g 1 = 1 := hπ1
    have hg2 : g 2 = 2 := hπ2
    have hstep : ∀ i : Fin 9, ∃ w ∈ outM i, π (f w) = g i := by
      intro i
      rcases hgood ⟨i.val, by omega⟩ with ⟨w, hw, hfw⟩
      refine ⟨w, ?_, ?_⟩
      · simpa [counterOut, i.isLt] using hw
      · exact congrArg π hfw
    have h0 : (g 0 == g 1 || g 0 == g 2 || g 0 == g 4 || g 0 == g 6 || g 0 == g 8) = true := by
      rcases hstep 0 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h1 : (g 1 == g 0 || g 1 == g 2 || g 1 == g 3 || g 1 == g 6 || g 1 == g 7) = true := by
      rcases hstep 1 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h2 : (g 2 == g 0 || g 2 == g 1 || g 2 == g 4 || g 2 == g 7 || g 2 == g 8) = true := by
      rcases hstep 2 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h3 : (g 3 == g 0 || g 3 == g 5 || g 3 == g 6 || g 3 == g 7 || g 3 == g 8) = true := by
      rcases hstep 3 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h4 : (g 4 == g 1 || g 4 == g 3 || g 4 == g 6 || g 4 == g 7 || g 4 == g 8) = true := by
      rcases hstep 4 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h5 : (g 5 == g 2 || g 5 == g 4 || g 5 == g 6 || g 5 == g 7 || g 5 == g 8) = true := by
      rcases hstep 5 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h6 : (g 6 == g 2 || g 6 == g 3 || g 6 == g 4 || g 6 == g 7 || g 6 == g 8) = true := by
      rcases hstep 6 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h7 : (g 7 == g 0 || g 7 == g 3 || g 7 == g 4 || g 7 == g 6 || g 7 == g 8) = true := by
      rcases hstep 7 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have h8 : (g 8 == g 1 || g 8 == g 3 || g 8 == g 4 || g 8 == g 6 || g 8 == g 7) = true := by
      rcases hstep 8 with ⟨w, hw, hfw⟩
      simp only [outM, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [g, hfw]
    have hok : okM (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) = true := by
      simp only [okM, h0, h1, h2, h3, h4, h5, h6, h7, h8, Bool.and_self]
    rw [hg0, hg1, hg2, okM_false] at hok
    exact Bool.false_ne_true hok

lemma embed21_injective : Function.Injective embed21 := by
  intro a b h
  have hv : a.val = b.val := by
    have h1 := congrArg Fin.val h
    dsimp [embed21] at h1
    omega
  exact (ZMod.val_injective 21) hv

lemma counterOut_embed21 (k : ZMod 21) :
    counterOut (embed21 k) = {0, 1, 2, embed21 (k + 1), embed21 (k + 2)} := by
  have hge : ¬ ((embed21 k).val < 9) := by
    dsimp [embed21]
    omega
  simp only [counterOut, hge, ↓reduceDIte]
  have hk1 : (k + 1).val = (k.val + 1) % 21 := by
    rw [ZMod.val_add]
    have h1 : (1 : ZMod 21).val = 1 := rfl
    rw [h1]
  have hk2 : (k + 2).val = (k.val + 2) % 21 := by
    rw [ZMod.val_add]
    have h2 : (2 : ZMod 21).val = 2 := rfl
    rw [h2]
  have heq1 : (⟨9 + ((embed21 k).val - 9 + 1) % 21, by omega⟩ : Fin 30) = embed21 (k + 1) := by
    apply Fin.ext
    dsimp [embed21]
    rw [hk1]
    omega
  have heq2 : (⟨9 + ((embed21 k).val - 9 + 2) % 21, by omega⟩ : Fin 30) = embed21 (k + 2) := by
    apply Fin.ext
    dsimp [embed21]
    rw [hk2]
    omega
  rw [heq1, heq2]

lemma zmod21_card_ge_11 (C : Finset (ZMod 21)) (hne : C.Nonempty)
    (hstep : ∀ k ∈ C, k + 1 ∈ C ∨ k + 2 ∈ C) : 11 ≤ C.card := by
  have hcover : (Finset.univ : Finset (ZMod 21)) ⊆ C ∪ C.image (· + 1) := by
    intro x _
    by_contra hx
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
    have hx0 : x ∉ C := hx.1
    have hx1 : x - 1 ∉ C := fun h => hx.2 (x - 1) h (by ring)
    have hwalk : ∀ n : ℕ, x - (n : ZMod 21) ∉ C ∧ x - ((n + 1 : ℕ) : ZMod 21) ∉ C := by
      intro n
      induction n with
      | zero =>
        simpa using And.intro hx0 hx1
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        intro hmem
        rcases hstep _ hmem with h1 | h2
        · have : x - ((n + 1 + 1 : ℕ) : ZMod 21) + 1 = x - ((n + 1 : ℕ) : ZMod 21) := by
            push_cast
            ring
          rw [this] at h1
          exact ih.2 h1
        · have : x - ((n + 1 + 1 : ℕ) : ZMod 21) + 2 = x - (n : ZMod 21) := by
            push_cast
            ring
          rw [this] at h2
          exact ih.1 h2
    rcases hne with ⟨y, hy⟩
    have hcontra := (hwalk (x - y).val).1
    rw [ZMod.natCast_zmod_val] at hcontra
    have hxy : x - (x - y) = y := by ring
    rw [hxy] at hcontra
    exact hcontra hy
  have hcard1 : 21 ≤ (C ∪ C.image (· + 1)).card := by
    have huniv : (Finset.univ : Finset (ZMod 21)).card = 21 := by decide
    have hle := Finset.card_le_card hcover
    omega
  have hcard2 : (C ∪ C.image (· + 1)).card ≤ C.card + (C.image (· + 1)).card :=
    Finset.card_union_le _ _
  have hcard3 : (C.image (· + 1)).card ≤ C.card := Finset.card_image_le
  omega

lemma no_good_partition : ¬ ∃ f : Fin 30 → Fin 3, OMA.S_mo_494943.IsGoodPartition counterOut f := by
  rintro ⟨f, hcard, hgood⟩
  rcases exists_missing_color_on_S f hgood with ⟨c, hf0, hf1, hf2⟩
  let C : Finset (ZMod 21) := Finset.univ.filter (fun k : ZMod 21 => f (embed21 k) = c)
  have hCle : C.card ≤ 10 := by
    have hsub : C.image embed21 ⊆ Finset.univ.filter (fun v : Fin 30 => f v = c) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ embed21_injective, hcard c] at h1
    exact h1
  have hCne : C.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : Finset.univ.filter (fun v : Fin 30 => f v = c) ⊆ ({3, 4, 5, 6, 7, 8} : Finset (Fin 30)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases h9 : v.val < 9
      · have hne0 : v ≠ 0 := fun h => hf0 (by rwa [← h])
        have hne1 : v ≠ 1 := fun h => hf1 (by rwa [← h])
        have hne2 : v ≠ 2 := fun h => hf2 (by rwa [← h])
        have hge3 : 3 ≤ v.val := by
          by_contra hlt
          have hval : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
          rcases hval with h | h | h
          · exact hne0 (Fin.ext h)
          · exact hne1 (Fin.ext h)
          · exact hne2 (Fin.ext h)
        have hcases : v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with h | h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; left; exact Fin.ext h
        · right; right; right; right; right; exact Fin.ext h
      · exfalso
        let k : ZMod 21 := ((v.val - 9 : ℕ) : ZMod 21)
        have hkval : k.val = v.val - 9 := by
          dsimp [k]
          rw [ZMod.val_natCast]
          exact Nat.mod_eq_of_lt (by omega)
        have hemb : embed21 k = v := by
          apply Fin.ext
          dsimp [embed21]
          rw [hkval]
          omega
        have hkC : k ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hemb]
        rw [hne] at hkC
        exact Finset.notMem_empty k hkC
    have hle := Finset.card_le_card hsub
    rw [hcard c] at hle
    have h6 : ({3, 4, 5, 6, 7, 8} : Finset (Fin 30)).card = 6 := by decide
    omega
  have hCstep : ∀ k ∈ C, k + 1 ∈ C ∨ k + 2 ∈ C := by
    intro k hk
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hgood (embed21 k) with ⟨w, hw, hfw⟩
    rw [counterOut_embed21] at hw
    rw [hk] at hfw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd hfw hf0
    · exact absurd hfw hf1
    · exact absurd hfw hf2
    · exact Or.inl hfw
    · exact Or.inr hfw
  have hCge := zmod21_card_ge_11 C hCne hCstep
  omega

end OMA.Proof_mo_494943

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_494943.main) := by
  intro h
  exact OMA.Proof_mo_494943.no_good_partition (h OMA.Proof_mo_494943.counterOut OMA.Proof_mo_494943.counterOut_isOutRegular5)
