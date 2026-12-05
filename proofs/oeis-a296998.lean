import OMAStatements.S_oeis_a296998

namespace FourPoint

open Finset OMA.S_oeis_a296998

def gridEmbed {m n : ℕ} (h : m ≤ n) : Grid m ↪ Grid n where
  toFun p := (Fin.castLE h p.1, Fin.castLE h p.2)
  inj' := by
    intro p q he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun r => r.1.val) he
    · apply Fin.ext
      exact congrArg (fun r => r.2.val) he

theorem bad_embed {m n : ℕ} (h : m ≤ n) (p q r : Grid m) :
    badTriple n (gridEmbed h p) (gridEmbed h q) (gridEmbed h r) ↔ badTriple m p q r := by
  have h1 (p : Grid m) : (gridEmbed h p).1.val = p.1.val := rfl
  have h2 (p : Grid m) : (gridEmbed h p).2.val = p.2.val := rfl
  simp only [badTriple, ne_eq, (gridEmbed h).injective.eq_iff, Fin.ext_iff, h1, h2]

theorem good_embed {m n : ℕ} (h : m ≤ n) (s : Finset (Grid m)) (hs : good m s) :
    good n (s.map (gridEmbed h)) := by
  refine ⟨by simpa using hs.1, ?_⟩
  intro p hp q hq r hr
  obtain ⟨p,hp0,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q,hq0,rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨r,hr0,rfl⟩ := Finset.mem_map.mp hr
  simpa [bad_embed] using hs.2 p hp0 q hq0 r hr0

theorem a_mono {m n : ℕ} (h : m ≤ n) : a296998 m ≤ a296998 n := by
  classical
  unfold a296998
  apply Finset.card_le_card_of_injOn (fun s => s.map (gridEmbed h))
  · intro s hs
    have hgood : good m s := (Finset.mem_filter.mp hs).2
    apply Finset.mem_filter.mpr
    exact ⟨by simp [subsets], good_embed h s hgood⟩
  · intro s hs t ht heq
    exact Finset.map_injective (gridEmbed h) heq

/-- Four points on the diagonal form an admissible placement. -/
theorem a_four_pos : 0 < a296998 4 := by
  classical
  let diag : Fin 4 ↪ Grid 4 := ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩
  let s := Finset.univ.map diag
  have good_diag : good 4 s := by
    refine ⟨by simp [s], ?_⟩
    intro p hp q hq r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    rintro (⟨hne, _, _, heq, _⟩ | ⟨hne, _, _, heq, _⟩)
    · exact hne (congrArg diag (show i = j from heq))
    · exact hne (congrArg diag (show i = j from heq))
  apply Finset.card_pos.mpr
  exact ⟨s, Finset.mem_filter.mpr ⟨by simp [subsets], good_diag⟩⟩

lemma upper (n : ℕ) : a296998 n ≤ n ^ 8 := by
  classical
  calc
    a296998 n ≤ ((Finset.univ : Finset (Grid n)).powersetCard 4).card := by
      apply Finset.card_le_card
      intro s hs
      have hs' : good n s := (Finset.mem_filter.mp hs).2
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact hs'.1
    _ = (n * n).choose 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ ≤ (n * n) ^ 4 := Nat.choose_le_pow _ _
    _ = n ^ 8 := by ring


/-- Doubling at every twenty-first step eventually exceeds the grid bound. -/
theorem impossible_growth (a : ℕ → ℕ) (h4 : 1 ≤ a 4)
    (upper : ∀ n, a n ≤ n ^ 8)
    (step : ∀ m, 1 ≤ m → 2 * a m ≤ a (m + 21)) : False := by
  have growth (k : ℕ) : 2 ^ k ≤ a (4 + 21 * k) := by
    induction k with
    | zero => simpa using h4
    | succ k ih =>
      rw [pow_succ, show 4 + 21 * (k + 1) = (4 + 21 * k) + 21 by omega]
      exact (by omega : 2 ^ k * 2 ≤ 2 * a (4 + 21 * k)).trans (step _ (by omega))
  have h := (growth 128).trans (upper _)
  exact (by decide : ¬ ((2 : ℕ) ^ 128 ≤ (4 + 21 * 128) ^ 8)) h

end FourPoint

open OMA.S_oeis_a296998

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a296998.main) := by
  intro h
  -- The final signed terms follow a prefix whose value is a natural number.
  apply FourPoint.impossible_growth a296998 FourPoint.a_four_pos FourPoint.upper
  intro m hm
  have mono : Monotone a296998 := fun _ _ hmn => FourPoint.a_mono hmn
  have h31 : a296998 (m + 21 - 20) ≤ a296998 (m + 21 - 18) := mono (by omega)
  have h20 : a296998 m ≤ a296998 (m + 21 - 19) := mono (by omega)
  have tail_bound (b : ℕ) : 2 * a296998 m ≤
      b + 3 * a296998 (m + 21 - 18) + a296998 (m + 21 - 19) -
      3 * a296998 (m + 21 - 20) + a296998 (m + 21 - 21) := by
    rw [Nat.add_sub_cancel]
    omega
  rw [h (m + 21) (by omega)]
  exact tail_bound _
