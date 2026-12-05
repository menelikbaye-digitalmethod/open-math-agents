import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3

-- Credit: @Oceanswave
/-!
# Sumner's universal tournament conjecture for directed paths

Proves `SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H1` via Rédei's theorem:
any nodup list of vertices in a tournament can be permuted into a directed path by inductive
insertion. Applying this to `Finset.univ.toList` gives a Hamiltonian directed path of length
`2n - 2 ≥ n` (`n ≥ 2`), whose first `n` vertices embed any directed path on `n` vertices.
-/

private lemma insert_chain {V : Type*} (R : V → V → Prop) (hT : ∀ u v, u ≠ v → R u v ∨ R v u)
    (x : V) : ∀ L : List V, x ∉ L → L.IsChain R →
      ∃ L' : List V, L'.Perm (x :: L) ∧ L'.IsChain R ∧
        ∀ u, R u x → (L = [] ∨ ∃ b t, L = b :: t ∧ R u b) → ∃ b' t', L' = b' :: t' ∧ R u b'
  | [], _, _ => ⟨[x], .refl _, by simp, fun _ h _ ↦ ⟨x, [], rfl, h⟩⟩
  | a :: t, hmem, hp => by
    rcases hT x a (fun h ↦ hmem (List.mem_cons.mpr (Or.inl h))) with hxa | hax
    · exact ⟨x :: a :: t, .refl _, List.isChain_cons_cons.mpr ⟨hxa, hp⟩,
        fun _ h _ ↦ ⟨x, a :: t, rfl, h⟩⟩
    · have ⟨ht, htail⟩ : t.IsChain R ∧ (t = [] ∨ ∃ b t', t = b :: t' ∧ R a b) := by
        cases t with
        | nil => exact ⟨.nil, Or.inl rfl⟩
        | cons b t' =>
          exact ⟨(List.isChain_cons_cons.mp hp).2, Or.inr ⟨b, t', rfl, (List.isChain_cons_cons.mp hp).1⟩⟩
      obtain ⟨L'', hperm, hp'', hhd⟩ :=
        insert_chain R hT x t (fun h ↦ hmem (List.mem_cons.mpr (Or.inr h))) ht
      obtain ⟨b', t', rfl, hab'⟩ := hhd a hax htail
      refine ⟨a :: b' :: t', (hperm.cons a).trans (.swap _ _ _),
        List.isChain_cons_cons.mpr ⟨hab', hp''⟩, ?_⟩
      rintro u _ (hnil | ⟨_, _, heq, hub⟩)
      · cases hnil
      · cases heq
        exact ⟨a, b' :: t', rfl, hub⟩

private lemma sort_chain {V : Type*} (R : V → V → Prop) (hT : ∀ u v, u ≠ v → R u v ∨ R v u) :
    ∀ L : List V, L.Nodup → ∃ L' : List V, L'.Perm L ∧ L'.IsChain R
  | [], _ => ⟨[], .refl _, .nil⟩
  | x :: t, hnd => by
    obtain ⟨hxt, hndt⟩ := List.nodup_cons.mp hnd
    obtain ⟨L₁, hp₁, hc₁⟩ := sort_chain R hT t hndt
    obtain ⟨L₂, hp₂, hc₂, _⟩ := insert_chain R hT x L₁ (fun h ↦ hxt (hp₁.subset h)) hc₁
    exact ⟨L₂, hp₂.trans (hp₁.cons x), hc₂⟩

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3.H1 := by
  intro n hn W _ _ D _ _ _ ⟨f, hf⟩ V _ _ G _ hV hG
  have hT : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u := fun u v huv ↦ by
    by_cases h : G.Adj u v
    · exact Or.inl h
    · exact Or.inr (not_not.mp fun h' ↦ h ((hG.2 u v huv).mpr h'))
  obtain ⟨L, hperm, hc⟩ := sort_chain G.Adj hT Finset.univ.toList (Finset.nodup_toList _)
  have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hle : n ≤ L.length := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, hV]; omega
  have hget : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i = j → L[i]'hi = L[j]'hj := by
    rintro i _ hi hj rfl; rfl
  refine ⟨⟨fun w ↦ L[(f w).val]'(lt_of_lt_of_le (f w).isLt hle), fun {u v} huv ↦ ?_⟩,
    fun u v heq ↦ f.injective (Fin.ext (hnd.getElem_inj_iff.mp heq))⟩
  have hvu : (f v).val = (f u).val + 1 := (hf u v).mp huv
  have hi : (f u).val + 1 < L.length := hvu ▸ lt_of_lt_of_le (f v).isLt hle
  rw [hget (lt_of_lt_of_le (f v).isLt hle) hi hvu]
  exact List.isChain_iff_getElem.mp hc (f u).val hi
