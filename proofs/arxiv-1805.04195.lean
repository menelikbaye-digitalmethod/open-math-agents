import OMAStatements.S_arxiv_1805_04195

/-!
The proof follows Theorem 4 of Ergemlidze, Győri, Methuku, Salia, Tompkins, and Zamora
(https://arxiv.org/abs/1808.07687). It uses Hall's theorem and a longest matched
Berge path to find a dense set of r + 1 vertices. Induction splits the hypergraph
at the attachment vertex of an outside component. For r = 2, the dense set
contains all three edges of a triangle.
-/

namespace Proof_S_arxiv_1805_04195

open Finset

variable {α : Type*} [DecidableEq α]

private def Cycle (H : Finset (Finset α)) (l : ℕ) : Prop :=
  ∃ (v : ℕ → α) (e : ℕ → Finset α),
    Set.InjOn v (Set.Iio l) ∧ Set.InjOn e (Set.Iio l) ∧
      ∀ i, i < l → e i ∈ H ∧ v i ∈ e i ∧ v ((i + 1) % l) ∈ e i

private def Short (H : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ l, r + 2 ≤ l → ¬ Cycle H l

private def Path (H : Finset (Finset α)) (l : ℕ) (v : ℕ → α)
    (e : ℕ → Finset α) : Prop :=
  Set.InjOn v (Set.Iio (l + 1)) ∧ Set.InjOn e (Set.Iio l) ∧
    ∀ i, i < l → e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i

omit [DecidableEq α] in
private lemma cycle_mono {H K : Finset (Finset α)} {l : ℕ}
    (h : H ⊆ K) : Cycle H l → Cycle K l := by
  rintro ⟨v, e, hv, he, hinc⟩
  exact ⟨v, e, hv, he, fun i hi => ⟨h (hinc i hi).1, (hinc i hi).2⟩⟩

omit [DecidableEq α] in
private lemma cycle_of_closed {H : Finset (Finset α)} {l : ℕ}
    {v : ℕ → α} {e : ℕ → Finset α} (hclose : v l = v 0)
    (hv : Set.InjOn v (Set.Iio l)) (he : Set.InjOn e (Set.Iio l))
    (hinc : ∀ i, i < l → e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) : Cycle H l := by
  refine ⟨v, e, hv, he, fun i hi => ⟨(hinc i hi).1, (hinc i hi).2.1, ?_⟩⟩
  by_cases h : i + 1 = l
  · rw [h, Nat.mod_self, ← hclose]
    exact h ▸ (hinc i hi).2.2
  · rw [Nat.mod_eq_of_lt (show i + 1 < l by omega)]
    exact (hinc i hi).2.2

private lemma card_indices {v : ℕ → α} {T : Finset α} {l : ℕ}
    (hv : Set.InjOn v (Set.Iio l)) (hT : ∀ i < l, v i ∈ T) : l ≤ T.card := by
  have hsub : (range l).image v ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hT i (mem_range.mp hi)
  simpa [card_image_of_injOn (s := range l) (by simpa using hv)] using card_le_card hsub

private def Matching (T : Finset α) (H : Finset (Finset α))
    (f : α → Finset α) : Prop :=
  Set.InjOn f T ∧ ∀ x ∈ T, f x ∈ H ∧ x ∈ f x

private def Matched (T : Finset α) (f : α → Finset α)
    (m : ℕ) (w : ℕ → α) : Prop :=
  Set.InjOn w (Set.Iio (m + 1)) ∧ (∀ i ≤ m, w i ∈ T) ∧
    ∀ i < m, w (i + 1) ∈ f (w i)

private lemma longest_matched {T : Finset α} {H : Finset (Finset α)}
    (hT : T.Nonempty) (hf : ∃ f, Matching T H f) :
    ∃ m f w, Matching T H f ∧ Matched T f m w ∧
      ∀ k g z, Matching T H g → Matched T g k z → k ≤ m := by
  classical
  let P (m : ℕ) := ∃ f w, Matching T H f ∧ Matched T f m w
  have h0 : P 0 := by
    obtain ⟨x, hx⟩ := hT
    obtain ⟨f, hf⟩ := hf
    refine ⟨f, fun _ => x, hf, ?_, ?_, ?_⟩
    · intro i hi j hj _
      change i < 0 + 1 at hi
      change j < 0 + 1 at hj
      omega
    · exact fun _ _ => hx
    · simp
  let m := Nat.findGreatest P T.card
  obtain ⟨f, w, hf, hw⟩ : P m := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨m, f, w, hf, hw, fun k g z hg hz => ?_⟩
  have hcard := card_indices hz.1 (fun i hi => hz.2.1 i (by omega))
  exact Nat.le_findGreatest (by omega) ⟨g, z, hg, hz⟩

private def tailSet (w : ℕ → α) (m r : ℕ) : Finset α :=
  (Icc (m - r) m).image w

private lemma mem_tailSet {w : ℕ → α} {m r : ℕ} {x : α} :
    x ∈ tailSet w m r ↔ ∃ i, m - r ≤ i ∧ i ≤ m ∧ w i = x := by
  simp [tailSet, and_assoc]

/-- An endpoint edge cannot extend a longest matched path or close a long cycle. -/
private lemma matched_last {T : Finset α} {H : Finset (Finset α)} {r m : ℕ}
    {f : α → Finset α} {w : ℕ → α} (hshort : Short H r)
    (hf : Matching T H f) (hw : Matched T f m w)
    (hsub : ∀ e ∈ H, e ⊆ T)
    (hmax : ∀ k g z, Matching T H g → Matched T g k z → k ≤ m) :
    f (w m) ⊆ tailSet w m r := by
  classical
  intro x hx
  have hxT := hsub _ (hf.2 _ (hw.2.1 m le_rfl)).1 hx
  by_cases h : ∃ i ≤ m, w i = x
  · obtain ⟨i, hi, rfl⟩ := h
    by_cases hnear : m - r ≤ i
    · exact mem_tailSet.mpr ⟨i, hnear, hi, rfl⟩
    · let l := m + 1 - i
      have hlarge : r + 2 ≤ l := by dsimp [l]; omega
      refine (hshort l hlarge ⟨fun j => w (i + j), fun j => f (w (i + j)), ?_, ?_, ?_⟩).elim
      · intro a ha b hb hab
        change a < l at ha
        change b < l at hb
        have := hw.1 (show i + a < m + 1 by dsimp [l] at ha; omega)
          (show i + b < m + 1 by dsimp [l] at hb; omega) hab
        omega
      · intro a ha b hb hab
        change a < l at ha
        change b < l at hb
        have hia : i + a ≤ m := by dsimp [l] at ha; omega
        have hib : i + b ≤ m := by dsimp [l] at hb; omega
        have := hw.1 (show i + a < m + 1 by omega) (show i + b < m + 1 by omega)
          (hf.1 (hw.2.1 _ hia) (hw.2.1 _ hib) hab)
        omega
      · intro j hj
        have hjm : i + j ≤ m := by dsimp [l] at hj; omega
        refine ⟨(hf.2 _ (hw.2.1 _ hjm)).1, (hf.2 _ (hw.2.1 _ hjm)).2, ?_⟩
        change w (i + ((j+1) % l)) ∈ f (w (i+j))
        by_cases hlt : i + j < m
        · rw [Nat.mod_eq_of_lt (show j + 1 < l by dsimp [l]; omega), ← Nat.add_assoc]
          exact hw.2.2 _ hlt
        · have hlast : i + j = m := by omega
          rw [show j + 1 = l by dsimp [l]; omega, Nat.mod_self, Nat.add_zero, hlast]
          exact hx
  · let z (i : ℕ) := if i ≤ m then w i else x
    have hz : Matched T f (m + 1) z := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj hij
        change i < m + 1 + 1 at hi
        change j < m + 1 + 1 at hj
        by_cases hi' : i ≤ m <;> by_cases hj' : j ≤ m
        · exact hw.1 (show i < m + 1 by omega) (show j < m + 1 by omega)
            (by simpa [z, hi', hj'] using hij)
        · exact (h ⟨i, hi', by simpa [z, hi', hj'] using hij⟩).elim
        · exact (h ⟨j, hj', by simpa [z, hi', hj'] using hij.symm⟩).elim
        · omega
      · intro i _
        by_cases hi : i ≤ m
        · simpa [z, hi] using hw.2.1 i hi
        · simpa [z, hi] using hxT
      · intro i hi
        by_cases hi' : i < m
        · simpa [z, show i ≤ m by omega, show i + 1 ≤ m by omega] using hw.2.2 i hi'
        · have heq : i = m := by omega
          subst i
          simpa [z] using hx
    have := hmax _ _ _ hf hz
    omega

/-- Rotating at a vertex in the endpoint edge makes its original matched edge the
endpoint edge of another longest path. -/
private lemma matched_rotate {T : Finset α} {H : Finset (Finset α)} {r m : ℕ}
    {f : α → Finset α} {w : ℕ → α} (hshort : Short H r)
    (hf : Matching T H f) (hw : Matched T f m w)
    (hsub : ∀ e ∈ H, e ⊆ T)
    (hmax : ∀ k g z, Matching T H g → Matched T g k z → k ≤ m)
    {i : ℕ} (hi : i < m) (hine : m - r ≤ i) (hclose : w i ∈ f (w m)) :
    f (w i) ⊆ tailSet w m r := by
  classical
  let σ (j : ℕ) := if j < i then j else if j = i then m else j - 1
  have hσ (j : ℕ) (hj : j ≤ m) : σ j ≤ m := by
    dsimp [σ]
    split
    · exact hj
    · split <;> omega
  let s : Fin (m + 1) → Fin (m + 1) := fun j => ⟨σ j, by have := hσ j (by omega); omega⟩
  have hsinj : Function.Injective s := by
    intro a b hab
    have he : σ a = σ b := congrArg Fin.val hab
    apply Fin.ext
    dsimp [σ] at he
    have ha := a.isLt
    have hb := b.isLt
    split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> omega
  let p : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective s hsinj.bijective_of_finite
  let b : Fin (m + 1) ↪ α := ⟨fun j => w j, fun a b h => Fin.ext (hw.1 a.isLt b.isLt h)⟩
  let q : Equiv.Perm α := p.viaFintypeEmbedding b
  have hq (j : ℕ) (hj : j ≤ m) : q (w j) = w (σ j) :=
    p.viaFintypeEmbedding_apply_image b ⟨j, by omega⟩
  let g : α → Finset α := f ∘ q
  have hgmem (x : α) (hx : x ∈ T) : q x ∈ T ∧ x ∈ g x := by
    by_cases hx' : x ∈ Set.range b
    · obtain ⟨j, rfl⟩ := hx'
      have hj : (j : ℕ) ≤ m := by omega
      change q (w j) ∈ T ∧ w j ∈ f (q (w j))
      rw [hq j hj]
      refine ⟨hw.2.1 _ (hσ j hj), ?_⟩
      by_cases hj' : (j : ℕ) < i
      · simpa [σ, hj'] using (hf.2 _ (hw.2.1 _ hj)).2
      by_cases hji : (j : ℕ) = i
      · simpa [σ, hj', hji] using hclose
      have hh := hw.2.2 ((j : ℕ) - 1) (by omega)
      rw [show (j : ℕ) - 1 + 1 = j by omega] at hh
      simpa [σ, hj', hji] using hh
    · have he : q x = x := p.viaFintypeEmbedding_apply_notMem_range b hx'
      exact ⟨he.symm ▸ hx, by simpa [g, he] using (hf.2 x hx).2⟩
  have hg : Matching T H g := by
    refine ⟨?_, fun x hx => ⟨(hf.2 _ (hgmem x hx).1).1, (hgmem x hx).2⟩⟩
    intro x hx y hy hxy
    exact q.injective (hf.1 (hgmem x hx).1 (hgmem y hy).1 hxy)
  let τ (j : ℕ) := if j ≤ i then j else m + (i + 1) - j
  have ht (j : ℕ) (hj : j ≤ m) : τ j ≤ m := by dsimp [τ]; split <;> omega
  let z (j : ℕ) := w (τ j)
  have hz : Matched T g m z := by
    refine ⟨?_, fun j hj => hw.2.1 _ (ht j hj), ?_⟩
    · intro a ha c hc hac
      change a < m + 1 at ha
      change c < m + 1 at hc
      have he : τ a = τ c := hw.1 (show τ a < m + 1 by have := ht a (by omega); omega)
        (show τ c < m + 1 by have := ht c (by omega); omega) hac
      dsimp [τ] at he
      split at he <;> split at he <;> omega
    · intro j hj
      change w (τ (j + 1)) ∈ f (q (w (τ j)))
      rw [hq _ (ht j (by omega))]
      by_cases hj' : j < i
      · have h1 : τ (j + 1) = j + 1 := if_pos (by omega)
        have h2 : σ (τ j) = j := by simp [τ, σ, hj', Nat.le_of_lt hj']
        rw [h1, h2]
        exact hw.2.2 j hj
      by_cases hji : j = i
      · subst j
        have h1 : τ (i + 1) = m := by simp [τ]
        have h2 : σ (τ i) = m := by simp [τ, σ]
        rw [h1, h2]
        exact (hf.2 _ (hw.2.1 m le_rfl)).2
      have h1 : τ (j + 1) = τ j - 1 := by
        simp only [τ, if_neg (show ¬j + 1 ≤ i by omega), if_neg (show ¬j ≤ i by omega)]
        omega
      have h2 : σ (τ j) = τ j - 1 := by
        have : i < τ j := by dsimp [τ]; split <;> omega
        simp [σ, show ¬ τ j < i by omega, show τ j ≠ i by omega]
      rw [h1, h2]
      exact (hf.2 _ (hw.2.1 _ (by have := ht j (by omega); omega))).2
  have hzlast : τ m = i + 1 := by dsimp [τ]; split <;> omega
  have hσlast : σ (i + 1) = i := by simp [σ]
  have hlast := matched_last hshort hg hz hsub hmax
  change f (q (w (τ m))) ⊆ tailSet z m r at hlast
  rw [hzlast, hq _ (by omega), hσlast] at hlast
  intro x hx
  obtain ⟨j, hj, hjm, hjx⟩ := mem_tailSet.mp (hlast hx)
  refine mem_tailSet.mpr ⟨τ j, ?_, ht j hjm, hjx⟩
  dsimp [τ]
  split <;> omega

private lemma edge_eq_erase {S e : Finset α} {x : α} (hs : e ⊆ S)
    (hc : e.card + 1 = S.card) (hx : x ∈ S) (hxe : x ∉ e) : e = S.erase x := by
  apply eq_of_subset_of_card_le
  · exact subset_erase.mpr ⟨hs, hxe⟩
  · rw [card_erase_of_mem hx]
    omega

/-- The last r + 1 vertices contain the edges matched to all vertices in the endpoint edge.
For r = 2, the consecutive pairs on the tail supply the other edges of the triangle. -/
private lemma dense_tail {T : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hr : 2 ≤ r) (hshort : Short H r) (hT : T.Nonempty) (hf : ∃ f, Matching T H f)
    (hsub : ∀ e ∈ H, e ⊆ T) (hunif : ∀ e ∈ H, e.card = r) :
    ∃ S : Finset α, S ⊆ T ∧ S.card = r + 1 ∧
      r ≤ (H.filter (· ⊆ S)).card ∧ (r = 2 → 3 ≤ (H.filter (· ⊆ S)).card) := by
  classical
  obtain ⟨m, f, w, hf, hw, hmax⟩ := longest_matched hT hf
  let S := tailSet w m r
  have hS : S ⊆ T := by
    intro x hx
    obtain ⟨i, _, hi, rfl⟩ := mem_tailSet.mp hx
    exact hw.2.1 i hi
  have hcard : S.card = m + 1 - (m - r) := by
    unfold S tailSet
    rw [card_image_of_injOn, Nat.card_Icc]
    intro i hi j hj hij
    have hi' := (mem_Icc.mp (show i ∈ Icc (m - r) m from hi)).2
    have hj' := (mem_Icc.mp (show j ∈ Icc (m - r) m from hj)).2
    exact hw.1 (show i < m + 1 by omega) (show j < m + 1 by omega) hij
  have hmT := hw.2.1 m le_rfl
  have hfm := hf.2 _ hmT
  have hlast : f (w m) ⊆ S := matched_last hshort hf hw hsub hmax
  have hlastcard := hunif _ hfm.1
  have hrotate (x : α) (hx : x ∈ f (w m)) : f x ⊆ S := by
    obtain ⟨i, hi, him, rfl⟩ := mem_tailSet.mp (hlast hx)
    by_cases he : i = m
    · simpa [he] using hlast
    · exact matched_rotate hshort hf hw hsub hmax (by omega) hi hx
  have hsm := card_le_card hlast
  have hrm : r ≤ m := by
    by_contra! hlt
    have hmc : m + 1 = r := by omega
    have hmpos : 0 < m := by omega
    have hfull : f (w m) = S := eq_of_subset_of_card_le hlast (by omega)
    have hprev : w (m - 1) ∈ S := mem_tailSet.mpr ⟨m - 1, by omega, by omega, rfl⟩
    have hpT := hS hprev
    have hp := hf.2 _ hpT
    have hh := hunif _ hp.1
    have hpred : f (w (m - 1)) = S :=
      eq_of_subset_of_card_le (hrotate _ (hfull.symm ▸ hprev)) (by omega)
    have hsame := hf.1 hpT hmT (hpred.trans hfull.symm)
    have := hw.1 (show m - 1 < m + 1 by omega) (show m < m + 1 by omega) hsame
    omega
  have hSsize : S.card = r + 1 := by omega
  let K := H.filter (· ⊆ S)
  have hK (x : α) (hx : x ∈ f (w m)) : f x ∈ K :=
    mem_filter.mpr ⟨(hf.2 _ (hS (hlast hx))).1, hrotate x hx⟩
  have hKcard : r ≤ K.card := by
    have h : (f (w m)).image f ⊆ K := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact hK x hx
    have hc := card_le_card h
    rw [card_image_of_injOn (fun x hx y hy he => hf.1 (hS (hlast hx)) (hS (hlast hy)) he),
      hlastcard] at hc
    exact hc
  refine ⟨S, hS, hSsize, hKcard, fun h2 => ?_⟩
  have hm2 : 2 ≤ m := by omega
  let E := (Icc (m - 2) m).image (f ∘ w)
  have hEcard : E.card = 3 := by
    unfold E
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      have hi' := (mem_Icc.mp (show i ∈ Icc (m - 2) m from hi)).2
      have hj' := (mem_Icc.mp (show j ∈ Icc (m - 2) m from hj)).2
      exact hw.1 (show i < m + 1 by omega) (show j < m + 1 by omega)
        (hf.1 (hw.2.1 i hi') (hw.2.1 j hj') hij)
  suffices hEK : E ⊆ K by
    have := card_le_card hEK
    change 3 ≤ K.card
    omega
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
  change f (w j) ∈ K
  by_cases hjm : j = m
  · exact hjm.symm ▸ hK _ hfm.2
  have hje := hf.2 _ (hw.2.1 j hjhi)
  have hjo := hw.2.2 j (by omega)
  have hneq : w j ≠ w (j + 1) := by
    intro he
    have := hw.1 (show j < m + 1 by omega) (show j + 1 < m + 1 by omega) he
    omega
  have heq : f (w j) = {w j, w (j + 1)} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hje.2 (singleton_subset_iff.mpr hjo)
    · simp [hunif _ hje.1, h2, hneq]
  refine mem_filter.mpr ⟨hje.1, ?_⟩
  rw [heq]
  apply insert_subset
  · exact mem_tailSet.mpr ⟨j, by omega, hjhi, rfl⟩
  · exact singleton_subset_iff.mpr (mem_tailSet.mpr ⟨j + 1, by omega, by omega, rfl⟩)

omit [DecidableEq α] in
private lemma cycle_splice {H : Finset (Finset α)} {S : Finset α} {r k : ℕ}
    {a b : ℕ → α} {e f : ℕ → Finset α}
    (hr : 0 < r) (hk : 0 < k) (ha : Path H r a e) (hb : Path H k b f)
    (hstart : b 0 = a r) (hend : b k = a 0)
    (haS : ∀ i ≤ r, a i ∈ S) (hbS : ∀ i, 0 < i → i < k → b i ∉ S)
    (heS : ∀ i < r, e i ⊆ S) (hfS : ∀ i < k, ¬ f i ⊆ S) :
    Cycle H (r + k) := by
  let v (i : ℕ) := if i < r then a i else b (i - r)
  let g (i : ℕ) := if i < r then e i else f (i - r)
  have hv_mix {i j : ℕ} (hi : i < r) (hj : r ≤ j) (hj' : j < r + k) :
      v i ≠ v j := by
    simp only [v, if_pos hi, if_neg (not_lt.mpr hj)]
    by_cases h0 : j = r
    · subst j
      rw [Nat.sub_self, hstart]
      intro h
      have := ha.1 (show i < r + 1 by omega) (show r < r + 1 by omega) h
      omega
    · exact fun h => hbS (j - r) (by omega) (by omega) (h ▸ haS i (by omega))
  have hg_mix {i j : ℕ} (hi : i < r) (hj : r ≤ j) (hj' : j < r + k) :
      g i ≠ g j := by
    simp only [g, if_pos hi, if_neg (not_lt.mpr hj)]
    exact fun h => hfS (j - r) (by omega) (h ▸ heS i hi)
  apply cycle_of_closed (v := v) (e := g)
  · simpa [v, hr, show ¬r + k < r by omega] using hend
  · intro i hi j hj hij
    change i < r + k at hi
    change j < r + k at hj
    by_cases hir : i < r <;> by_cases hjr : j < r
    · exact ha.1 (show i < r + 1 by omega) (show j < r + 1 by omega)
        (by simpa [v, hir, hjr] using hij)
    · exact (hv_mix hir (by omega) hj hij).elim
    · exact (hv_mix hjr (by omega) hi hij.symm).elim
    · have := hb.1 (show i - r < k + 1 by omega) (show j - r < k + 1 by omega)
        (by simpa [v, hir, hjr] using hij)
      omega
  · intro i hi j hj hij
    change i < r + k at hi
    change j < r + k at hj
    by_cases hir : i < r <;> by_cases hjr : j < r
    · exact ha.2.1 hir hjr (by simpa [g, hir, hjr] using hij)
    · exact (hg_mix hir (by omega) hj hij).elim
    · exact (hg_mix hjr (by omega) hi hij.symm).elim
    · have := hb.2.1 (show i - r < k by omega) (show j - r < k by omega)
        (by simpa [g, hir, hjr] using hij)
      omega
  · intro i hi
    by_cases hir : i < r
    · have hnext : v (i + 1) = a (i + 1) := by
        by_cases h : i + 1 < r
        · simp [v, h]
        · have heq : i + 1 = r := by omega
          simpa [v, h, heq] using hstart
      simpa [g, v, hir, hnext] using ha.2.2 i hir
    · have hn : ¬i + 1 < r := by omega
      have hs : i + 1 - r = i - r + 1 := by omega
      simpa [g, v, hir, hn, hs] using hb.2.2 (i - r) (by omega)

private lemma edge_count_in_set {H : Finset (Finset α)} {S : Finset α} {r : ℕ}
    (hS : S.card = r + 1) (hunif : ∀ e ∈ H, e.card = r)
    (hsub : ∀ e ∈ H, e ⊆ S) :
    H.card ≤ r + 1 := by
  have h : H ⊆ S.image S.erase := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := exists_mem_notMem_of_card_lt_card
      (show e.card < S.card by rw [hunif _ he, hS]; omega)
    exact mem_image.mpr ⟨x, hx, (edge_eq_erase (hsub _ he) (by rw [hunif _ he, hS]) hx hxe).symm⟩
  calc
    H.card ≤ (S.image S.erase).card := card_le_card h
    _ ≤ S.card := card_image_le
    _ = r + 1 := hS

/-- A dense set has a spanning Berge path between any two of its vertices.
Each internal hyperedge omits just one vertex, so the pairs of a spanning path
satisfy Hall's condition. -/
private lemma dense_path {H : Finset (Finset α)} {S : Finset α} {r : ℕ}
    (hr : 2 ≤ r) (hS : S.card = r + 1) (hunif : ∀ e ∈ H, e.card = r)
    (hK : r ≤ (H.filter (· ⊆ S)).card)
    (hK2 : r = 2 → 3 ≤ (H.filter (· ⊆ S)).card)
    {u v : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ w e, Path H r w e ∧ w 0 = u ∧ w r = v ∧
      (∀ i ≤ r, w i ∈ S) ∧ (∀ i < r, e i ⊆ S) := by
  classical
  let K := H.filter (· ⊆ S)
  let p : Fin (r + 1) ≃ S := (S.equivFinOfCardEq hS).symm
  let z : Fin (r + 1) := ⟨0, by omega⟩
  let t : Fin (r + 1) := ⟨r, by omega⟩
  let p₁ := (Equiv.swap z (p.symm ⟨u, hu⟩)).trans p
  have hp₁ : p₁ z = ⟨u, hu⟩ := by simp [p₁]
  let j := p₁.symm ⟨v, hv⟩
  have hjz : j ≠ z := by
    intro h
    have hh : p₁ j = ⟨v, hv⟩ := p₁.apply_symm_apply _
    rw [h, hp₁] at hh
    exact huv (congrArg Subtype.val hh)
  have htz : t ≠ z := fun h => by have := congrArg Fin.val h; change r = 0 at this; omega
  let p₂ := (Equiv.swap t j).trans p₁
  have hp₂z : p₂ z = ⟨u, hu⟩ := by
    simpa [p₂, Equiv.swap_apply_of_ne_of_ne htz.symm hjz.symm] using hp₁
  have hp₂t : p₂ t = ⟨v, hv⟩ := by simp [p₂, j]
  let w (i : ℕ) := if h : i ≤ r then (p₂ ⟨i, by omega⟩ : α) else u
  have hwS (i : ℕ) (hi : i ≤ r) : w i ∈ S := by
    simp only [w, dif_pos hi]
    exact (p₂ ⟨i, by omega⟩).property
  have hwinj : Set.InjOn w (Set.Iio (r + 1)) := by
    intro a ha b hb hab
    change a < r + 1 at ha
    change b < r + 1 at hb
    simp only [w, dif_pos (show a ≤ r by omega), dif_pos (show b ≤ r by omega)] at hab
    exact congrArg Fin.val (p₂.injective (Subtype.ext hab))
  let choices (i : Fin r) := K.filter fun e => w i ∈ e ∧ w (i + 1) ∈ e
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp (by
    intro J
    by_cases hJ : J.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hJ]
    let M := S.filter fun x => ∀ i ∈ J, x = w i ∨ x = w (i + 1)
    let B := K.filter fun e => e ∉ J.biUnion choices
    have hB : B ⊆ M.image S.erase := by
      intro e he
      have hke := mem_filter.mp he
      obtain ⟨heH, heS⟩ := mem_filter.mp hke.1
      obtain ⟨x, hx, hxe⟩ := exists_mem_notMem_of_card_lt_card
        (show e.card < S.card by rw [hunif _ heH, hS]; omega)
      have heq := edge_eq_erase heS (by rw [hunif _ heH, hS]) hx hxe
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, heq.symm⟩
      intro i hi
      by_contra! hn
      apply hke.2
      apply mem_biUnion.mpr
      refine ⟨i, hi, mem_filter.mpr ⟨hke.1, ?_, ?_⟩⟩
      · rw [heq, mem_erase]
        exact ⟨hn.1.symm, hwS i (by omega)⟩
      · rw [heq, mem_erase]
        exact ⟨hn.2.symm, hwS (i + 1) (by omega)⟩
    have hbc := (card_le_card hB).trans card_image_le
    have hG : J.biUnion choices = K.filter (· ∈ J.biUnion choices) := by
      ext e
      simp only [mem_filter]
      constructor
      · intro he
        obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
        exact ⟨(mem_filter.mp hei).1, mem_biUnion.mpr ⟨i, hi, hei⟩⟩
      · exact And.right
    have hsum : (J.biUnion choices).card + B.card = K.card := by
      calc
        _ = (K.filter (· ∈ J.biUnion choices)).card + B.card :=
          congrArg (fun A : Finset (Finset α) => A.card + B.card) hG
        _ = _ := card_filter_add_card_filter_not _
    have hjcard : J.card ≤ r := by simpa using card_le_univ J
    obtain ⟨i, hi⟩ := hJ
    have hM2 : M.card ≤ 2 := by
      have hsub : M ⊆ {w i, w (i + 1)} := by
        intro x hx
        simpa using (mem_filter.mp hx).2 i hi
      have hh := card_le_card hsub
      have hh' : ({w i, w (i + 1)} : Finset α).card ≤ 2 := by
        simpa using card_insert_le (w i) ({w (i + 1)} : Finset α)
      omega
    by_cases hJ1 : J.card ≤ 1
    · have hh : 3 ≤ K.card := by
        by_cases h2 : r = 2
        · exact hK2 h2
        · change r ≤ K.card at hK
          omega
      omega
    have hM1 : M.card ≤ 1 := by
      have hn : ∃ j ∈ J, j ≠ i := by
        by_contra! hn
        have hs : J ⊆ {i} := fun j hj => mem_singleton.mpr (hn j hj)
        have := card_le_card hs
        simp at this
        omega
      obtain ⟨j, hj, hji⟩ := hn
      apply card_le_one_iff.mpr
      intro x y hx hy
      have hxi := (mem_filter.mp hx).2 i hi
      have hxj := (mem_filter.mp hx).2 j hj
      have hyi := (mem_filter.mp hy).2 i hi
      have hyj := (mem_filter.mp hy).2 j hj
      have hidx (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) (h : w a = w b) : a = b :=
        hwinj (show a < r + 1 by omega) (show b < r + 1 by omega) h
      have hval : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
      by_contra hxy
      rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj <;>
        rcases hyi with hyi | hyi <;> rcases hyj with hyj | hyj <;>
        first
        | exact hxy (hxi.trans hyi.symm)
        | exact hxy (hxj.trans hyj.symm)
        | have hx := hidx _ _ (by omega) (by omega) (hxi.symm.trans hxj)
          have hy := hidx _ _ (by omega) (by omega) (hyi.symm.trans hyj)
          omega
    by_cases hJ2 : J.card ≤ 2
    · have hh : 3 ≤ K.card := by
        by_cases h2 : r = 2
        · exact hK2 h2
        · change r ≤ K.card at hK
          omega
      omega
    have hM0 : M.card = 0 := by
      apply card_eq_zero.mpr
      by_contra! hne
      obtain ⟨x, hx⟩ := hne
      have hxJ := (mem_filter.mp hx).2
      have hJsmall : J ⊆ {i, ⟨(i : ℕ) - 1, by omega⟩} ∨
          J ⊆ {i, ⟨min ((i : ℕ) + 1) (r - 1), by omega⟩} := by
        have hidx (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) (h : w a = w b) : a = b :=
          hwinj (show a < r + 1 by omega) (show b < r + 1 by omega) h
        rcases hxJ i hi with h | h
        · left
          intro j hj
          simp only [mem_insert, mem_singleton]
          rcases hxJ j hj with hj' | hj'
          · exact Or.inl (Fin.ext (hidx _ _ (by omega) (by omega) (hj'.symm.trans h)))
          · right
            apply Fin.ext
            have := hidx _ _ (by omega) (by omega) (hj'.symm.trans h)
            dsimp
            omega
        · right
          intro j hj
          simp only [mem_insert, mem_singleton]
          rcases hxJ j hj with hj' | hj'
          · right
            apply Fin.ext
            have := hidx _ _ (by omega) (by omega) (hj'.symm.trans h)
            dsimp
            omega
          · have hh := hidx _ _ (by omega) (by omega) (hj'.symm.trans h)
            exact Or.inl (Fin.ext (by omega))
      rcases hJsmall with hs | hs <;>
        have hc := (card_le_card hs).trans (card_insert_le _ _) <;>
        simp only [card_singleton] at hc <;> omega
    change r ≤ K.card at hK
    omega)
  let e (i : ℕ) := if h : i < r then g ⟨i, h⟩ else ∅
  have hei : Set.InjOn e (Set.Iio r) := by
    intro i hi j hj hij
    change i < r at hi
    change j < r at hj
    simp only [e, dif_pos hi, dif_pos hj] at hij
    exact congrArg Fin.val (hginj hij)
  have heK (i : ℕ) (hi : i < r) : e i ∈ K ∧ w i ∈ e i ∧ w (i + 1) ∈ e i := by
    simpa only [e, dif_pos hi] using mem_filter.mp (hg ⟨i, hi⟩)
  refine ⟨w, e, ⟨hwinj, hei, fun i hi => ⟨(mem_filter.mp (heK i hi).1).1, (heK i hi).2⟩⟩,
    ?_, ?_, hwS, fun i hi => (mem_filter.mp (heK i hi).1).2⟩
  · simpa [w, z] using congrArg Subtype.val hp₂z
  · simpa [w, t] using congrArg Subtype.val hp₂t

/-- The incidence graph with adjacencies only at vertices outside S. -/
private def outsideGraph (H : Finset (Finset α)) (S : Finset α) :
    SimpleGraph (α ⊕ Finset α) where
  Adj a b := match a, b with
    | .inl x, .inr e => e ∈ H ∧ x ∉ S ∧ x ∈ e
    | .inr e, .inl x => e ∈ H ∧ x ∉ S ∧ x ∈ e
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

omit [DecidableEq α] in
/-- A simple incidence path between two distinct boundary edges supplies a
Berge path through the outside vertices. -/
private lemma external_path {H : Finset (Finset α)} {S e f : Finset α} {u v : α}
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hue : u ∈ e) (hvf : v ∈ f) (hef : e ≠ f)
    (hreach : (outsideGraph H S).Reachable (.inr e) (.inr f)) :
    ∃ k b g, 2 ≤ k ∧ Path H k b g ∧ b 0 = u ∧ b k = v ∧
      (∀ i, 0 < i → i < k → b i ∉ S) ∧ (∀ i < k, ¬ g i ⊆ S) := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let q := p.getVert
  have hq0 : q 0 = .inr e := p.getVert_zero
  have hqend : q p.length = .inr f := p.getVert_length
  have hstep (j : ℕ) (hj : j < p.length) : (outsideGraph H S).Adj (q j) (q (j + 1)) :=
    p.adj_getVert_succ hj
  have hpar : ∀ j ≤ p.length, (∃ a, q j = Sum.inr a) ↔ j % 2 = 0 := by
    intro j
    induction j with
    | zero => intro _; simp [hq0]
    | succ j ih =>
      intro hj
      have hadj := hstep j (by omega)
      have hj' := ih (by omega)
      cases hjq : q j <;> cases hsq : q (j + 1) <;>
        simp only [outsideGraph, hjq, hsq] at hadj
      · have hn : ¬ j % 2 = 0 := by simpa [hjq] using hj'.mpr
        exact ⟨fun _ => by omega, fun _ => ⟨_, rfl⟩⟩
      · have hz : j % 2 = 0 := hj'.mp ⟨_, hjq⟩
        constructor
        · rintro ⟨_, h⟩
          cases h
        · intro h
          omega
  have hmod : p.length % 2 = 0 := (hpar _ le_rfl).mp ⟨f, hqend⟩
  let m := p.length / 2
  have hlen : p.length = 2 * m := by dsimp [m]; omega
  have hm : 0 < m := by
    by_contra! h
    have hzero : p.length = 0 := by omega
    rw [hzero, hq0] at hqend
    exact hef (Sum.inr.inj hqend)
  let g (i : ℕ) := (q (2 * i)).elim (fun _ => ∅) id
  let a (i : ℕ) := (q (2 * i + 1)).elim id (fun _ => u)
  have hg (i : ℕ) (hi : i ≤ m) : q (2 * i) = .inr (g i) := by
    obtain ⟨x, hx⟩ := (hpar (2 * i) (by omega)).mpr (by omega)
    simp [g, hx]
  have ha (i : ℕ) (hi : i < m) : q (2 * i + 1) = .inl (a i) := by
    have h : ¬ ∃ x, q (2 * i + 1) = Sum.inr x := by rw [hpar _ (by omega)]; omega
    cases hq : q (2 * i + 1) with
    | inl x => simp [a, hq]
    | inr x => exact (h ⟨x, hq⟩).elim
  have hforward (i : ℕ) (hi : i < m) : g i ∈ H ∧ a i ∉ S ∧ a i ∈ g i := by
    have h := hstep (2 * i) (by omega)
    rw [hg i (by omega), ha i hi] at h
    exact h
  have hback (i : ℕ) (hi : i < m) : g (i + 1) ∈ H ∧ a i ∉ S ∧ a i ∈ g (i + 1) := by
    have h := hstep (2 * i + 1) (by omega)
    rw [ha i hi, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hg (i + 1) (by omega)] at h
    exact h
  have hg0 : g 0 = e := by simp [g, hq0]
  have hgm : g m = f := by simp [g, ← hlen, hqend]
  let k := m + 1
  let b (i : ℕ) := if i = 0 then u else if i = k then v else a (i - 1)
  have hbS (i : ℕ) (hi : 0 < i) (hik : i < k) : b i ∉ S := by
    simpa [b, show i ≠ 0 by omega, show i ≠ k by omega] using (hforward (i - 1) (by omega)).2.1
  have hb0 : b 0 = u := by simp [b]
  have hbk : b k = v := by simp [b, k]
  have hgH (i : ℕ) (hi : i < k) : g i ∈ H ∧ ¬ g i ⊆ S := by
    by_cases h : i < m
    · obtain ⟨hh, hs, he⟩ := hforward i h
      exact ⟨hh, fun hsub => hs (hsub he)⟩
    · have heq : i = m - 1 + 1 := by omega
      have hh := hback (m - 1) (by omega)
      rw [← heq] at hh
      exact ⟨hh.1, fun hsub => hh.2.1 (hsub hh.2.2)⟩
  have hqp {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (h : q i = q j) : i = j :=
    hp.getVert_injOn hi hj h
  refine ⟨k, b, g, by omega, ⟨?_, ?_, ?_⟩, hb0, hbk, hbS, fun i hi => (hgH i hi).2⟩
  · intro i hi j hj hij
    change i < k + 1 at hi
    change j < k + 1 at hj
    rcases (show i = 0 ∨ i = k ∨ 0 < i ∧ i < k by omega) with rfl | rfl | ⟨hi₁, hi₂⟩ <;>
      rcases (show j = 0 ∨ j = k ∨ 0 < j ∧ j < k by omega) with rfl | rfl | ⟨hj₁, hj₂⟩
    · rfl
    · exact (huv (hb0.symm.trans (hij.trans hbk))).elim
    · exact (hbS j hj₁ hj₂ ((hb0.symm.trans hij) ▸ huS)).elim
    · exact (huv (hb0.symm.trans (hij.symm.trans hbk))).elim
    · rfl
    · exact (hbS j hj₁ hj₂ ((hbk.symm.trans hij) ▸ hvS)).elim
    · exact (hbS i hi₁ hi₂ ((hb0.symm.trans hij.symm) ▸ huS)).elim
    · exact (hbS i hi₁ hi₂ ((hbk.symm.trans hij.symm) ▸ hvS)).elim
    · have heq : a (i - 1) = a (j - 1) := by
        simpa [b, show i ≠ 0 by omega, show i ≠ k by omega,
          show j ≠ 0 by omega, show j ≠ k by omega] using hij
      have hh := hqp (i := 2 * (i - 1) + 1) (j := 2 * (j - 1) + 1)
        (by omega) (by omega) (by rw [ha _ (by omega), ha _ (by omega), heq])
      omega
  · intro i hi j hj hij
    change i < k at hi
    change j < k at hj
    have hh := hqp (i := 2 * i) (j := 2 * j) (by omega) (by omega)
      (by rw [hg _ (by omega), hg _ (by omega), hij])
    omega
  · intro i hi
    refine ⟨(hgH i hi).1, ?_, ?_⟩
    · by_cases hi₀ : i = 0
      · simpa [hi₀, hb0, hg0] using hue
      · have hh := (hback (i - 1) (by omega)).2.2
        rw [show i - 1 + 1 = i by omega] at hh
        simpa [b, hi₀, show i ≠ k by omega] using hh
    · by_cases hik : i + 1 = k
      · have him : i = m := by omega
        rw [hik, hbk, him, hgm]
        exact hvf
      · simpa [b, hik] using (hforward i (by omega)).2.2

private abbrev crosses (T C e : Finset α) : Prop :=
  ¬ e ⊆ C ∧ ¬ e ⊆ T \ C

/-- If every proper cut has at least two crossing edges, an outside component
attaches to the dense set at a single vertex. Two different attachments would
give an external path that closes a long Berge cycle with a spanning path in S. -/
private lemma component_split {T S : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hr : 2 ≤ r) (hshort : Short H r) (hsub : ∀ e ∈ H, e ⊆ T) (hunif : ∀ e ∈ H, e.card = r)
    (hST : S ⊆ T) (hsize : S.card = r + 1)
    (hdense : r ≤ (H.filter (· ⊆ S)).card)
    (htriangle : r = 2 → 3 ≤ (H.filter (· ⊆ S)).card)
    (hout : (T \ S).Nonempty)
    (hcut : ∀ C ⊆ T, C.Nonempty → (T \ C).Nonempty →
      1 < (H.filter (crosses T C)).card) :
    ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ A.card < T.card ∧ B.card < T.card ∧
      A.card + B.card = T.card + 1 ∧ ∀ e ∈ H, e ⊆ A ∨ e ⊆ B := by
  classical
  obtain ⟨x, hx⟩ := hout
  let G := outsideGraph H S
  let C := (T \ S).filter fun y => G.Reachable (.inl x) (.inl y)
  have hxC : x ∈ C := mem_filter.mpr ⟨hx, SimpleGraph.Reachable.rfl⟩
  have hCT : C ⊆ T := fun _ hy => (mem_sdiff.mp (mem_filter.mp hy).1).1
  have hnSC {y : α} (hy : y ∈ C) : y ∉ S := (mem_sdiff.mp (mem_filter.mp hy).1).2
  let B := T \ C
  have hSB : S ⊆ B := fun y hy => mem_sdiff.mpr ⟨hST hy, fun hy' => hnSC hy' hy⟩
  have hB3 : 3 ≤ B.card := by have := card_le_card hSB; omega
  have hBn : B.Nonempty := card_pos.mp (by omega)
  have hsum : B.card + C.card = T.card := card_sdiff_add_card_eq_card hCT
  have hCn : 0 < C.card := card_pos.mpr ⟨x, hxC⟩
  have htouched {e : Finset α} (he : e ∈ H) {y : α} (hy : y ∈ C) (hye : y ∈ e) :
      G.Reachable (.inl x) (.inr e) :=
    (mem_filter.mp hy).2.trans (SimpleGraph.Adj.reachable (G := G) ⟨he, hnSC hy, hye⟩)
  have hclosed {e : Finset α} (he : e ∈ H)
      (ht : G.Reachable (.inl x) (.inr e)) {y : α} (hy : y ∈ e) (hys : y ∉ S) : y ∈ C :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub e he hy, hys⟩,
      ht.trans (SimpleGraph.Adj.reachable (G := G) ⟨he, hys, hy⟩)⟩
  have hboundary {e : Finset α} (he : e ∈ H) (hc : crosses T C e) :
      G.Reachable (.inl x) (.inr e) ∧ ∃ u ∈ S, u ∈ e := by
    obtain ⟨y, hye, hy⟩ := not_subset.mp hc.2
    have hyC : y ∈ C := by
      by_contra hn
      exact hy (mem_sdiff.mpr ⟨hsub e he hye, hn⟩)
    have ht := htouched he hyC hye
    obtain ⟨u, hue, hu⟩ := not_subset.mp hc.1
    exact ⟨ht, u, by by_contra hn; exact hu (hclosed he ht hue hn), hue⟩
  have hattach {e f : Finset α} {u v : α}
      (he : G.Reachable (.inl x) (.inr e)) (hf : G.Reachable (.inl x) (.inr f))
      (hef : e ≠ f) (hu : u ∈ S) (hv : v ∈ S) (hue : u ∈ e) (hvf : v ∈ f) : u = v := by
    by_contra hn
    obtain ⟨k, b, g, hk, hb, hb0, hbk, hbS, hgS⟩ :=
      external_path hu hv hn hue hvf hef (he.symm.trans hf)
    obtain ⟨a, d, ha, ha0, har, haS, hdS⟩ :=
      dense_path hr hsize hunif hdense htriangle hv hu (fun h => hn h.symm)
    exact hshort (r + k) (by omega)
      (cycle_splice (by omega) (by omega) ha hb (hb0.trans har.symm) (hbk.trans ha0.symm)
        haS hbS hdS hgS)
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp (hcut C hCT ⟨x, hxC⟩ hBn)
  obtain ⟨heH, hec⟩ := mem_filter.mp he
  obtain ⟨hfH, hfc⟩ := mem_filter.mp hf
  obtain ⟨het, s, hs, hse⟩ := hboundary heH hec
  obtain ⟨hft, t, ht, htf⟩ := hboundary hfH hfc
  have hst := hattach het hft hef hs ht hse htf
  let A := insert s C
  have hAcard : A.card = C.card + 1 := card_insert_of_notMem (fun h => hnSC h hs)
  refine ⟨A, B, ⟨s, mem_insert_self _ _⟩, hBn, by omega, by omega, by omega, ?_⟩
  intro g hg
  by_cases hB : g ⊆ B
  · exact Or.inr hB
  left
  by_cases hC : g ⊆ C
  · exact hC.trans (subset_insert _ _)
  have hgt := (hboundary hg ⟨hC, hB⟩).1
  intro u hu
  by_cases huS : u ∈ S
  · have hus : u = s := by
      by_cases hge : g = e
      · exact (hattach hgt hft (fun h => hef (hge.symm.trans h)) huS ht hu htf).trans hst.symm
      · exact hattach hgt het hge huS hs hu hse
    exact mem_insert.mpr (Or.inl hus)
  · exact mem_insert.mpr (Or.inr (hclosed hg hgt hu huS))

private lemma count_split {H K : Finset (Finset α)} {A B : Finset α}
    (h : ∀ e ∈ H, e ⊆ A ∨ e ⊆ B ∨ e ∈ K) :
    H.card ≤ (H.filter (· ⊆ A)).card + (H.filter (· ⊆ B)).card + K.card := by
  have hs : H ⊆ (H.filter (· ⊆ A) ∪ H.filter (· ⊆ B)) ∪ K := by
    intro e he
    rcases h e he with hA | hB | hK
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨he, hA⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨he, hB⟩))))
    · exact mem_union.mpr (Or.inr hK)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  exact hc.trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- In a smallest counterexample, a set of vertices that fails Hall's condition
can be deleted to get a smaller counterexample. -/
private lemma matching_of_density {T : Finset α} {H : Finset (Finset α)} {r : ℕ} {c : ℚ}
    (hr : 2 ≤ r) (hc : 1 ≤ c) (hT : T.Nonempty)
    (hsub : ∀ e ∈ H, e ⊆ T) (hunif : ∀ e ∈ H, e.card = r)
    (hdense : c * ((T.card : ℚ) - 1) < H.card)
    (hsmall : ∀ U : Finset α, U.Nonempty → U.card < T.card →
      ((H.filter (· ⊆ U)).card : ℚ) ≤ c * ((U.card : ℚ) - 1)) :
    ∃ f, Matching T H f := by
  classical
  let choices (x : T) := H.filter fun e => (x : α) ∈ e
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp (by
    intro J
    by_contra! hj
    let U := J.image (fun x : T => (x : α))
    let D := T \ U
    let L := H.filter (· ⊆ D)
    let N := J.biUnion choices
    have hu : U.card = J.card := card_image_of_injective _ Subtype.val_injective
    have hUT : U ⊆ T := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact y.property
    have hDsum : D.card + U.card = T.card := card_sdiff_add_card_eq_card hUT
    have hN : H.filter (fun e => ¬ e ⊆ D) = N := by
      ext e
      constructor
      · intro he
        obtain ⟨heH, heD⟩ := mem_filter.mp he
        obtain ⟨x, hxe, hxD⟩ := not_subset.mp heD
        have hxU : x ∈ U := by
          by_contra hn
          exact hxD (mem_sdiff.mpr ⟨hsub _ heH hxe, hn⟩)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hxU
        exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨heH, hxe⟩⟩
      · intro he
        obtain ⟨x, hx, hxe⟩ := mem_biUnion.mp he
        obtain ⟨heH, hxe⟩ := mem_filter.mp hxe
        exact mem_filter.mpr ⟨heH, fun h => (mem_sdiff.mp (h hxe)).2 (mem_image.mpr ⟨x, hx, rfl⟩)⟩
    have hHsum : L.card + N.card = H.card := by
      rw [← hN]
      exact card_filter_add_card_filter_not (· ⊆ D)
    have hj' : N.card < U.card := hu.symm ▸ hj
    have hjq : (N.card : ℚ) + 1 ≤ U.card := by
      exact_mod_cast (show N.card + 1 ≤ U.card by omega)
    have hDsumq : (D.card : ℚ) + U.card = T.card := by exact_mod_cast hDsum
    have hHsumq : (L.card : ℚ) + N.card = H.card := by exact_mod_cast hHsum
    by_cases hDn : D.Nonempty
    · have hD := hsmall D hDn (by omega)
      change (L.card : ℚ) ≤ c * ((D.card : ℚ) - 1) at hD
      have hU : (U.card : ℚ) ≤ c * U.card := by
        simpa using mul_le_mul_of_nonneg_right hc (show (0 : ℚ) ≤ U.card by positivity)
      have hbudget : c * ((T.card : ℚ) - 1) =
          c * ((D.card : ℚ) - 1) + c * U.card := by rw [← hDsumq]; ring
      linarith
    · have hDe : D = ∅ := not_nonempty_iff_eq_empty.mp hDn
      have hLe : L = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heH, heD⟩ := mem_filter.mp he
        have he0 : e = ∅ := subset_empty.mp (hDe ▸ heD)
        have hec := hunif _ heH
        simp [he0] at hec
        omega
      have hL : L.card = 0 := by simp [hLe]
      have hD : D.card = 0 := by simp [hDe]
      have hTpos : (1 : ℚ) ≤ T.card := by
        exact_mod_cast (card_pos.mpr hT : 0 < T.card)
      have hbudget : (T.card : ℚ) - 1 ≤ c * ((T.card : ℚ) - 1) := by
        simpa using mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hTpos)
      simp only [hL, hD, Nat.cast_zero, zero_add] at hHsumq hDsumq
      linarith)
  let f (x : α) := if h : x ∈ T then g ⟨x, h⟩ else ∅
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    change x ∈ T at hx
    change y ∈ T at hy
    simp only [f, dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (hginj hxy)
  · intro x hx
    simpa only [f, dif_pos hx] using mem_filter.mp (hg ⟨x, hx⟩)

private lemma extremal_bound (r : ℕ) (hr : 2 ≤ r) {c : ℚ}
    (hc : 1 ≤ c) (hcr : c * (r : ℚ) = (r : ℚ) + 1) :
    ∀ (T : Finset α) (H : Finset (Finset α)), T.Nonempty →
      (∀ e ∈ H, e ⊆ T) → (∀ e ∈ H, e.card = r) → Short H r →
      (H.card : ℚ) ≤ c * ((T.card : ℚ) - 1) := by
  classical
  let P (n : ℕ) := ∀ (T : Finset α) (H : Finset (Finset α)), T.card = n →
    T.Nonempty → (∀ e ∈ H, e ⊆ T) → (∀ e ∈ H, e.card = r) → Short H r →
    (H.card : ℚ) ≤ c * ((T.card : ℚ) - 1)
  suffices h : ∀ n, P n by
    intro T H
    exact h T.card T H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T H hn hT hsub hunif hshort
    by_contra! hdense
    have hsmall (U : Finset α) (hU : U.Nonempty) (hUc : U.card < T.card) :
        ((H.filter (· ⊆ U)).card : ℚ) ≤ c * ((U.card : ℚ) - 1) := by
      apply ih U.card (by omega) U _ rfl hU
      · exact fun _ he => (mem_filter.mp he).2
      · exact fun e he => hunif e (mem_filter.mp he).1
      · exact fun l hl hcyc => hshort l hl (cycle_mono (filter_subset _ _) hcyc)
    have hcut (C : Finset α) (hCT : C ⊆ T) (hCn : C.Nonempty) (hDn : (T \ C).Nonempty) :
        1 < (H.filter (crosses T C)).card := by
      let D := T \ C
      let K := H.filter (crosses T C)
      by_contra! hK
      have hsum : D.card + C.card = T.card := card_sdiff_add_card_eq_card hCT
      have hCpos := card_pos.mpr hCn
      have hDpos : 0 < D.card := card_pos.mpr hDn
      have hC := hsmall C hCn (by omega)
      have hD := hsmall D hDn (by omega)
      have hH := count_split (H := H) (A := C) (B := D) (K := K) (by
        intro e he
        by_cases h1 : e ⊆ C
        · exact Or.inl h1
        by_cases h2 : e ⊆ D
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨he, h1, h2⟩)))
      have hHq : (H.card : ℚ) ≤ ((H.filter (· ⊆ C)).card : ℚ) +
          ((H.filter (· ⊆ D)).card : ℚ) + K.card := by exact_mod_cast hH
      have hKq : (K.card : ℚ) ≤ 1 := by exact_mod_cast hK
      have hsumq : (D.card : ℚ) + C.card = T.card := by exact_mod_cast hsum
      have hbudget : c * ((C.card : ℚ) - 1) + c * ((D.card : ℚ) - 1) + c =
          c * ((T.card : ℚ) - 1) := by rw [← hsumq]; ring
      linarith
    obtain ⟨S, hST, hS, hK, hK2⟩ :=
      dense_tail hr hshort hT (matching_of_density hr hc hT hsub hunif hdense hsmall) hsub hunif
    by_cases hout : (T \ S).Nonempty
    · obtain ⟨A, B, hAn, hBn, hAlt, hBlt, hsum, hcover⟩ :=
        component_split hr hshort hsub hunif hST hS hK hK2 hout hcut
      have hA := hsmall A hAn hAlt
      have hB := hsmall B hBn hBlt
      have hH := count_split (H := H) (A := A) (B := B) (K := ∅) (by
        intro e he
        exact (hcover e he).imp_right Or.inl)
      simp only [card_empty, Nat.add_zero] at hH
      have hHq : (H.card : ℚ) ≤ ((H.filter (· ⊆ A)).card : ℚ) +
          ((H.filter (· ⊆ B)).card : ℚ) := by exact_mod_cast hH
      have hsumq : (A.card : ℚ) + B.card = (T.card : ℚ) + 1 := by exact_mod_cast hsum
      have hbudget : c * ((A.card : ℚ) - 1) + c * ((B.card : ℚ) - 1) =
          c * ((T.card : ℚ) - 1) := by
        rw [← mul_add, show (A.card : ℚ) - 1 + ((B.card : ℚ) - 1) = (T.card : ℚ) - 1 by linarith]
      linarith
    · have heq : T = S := by
        apply Subset.antisymm _ hST
        intro x hx
        by_contra hxs
        exact hout ⟨x, mem_sdiff.mpr ⟨hx, hxs⟩⟩
      have hn' : T.card = r + 1 := by rw [heq]; exact hS
      have hH := edge_count_in_set hn' hunif hsub
      have hHq : (H.card : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast hH
      have htq : (T.card : ℚ) - 1 = (r : ℚ) := by rw [hn', Nat.cast_add, Nat.cast_one]; ring
      rw [htq, hcr] at hdense
      exact (not_lt_of_ge hHq) hdense

end Proof_S_arxiv_1805_04195

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04195.main := by
  classical
  intro r hr n hn H hunif hdense
  by_contra! hshort
  let c : ℚ := ((r : ℚ) + 1) / (r : ℚ)
  have hrq : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 1 ≤ c := by
    change (1 : ℚ) ≤ ((r : ℚ) + 1) / (r : ℚ)
    exact (le_div_iff₀ hrq).mpr (by linarith)
  have hcr : c * (r : ℚ) = (r : ℚ) + 1 := div_mul_cancel₀ _ hrq.ne'
  have hT : (Finset.univ : Finset (Fin n)).Nonempty := by
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hb := Proof_S_arxiv_1805_04195.extremal_bound r hr hc hcr Finset.univ H hT
    (fun _ _ => Finset.subset_univ _) hunif hshort
  rw [Finset.card_univ, Fintype.card_fin] at hb
  rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] at hdense
  have heq : ((n : ℚ) - 1) / (r : ℚ) * ((r : ℚ) + 1) =
      c * ((n : ℚ) - 1) := by dsimp [c]; simp only [div_eq_mul_inv]; ring
  rw [heq] at hdense
  exact (not_lt_of_ge hb) hdense
