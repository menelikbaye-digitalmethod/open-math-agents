import OMAStatements.S_arxiv_2510_01110

/-!
Proof of Theorem 3 of arXiv:2510.01110, following Lemma 10 and Theorem 9 of the source.

* A matching is handled through its partner function `f` (a fixed-point-free involution of
  `Fin n`), and `R d f` says that some graph with degrees `d` contains every edge `{v, f v}`.
* `switch4`: removing the edges `u₁u₂`, `u₃u₄` and adding the non-edges `u₂u₃`, `u₄u₁` keeps
  every degree.
* `switch_real` (Lemma 10(b)): if `f` pairs `p`–`q` and `r`–`s`, `d r ≤ d q` and `d s ≤ d p`,
  then realizing `f` lets one realize the matching pairing `p`–`r` and `q`–`s` instead (the
  conjugate of `f` by the transposition of `q` and `r`). The proof follows the case analysis
  of the source: if exactly one of the new edges is present, a vertex `t` adjacent to `q` but
  not to `r` exists by the degree condition, and one alternating 4-cycle is switched.
* `toMinus`: by induction on `k`, one switch fixes the partner of vertex `k` to be `n - 1 - k`;
  hence every realizable matching gives a realization of `M⁻`.
* `fromPlus`: by induction on `k`, one switch fixes the partner of `2k` to be `2k + 1`; hence a
  realization of `M⁺` gives one of every perfect matching.
-/

namespace OMA.P_arxiv_2510_01110

open OMA.S_arxiv_2510_01110

variable {n : ℕ}

lemma ncard_insert_diff (S : Set (Fin n)) (x y : Fin n) (hy : y ∈ S) (hx : x ∉ S) :
    (insert x (S \ {y})).ncard = S.ncard := by
  rw [Set.ncard_insert_of_notMem (fun h => hx h.1), Set.ncard_sdiff_singleton_of_mem hy]
  have : 0 < S.ncard := (Set.ncard_pos).2 ⟨y, hy⟩
  omega

lemma switch4 (G : SimpleGraph (Fin n)) (u1 u2 u3 u4 : Fin n)
    (d12 : u1 ≠ u2) (d13 : u1 ≠ u3) (d14 : u1 ≠ u4) (d23 : u2 ≠ u3) (d24 : u2 ≠ u4)
    (d34 : u3 ≠ u4)
    (h12 : G.Adj u1 u2) (h34 : G.Adj u3 u4) (n23 : ¬ G.Adj u2 u3) (n41 : ¬ G.Adj u4 u1) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      H.Adj u2 u3 ∧ H.Adj u4 u1 ∧
      ∀ a b, G.Adj a b → s(a, b) ≠ s(u1, u2) → s(a, b) ≠ s(u3, u4) → H.Adj a b := by
  let H : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b =>
    (G.Adj a b ∧ s(a, b) ≠ s(u1, u2) ∧ s(a, b) ≠ s(u3, u4)) ∨
      s(a, b) = s(u2, u3) ∨ s(a, b) = s(u4, u1)
  have hH : ∀ a b, H.Adj a b ↔ (G.Adj a b ∧ s(a, b) ≠ s(u1, u2) ∧ s(a, b) ≠ s(u3, u4)) ∨
      s(a, b) = s(u2, u3) ∨ s(a, b) = s(u4, u1) := by
    intro a b
    simp only [H, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · rcases h with ⟨h1, h2, h3⟩ | h | h
        · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
        · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
        · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro rfl
      rcases h with ⟨h1, -, -⟩ | h | h
      · exact G.loopless.irrefl a h1
      · exact d23 (by simp at h; rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all)
      · exact d14 (by simp at h; rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all)
  have g21 := h12.symm
  have g43 := h34.symm
  have n32 : ¬ G.Adj u3 u2 := fun h => n23 h.symm
  have n14 : ¬ G.Adj u1 u4 := fun h => n41 h.symm
  refine ⟨H, ?_, (hH _ _).2 (Or.inr (Or.inl rfl)), (hH _ _).2 (Or.inr (Or.inr rfl)), ?_⟩
  · intro v
    by_cases e1 : v = u1
    · subst e1
      have : H.neighborSet v = insert u4 (G.neighborSet v \ {u2}) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, hH, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h | h) <;> aesop
        · rintro (rfl | ⟨h1, h2⟩) <;> aesop
      rw [this]; exact ncard_insert_diff _ _ _ h12 n14
    by_cases e2 : v = u2
    · subst e2
      have : H.neighborSet v = insert u3 (G.neighborSet v \ {u1}) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, hH, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h | h) <;> aesop
        · rintro (rfl | ⟨h1, h2⟩) <;> aesop
      rw [this]; exact ncard_insert_diff _ _ _ g21 n23
    by_cases e3 : v = u3
    · subst e3
      have : H.neighborSet v = insert u2 (G.neighborSet v \ {u4}) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, hH, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h | h) <;> aesop
        · rintro (rfl | ⟨h1, h2⟩) <;> aesop
      rw [this]; exact ncard_insert_diff _ _ _ h34 n32
    by_cases e4 : v = u4
    · subst e4
      have : H.neighborSet v = insert u1 (G.neighborSet v \ {u3}) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, hH, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h | h) <;> aesop
        · rintro (rfl | ⟨h1, h2⟩) <;> aesop
      rw [this]; exact ncard_insert_diff _ _ _ g43 n41
    · have : H.neighborSet v = G.neighborSet v := by
        ext w; simp only [SimpleGraph.mem_neighborSet, hH, Sym2.eq_iff]
        aesop
      rw [this]
  · intro a b hab h1 h2
    exact (hH a b).2 (Or.inl ⟨hab, h1, h2⟩)

/-- Realization of the matching with partner function `f`. -/
def R (d : Fin n → ℕ) (f : Fin n → Fin n) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard = d v) ∧ ∀ v, G.Adj v (f v)

lemma exists_t (G : SimpleGraph (Fin n)) (q r s : Fin n) (hqs : q ≠ s) (hrs : G.Adj r s)
    (nqs : ¬ G.Adj q s) (hdeg : (G.neighborSet r).ncard ≤ (G.neighborSet q).ncard) :
    ∃ t, G.Adj q t ∧ t ≠ r ∧ ¬ G.Adj r t := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have e1 : ∀ (S : Set (Fin n)) x, x ∈ S → (S \ {x}).ncard + 1 = S.ncard := fun S x hx => by
    rw [Set.ncard_sdiff_singleton_of_mem hx]
    have := (Set.ncard_pos (s := S)).2 ⟨x, hx⟩
    omega
  have e0 : ∀ (S : Set (Fin n)) x, x ∉ S → (S \ {x}).ncard = S.ncard := fun S x hx => by
    rw [Set.diff_singleton_eq_self hx]
  have hsub : G.neighborSet q \ {r} ⊆ (G.neighborSet r \ {q}) \ {s} := by
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet] at ht ⊢
    exact ⟨⟨hcon t ht.1 ht.2, fun h => G.loopless.irrefl q (h ▸ ht.1)⟩,
      fun h => nqs (h ▸ ht.1)⟩
  have h1 := Set.ncard_le_ncard hsub
  have hs : s ∈ G.neighborSet r \ {q} := ⟨hrs, fun h => hqs (Set.mem_singleton_iff.1 h).symm⟩
  have h2 := e1 _ _ hs
  by_cases hqr : G.Adj q r
  · have h3 := e1 _ _ (show r ∈ G.neighborSet q from hqr)
    have h4 := e1 _ _ (show q ∈ G.neighborSet r from hqr.symm)
    omega
  · have h3 := e0 _ _ (show r ∉ G.neighborSet q from hqr)
    have h4 := e0 _ _ (show q ∉ G.neighborSet r from fun h => hqr h.symm)
    omega

/-- The case of Lemma 10(b) where `pr` is an edge and `qs` is not. -/
lemma caseC (G : SimpleGraph (Fin n)) (g : Fin n → Fin n) (hg : ∀ v, g (g v) = v)
    (hall : ∀ v, G.Adj v (g v)) (p q r s : Fin n) (dpq : p ≠ q) (dpr : p ≠ r) (dps : p ≠ s)
    (dqr : q ≠ r) (dqs : q ≠ s) (drs : r ≠ s) (hp : g p = q) (hr : g r = s)
    (hdeg : (G.neighborSet r).ncard ≤ (G.neighborSet q).ncard)
    (hpr : G.Adj p r) (nqs : ¬ G.Adj q s) :
    ∃ G' : SimpleGraph (Fin n), (∀ v, (G'.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      G'.Adj p r ∧ G'.Adj q s ∧
      ∀ v, v ≠ p → v ≠ q → v ≠ r → v ≠ s → G'.Adj v (g v) := by
  have hrs : G.Adj r s := hr ▸ hall r
  obtain ⟨t, hqt, htr, nrt⟩ := exists_t G q r s dqs hrs nqs hdeg
  have dqt : q ≠ t := fun h => G.loopless.irrefl q (h ▸ hqt)
  have dts : t ≠ s := fun h => nqs (h ▸ hqt)
  have dtp : t ≠ p := fun h => nrt (h ▸ hpr.symm)
  obtain ⟨H, hdeg', hts, hsq, hkeep⟩ := switch4 G q t r s dqt dqr dqs htr dts drs hqt hrs
    (fun h => nrt h.symm) (fun h => nqs h.symm)
  refine ⟨H, hdeg', ?_, hsq.symm, ?_⟩
  · refine hkeep p r hpr ?_ ?_
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact dpq h1
      · exact dtp h1.symm
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact dpr h1
      · exact dps h1
  · intro v hvp hvq hvr hvs
    refine hkeep v (g v) (hall v) ?_ ?_
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hvq h1
      · apply dtp
        rw [← h1, ← hg v, h2, ← hp, hg]
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hvr h1
      · exact hvs h1

/-- Lemma 10(b) of the source, for partner functions. -/
lemma switch_real (d : Fin n → ℕ) (g : Fin n → Fin n) (hg : ∀ v, g (g v) = v)
    (p q r s : Fin n) (dpq : p ≠ q) (dpr : p ≠ r) (dps : p ≠ s) (dqr : q ≠ r) (dqs : q ≠ s)
    (drs : r ≠ s) (hp : g p = q) (hr : g r = s) (hd1 : d r ≤ d q) (hd2 : d s ≤ d p)
    (hR : R d g) :
    R d (fun v => Equiv.swap q r (g (Equiv.swap q r v))) := by
  obtain ⟨G, hG, hall⟩ := hR
  have hq : g q = p := by rw [← hp, hg]
  have hs : g s = r := by rw [← hr, hg]
  obtain ⟨G', hdeg', hpr', hqs', hrest⟩ : ∃ G' : SimpleGraph (Fin n),
      (∀ v, (G'.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      G'.Adj p r ∧ G'.Adj q s ∧
      ∀ v, v ≠ p → v ≠ q → v ≠ r → v ≠ s → G'.Adj v (g v) := by
    by_cases hpr : G.Adj p r
    · by_cases hqs : G.Adj q s
      · exact ⟨G, fun _ => rfl, hpr, hqs, fun v _ _ _ _ => hall v⟩
      · exact caseC G g hg hall p q r s dpq dpr dps dqr dqs drs hp hr
          (by rw [hG, hG]; exact hd1) hpr hqs
    · by_cases hqs : G.Adj q s
      · obtain ⟨G', h1, h2, h3, h4⟩ := caseC G g hg hall q p s r dpq.symm dqs dqr dps dpr
          drs.symm hq hs (by rw [hG, hG]; exact hd2) hqs hpr
        exact ⟨G', h1, h3, h2, fun v a b c e => h4 v b a e c⟩
      · have hpq : G.Adj p q := hp ▸ hall p
        have hsr : G.Adj s r := (hr ▸ hall r).symm
        obtain ⟨H, hdeg', hqs', hrp', hkeep⟩ := switch4 G p q s r dpq dps dpr dqs dqr drs.symm
          hpq hsr hqs (fun h => hpr h.symm)
        refine ⟨H, hdeg', hrp'.symm, hqs', fun v hvp hvq hvr hvs => hkeep v (g v) (hall v) ?_ ?_⟩
        · intro h
          rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hvp h1
          · exact hvq h1
        · intro h
          rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hvs h1
          · exact hvr h1
  refine ⟨G', fun v => (hdeg' v).trans (hG v), fun v => ?_⟩
  show G'.Adj v (Equiv.swap q r (g (Equiv.swap q r v)))
  by_cases hvp : v = p
  · rw [hvp, Equiv.swap_apply_of_ne_of_ne dpq dpr, hp, Equiv.swap_apply_left]
    exact hpr'
  by_cases hvq : v = q
  · rw [hvq, Equiv.swap_apply_left, hr, Equiv.swap_apply_of_ne_of_ne dqs.symm drs.symm]
    exact hqs'
  by_cases hvr : v = r
  · rw [hvr, Equiv.swap_apply_right, hq, Equiv.swap_apply_of_ne_of_ne dpq dpr]
    exact hpr'.symm
  by_cases hvs : v = s
  · rw [hvs, Equiv.swap_apply_of_ne_of_ne dqs.symm drs.symm, hs, Equiv.swap_apply_right]
    exact hqs'.symm
  rw [Equiv.swap_apply_of_ne_of_ne hvq hvr]
  have h1 : g v ≠ q := fun h => hvp (by rw [← hg v, h, hq])
  have h2 : g v ≠ r := fun h => hvs (by rw [← hg v, h, hr])
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact hrest v hvp hvq hvr hvs

lemma conj_invol (g : Fin n → Fin n) (hg : ∀ v, g (g v) = v) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ v, σ (σ v) = v) : ∀ v, σ (g (σ (σ (g (σ v))))) = v := by
  intro v
  rw [hσ, hg, hσ]

lemma conj_fp (g : Fin n → Fin n) (hfp : ∀ v, g v ≠ v) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ v, σ (σ v) = v) : ∀ v, σ (g (σ v)) ≠ v := by
  intro v h
  apply hfp (σ v)
  have := congrArg σ h
  rwa [hσ] at this

lemma swap_invol (a b : Fin n) : ∀ v, Equiv.swap a b (Equiv.swap a b v) = v :=
  fun v => Equiv.swap_apply_self a b v

variable {m : ℕ}

/-- Every realizable perfect matching yields a realization of `M⁻` (Theorem 9, `M⁻ ⪯ M`). -/
lemma toMinus (d : Fin (2 * m) → ℕ) (hd : Antitone d) :
    ∀ j k, k + j = m → ∀ f : Fin (2 * m) → Fin (2 * m), (∀ v, f (f v) = v) → (∀ v, f v ≠ v) →
      (∀ i : Fin (2 * m), i.val < k → f i = Fin.rev i) → R d f → R d Fin.rev := by
  intro j
  induction j with
  | zero =>
    intro k hk f hinv hfp hagree hR
    have : f = Fin.rev := by
      funext i
      by_cases hi : i.val < k
      · exact hagree i hi
      · have h0 : (Fin.rev i).val < k := by rw [Fin.val_rev]; omega
        have := hagree _ h0
        rw [Fin.rev_rev] at this
        conv_lhs => rw [← this]
        exact hinv _
    exact this ▸ hR
  | succ j ih =>
    intro k hk f hinv hfp hagree hR
    have hkm : k < m := by omega
    let K : Fin (2 * m) := ⟨k, by omega⟩
    have outer : ∀ i : Fin (2 * m), (Fin.rev i).val < k → f i = Fin.rev i := by
      intro i hi
      have := hagree _ hi
      rw [Fin.rev_rev] at this
      conv_lhs => rw [← this]
      exact hinv _
    by_cases hK : f K = Fin.rev K
    · refine ih (k + 1) (by omega) f hinv hfp (fun i hi => ?_) hR
      by_cases hik : i.val < k
      · exact hagree i hik
      · have : i = K := Fin.ext (by simp [K]; omega)
        rw [this]; exact hK
    have hKv : K.val = k := rfl
    have rv : ∀ i : Fin (2 * m), (Fin.rev i).val = 2 * m - 1 - i.val := fun i => by
      rw [Fin.val_rev]; omega
    have hKK : K ≠ Fin.rev K := fun h => by
      have := congrArg Fin.val h; rw [rv] at this; omega
    set a := f K with ha
    set b := f (Fin.rev K) with hb
    have hfa : f a = K := by rw [ha, hinv]
    have hfb : f b = Fin.rev K := by rw [hb, hinv]
    have hab : a ≠ b := fun h => hKK (calc K = f a := hfa.symm
      _ = f b := by rw [h]
      _ = Fin.rev K := hfb)
    have haK : a ≠ K := hfp K
    have hbR : b ≠ Fin.rev K := hfp _
    have hbK : b ≠ K := fun h => hK (calc f K = f b := by rw [h]
      _ = Fin.rev K := hfb)
    have va : ¬ a.val < k := fun h => hK (by
      have h1 := hagree a h
      rw [hfa] at h1
      rw [h1, Fin.rev_rev])
    have va' : ¬ (Fin.rev a).val < k := fun h => hK (by
      have h1 := outer a h
      rw [hfa] at h1
      rw [h1, Fin.rev_rev])
    have vb : ¬ b.val < k := fun h => hbK (by
      have h1 := hagree b h
      rw [hfb] at h1
      exact Fin.rev_injective h1.symm)
    have vb' : ¬ (Fin.rev b).val < k := fun h => hbK (by
      have h1 := outer b h
      rw [hfb] at h1
      exact Fin.rev_injective h1.symm)
    rw [rv] at va' vb'
    have haK' := Fin.val_ne_of_ne haK
    have hbK' := Fin.val_ne_of_ne hbK
    have hK' := Fin.val_ne_of_ne hK
    have hbR' := Fin.val_ne_of_ne hbR
    have hab' := Fin.val_ne_of_ne hab
    rw [rv] at hK' hbR'
    have hR' := switch_real d f hinv K a (Fin.rev K) b (Ne.symm haK) hKK (Ne.symm hbK) hK hab
      hbR.symm rfl rfl (hd (Fin.le_iff_val_le_val.2 (by rw [rv]; omega)))
      (hd (Fin.le_iff_val_le_val.2 (by omega))) hR
    refine ih (k + 1) (by omega) _ (conj_invol f hinv _ (swap_invol _ _))
      (conj_fp f hfp _ (swap_invol _ _)) (fun i hi => ?_) hR'
    by_cases hik : i.val < k
    · have h1 : i ≠ a := fun h => by rw [h] at hik; omega
      have h2 : i ≠ Fin.rev K := fun h => by
        have := congrArg Fin.val h; rw [rv] at this; omega
      have h3 : Fin.rev i ≠ a := fun h => by
        have := congrArg Fin.val h; rw [rv] at this; omega
      have h4 : Fin.rev i ≠ Fin.rev K := fun h => by
        have := congrArg Fin.val h; rw [rv, rv] at this; omega
      show Equiv.swap a (Fin.rev K) (f (Equiv.swap a (Fin.rev K) i)) = Fin.rev i
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hagree i hik, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · have : i = K := Fin.ext (by omega)
      rw [this]
      show Equiv.swap a (Fin.rev K) (f (Equiv.swap a (Fin.rev K) K)) = Fin.rev K
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm haK) hKK, ← ha, Equiv.swap_apply_left]

/-- A realization of `M⁺` yields one of every perfect matching (Theorem 9, `M ⪯ M⁺`). -/
lemma fromPlus (d : Fin (2 * m) → ℕ) (hd : Antitone d) (fp : Fin (2 * m) → Fin (2 * m))
    (hfp1 : ∀ i, (fp i).val / 2 = i.val / 2) (hfp2 : ∀ i, fp i ≠ i) (hRp : R d fp) :
    ∀ j k, k + j = m → ∀ f : Fin (2 * m) → Fin (2 * m), (∀ v, f (f v) = v) → (∀ v, f v ≠ v) →
      (∀ i : Fin (2 * m), i.val < 2 * k → (f i).val / 2 = i.val / 2) → R d f := by
  intro j
  induction j with
  | zero =>
    intro k hk f hinv hfp hagree
    have : f = fp := by
      funext i
      have h1 := hagree i (by omega)
      have h2 := hfp1 i
      have h3 := Fin.val_ne_of_ne (hfp i)
      have h4 := Fin.val_ne_of_ne (hfp2 i)
      exact Fin.ext (by omega)
    exact this ▸ hRp
  | succ j ih =>
    intro k hk f hinv hfp hagree
    have hkm : k < m := by omega
    let X : Fin (2 * m) := ⟨2 * k, by omega⟩
    let Y : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
    have hXv : X.val = 2 * k := rfl
    have hYv : Y.val = 2 * k + 1 := rfl
    have hXY' : X ≠ Y := fun h => by have := congrArg Fin.val h; omega
    by_cases hXY : f X = Y
    · refine ih (k + 1) (by omega) f hinv hfp (fun i hi => ?_)
      by_cases hik : i.val < 2 * k
      · exact hagree i hik
      · by_cases hi2 : i.val = 2 * k
        · have : i = X := Fin.ext hi2
          rw [this, hXY, hXv, hYv]; omega
        · have : i = Y := Fin.ext (by omega)
          have hYX : f Y = X := by rw [← hXY, hinv]
          rw [this, hYX, hXv, hYv]; omega
    set a := f X with ha
    set b := f Y with hb
    have hfa : f a = X := by rw [ha, hinv]
    have hfb : f b = Y := by rw [hb, hinv]
    have haX : a ≠ X := hfp X
    have hbY : b ≠ Y := hfp Y
    have hbX : b ≠ X := fun h => hXY (calc f X = f b := by rw [h]
      _ = Y := hfb)
    have hab : a ≠ b := fun h => hXY' (calc X = f a := hfa.symm
      _ = f b := by rw [h]
      _ = Y := hfb)
    have va : ¬ a.val < 2 * k := fun h => by
      have h1 := hagree a h
      rw [hfa, hXv] at h1
      omega
    have vb : ¬ b.val < 2 * k := fun h => by
      have h1 := hagree b h
      rw [hfb, hYv] at h1
      omega
    have haX' := Fin.val_ne_of_ne haX
    have haY' := Fin.val_ne_of_ne hXY
    have hbX' := Fin.val_ne_of_ne hbX
    have hbY' := Fin.val_ne_of_ne hbY
    rw [hXv] at haX' hbX'
    rw [hYv] at haY' hbY'
    set f' : Fin (2 * m) → Fin (2 * m) := fun v => Equiv.swap Y a (f (Equiv.swap Y a v))
      with hf'
    have hf'X : f' X = Y := by
      simp only [hf']
      rw [Equiv.swap_apply_of_ne_of_ne hXY' (Ne.symm haX), ← ha, Equiv.swap_apply_right]
    have hf'a : f' a = b := by
      simp only [hf']
      rw [Equiv.swap_apply_right, ← hb, Equiv.swap_apply_of_ne_of_ne hbY hab.symm]
    have hf'Y : f' Y = X := by
      simp only [hf']
      rw [Equiv.swap_apply_left, hfa, Equiv.swap_apply_of_ne_of_ne hXY' (Ne.symm haX)]
    have hinv' : ∀ v, f' (f' v) = v := conj_invol f hinv _ (swap_invol _ _)
    have hR' : R d f' := by
      refine ih (k + 1) (by omega) f' hinv' (conj_fp f hfp _ (swap_invol _ _)) (fun i hi => ?_)
      by_cases hik : i.val < 2 * k
      · have h1 : i ≠ Y := fun h => by rw [h] at hik; omega
        have h2 : i ≠ a := fun h => by rw [h] at hik; omega
        have hfi := hagree i hik
        have h3 : f i ≠ Y := fun h => by rw [h, hYv] at hfi; omega
        have h4 : f i ≠ a := fun h => by
          have := congrArg Fin.val h
          omega
        have : f' i = f i := by
          simp only [hf']
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        rw [this]; exact hfi
      · by_cases hi2 : i.val = 2 * k
        · have : i = X := Fin.ext hi2
          rw [this, hf'X, hXv, hYv]; omega
        · have : i = Y := Fin.ext (by omega)
          rw [this, hf'Y, hXv, hYv]; omega
    have key := switch_real d f' hinv' X Y a b hXY' (Ne.symm haX) (Ne.symm hbX) (Ne.symm hXY)
      hbY.symm hab hf'X hf'a (hd (Fin.le_iff_val_le_val.2 (by omega)))
      (hd (Fin.le_iff_val_le_val.2 (by omega))) hR'
    have : (fun v => Equiv.swap Y a (f' (Equiv.swap Y a v))) = f := by
      funext v
      simp only [hf', Equiv.swap_apply_self]
    rwa [this] at key

lemma partner (M : SimpleGraph (Fin n)) (hM : IsPerfectMatching M) :
    ∃ f : Fin n → Fin n, ∀ v w, M.Adj v w ↔ w = f v :=
  ⟨fun v => (hM v).choose, fun v w =>
    ⟨fun h => (hM v).choose_spec.2 w h, fun h => h ▸ (hM v).choose_spec.1⟩⟩

lemma partner_props (M : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v w, M.Adj v w ↔ w = f v) : (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v) := by
  refine ⟨fun v => ?_, fun v h => ?_⟩
  · have h1 : M.Adj v (f v) := (hf v _).2 rfl
    exact ((hf _ _).1 h1.symm).symm
  · have h1 : M.Adj v (f v) := (hf v _).2 rfl
    rw [h] at h1
    exact M.loopless.irrefl v h1

lemma pm_of (M : SimpleGraph (Fin n)) (f : Fin n → Fin n) (hf : ∀ v w, M.Adj v w ↔ w = f v) :
    IsPerfectMatching M :=
  fun v => ⟨f v, (hf v _).2 rfl, fun w h => (hf v w).1 h⟩

lemma realizes_iff (d : Fin n → ℕ) (M : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v w, M.Adj v w ↔ w = f v) : Realizes d M ↔ R d f := by
  constructor
  · rintro ⟨G, h1, h2⟩
    exact ⟨G, h1, fun v => h2 ((hf v (f v)).2 rfl)⟩
  · rintro ⟨G, h1, h2⟩
    refine ⟨G, h1, ?_⟩
    intro a b h
    rw [(hf a b).1 h]
    exact h2 a

lemma minus_adj (v w : Fin (2 * m)) : (Mminus (2 * m)).Adj v w ↔ w = Fin.rev v := by
  simp only [Mminus, SimpleGraph.fromRel_adj, Fin.ext_iff, Fin.val_rev]
  constructor
  · rintro ⟨-, h | h⟩ <;> omega
  · intro h
    refine ⟨fun h' => ?_, Or.inl (by omega)⟩
    rw [Fin.ext_iff] at h'
    omega

/-- The partner function of `M⁺`. -/
def fplus (v : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by split_ifs <;> omega⟩

lemma plus_adj (v w : Fin (2 * m)) : (Mplus (2 * m)).Adj v w ↔ w = fplus v := by
  simp only [Mplus, SimpleGraph.fromRel_adj, Fin.ext_iff, fplus]
  constructor
  · rintro ⟨hne, h | h⟩ <;> have hne' := Fin.val_ne_of_ne hne <;> split_ifs <;> omega
  · intro h
    split_ifs at h with h0
    · exact ⟨fun h' => by rw [Fin.ext_iff] at h'; omega, Or.inl (by omega)⟩
    · exact ⟨fun h' => by rw [Fin.ext_iff] at h'; omega, Or.inl (by omega)⟩

theorem main_proof : type_of% @OMA.S_arxiv_2510_01110.main := by
  intro m d hd
  refine ⟨⟨?_, fun h => ⟨_, pm_of _ _ minus_adj, h⟩⟩, ⟨fun h => h _ (pm_of _ _ plus_adj), ?_⟩⟩
  · rintro ⟨M, hM, hR⟩
    obtain ⟨f, hf⟩ := partner M hM
    obtain ⟨hi, hfp⟩ := partner_props M f hf
    have := toMinus d hd m 0 (by omega) f hi hfp (fun i h => absurd h (Nat.not_lt_zero _))
      ((realizes_iff d M f hf).1 hR)
    exact (realizes_iff d _ Fin.rev minus_adj).2 this
  · intro h M hM
    obtain ⟨f, hf⟩ := partner M hM
    obtain ⟨hi, hfp⟩ := partner_props M f hf
    obtain ⟨-, hp2⟩ := partner_props _ fplus plus_adj
    have hp1 : ∀ i : Fin (2 * m), (fplus i).val / 2 = i.val / 2 := by
      intro i
      simp only [fplus]
      split_ifs <;> omega
    have := fromPlus d hd fplus hp1 hp2 ((realizes_iff d _ fplus plus_adj).1 h) m 0 (by omega)
      f hi hfp (fun i h => absurd h (Nat.not_lt_zero _))
    exact (realizes_iff d M f hf).2 this

end OMA.P_arxiv_2510_01110

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01110.main :=
  OMA.P_arxiv_2510_01110.main_proof
