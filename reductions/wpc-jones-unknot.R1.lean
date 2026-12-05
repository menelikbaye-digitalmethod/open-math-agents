import OMAStatements.S_wpc_jones_unknot

/-!
Reduction of the Jones Unknot Problem for closed braids into the low-braid-index regime
(1 <= n <= 2, corresponding to 2- and 3-strand closed braids, resolved by Birman-Menasco and
Stoimenow) and the higher-braid-index regime (3 <= n, corresponding to closed braids on 4 or
more strands).

Unconditional results established before splitting:
1. Cut-invariance of the strand permutation proving every_generator_mem_of_closesToKnot and
   le_length_of_closesToKnot: if w : Word n closes to a single-component knot, every Artin
   generator i in Fin n occurs at least once in w, hence n <= w.length.
2. Cyclic conjugation eqv_append_comm via iterated MarkovMove.rotate, and an inductive
   destabilization theorem unknot_of_length_le proving that for every n and every w : Word n
   with closesToKnot w and w.length <= n (covering n = 0, w = [], and all minimal-length
   Coxeter-type closed braids on n + 1 strands), <n, w> is Markov-equivalent to <0, []>
   without even invoking jones w = 1.
3. Complete 2-strand (n = 1) free-cancellation reduction word_one_eqv_replicate via
   MarkovMove.cancel, parity invariants odd_length_of_closesToKnot_one and writhe_mod_two, and
   unconditional unknotting unknot_one_of_writhe_natAbs_le_one for all 2-strand knot braids of
   arbitrary length whose signed crossing sum (writhe) has absolute value at most 1.
-/

open OMA.S_wpc_jones_unknot
open scoped BigOperators

namespace OMA.R_wpc_jones_unknot_R1

private lemma swap_preserves_le_of_ne {n : ℕ} {r m : Fin n} (hrm : r ≠ m)
    (x : Fin (n + 1)) :
    (Equiv.swap r.castSucc r.succ x).val ≤ m.val ↔ x.val ≤ m.val := by
  have hr_ne_m : r.val ≠ m.val := fun h => hrm (Fin.ext h)
  by_cases hxc : x = r.castSucc
  · subst hxc
    rw [Equiv.swap_apply_left]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · by_cases hxs : x = r.succ
    · subst hxs
      rw [Equiv.swap_apply_right]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxc hxs]

private lemma list_prod_preserves_le {n : ℕ} (m : Fin n) :
    ∀ (w : Word n), (∀ c ∈ w, c.1 ≠ m) →
      ∀ x : Fin (n + 1),
        ((w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod x).val ≤ m.val ↔ x.val ≤ m.val
  | [], _, x => Iff.rfl
  | c :: rest, hne, x => by
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      have hhead : c.1 ≠ m := hne c List.mem_cons_self
      have htail : ∀ c' ∈ rest, c'.1 ≠ m :=
        fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
      rw [swap_preserves_le_of_ne hhead]
      exact list_prod_preserves_le m rest htail x

private lemma zpow_preserves_le {n : ℕ} {m : Fin n} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ x : Fin (n + 1), (σ x).val ≤ m.val ↔ x.val ≤ m.val) :
    ∀ (k : ℤ) (x : Fin (n + 1)), ((σ ^ k) x).val ≤ m.val ↔ x.val ≤ m.val := by
  have hσ_inv : ∀ x : Fin (n + 1), (σ⁻¹ x).val ≤ m.val ↔ x.val ≤ m.val := by
    intro x
    have h := hσ (σ⁻¹ x)
    simpa using h.symm
  intro k
  induction k using Int.induction_on with
  | zero => intro x; rfl
  | succ i ih =>
    intro x
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih (σ x), hσ x]
  | pred i ih =>
    intro x
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (σ⁻¹ x), hσ_inv x]

private lemma every_generator_mem_of_closesToKnot {n : ℕ} {w : Word n}
    (hknot : closesToKnot w) (m : Fin n) :
    ∃ c ∈ w, c.1 = m := by
  by_contra hnone
  have hall_ne : ∀ c ∈ w, c.1 ≠ m := fun c hc hcm => hnone ⟨c, hc, hcm⟩
  let σ : Equiv.Perm (Fin (n + 1)) := (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod
  have hσ : ∀ x : Fin (n + 1), (σ x).val ≤ m.val ↔ x.val ≤ m.val :=
    list_prod_preserves_le m w hall_ne
  obtain ⟨k, hk⟩ := hknot 0 (Fin.last n)
  have hiff := zpow_preserves_le hσ k 0
  have h0 : (0 : Fin (n + 1)).val ≤ m.val := Nat.zero_le m.val
  have hlast : (Fin.last n).val ≤ m.val := by
    change ((σ ^ k) 0).val ≤ m.val ↔ (0 : Fin (n + 1)).val ≤ m.val at hiff
    rw [hk] at hiff
    exact hiff.mpr h0
  have hm_lt : m.val < n := m.isLt
  simp only [Fin.val_last] at hlast
  omega

private lemma toFinset_card_le_length {α : Type} [DecidableEq α] :
    ∀ L : List α, L.toFinset.card ≤ L.length
  | [] => by simp
  | a :: rest => by
      simp only [List.toFinset_cons, List.length_cons]
      exact le_trans (Finset.card_insert_le a rest.toFinset)
        (Nat.add_le_add_right (toFinset_card_le_length rest) 1)

private lemma nodup_of_toFinset_card_eq_length {α : Type} [DecidableEq α] :
    ∀ {L : List α}, L.toFinset.card = L.length → L.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hcard => by
      simp only [List.toFinset_cons, List.length_cons] at hcard
      have ha_not : a ∉ rest.toFinset := by
        intro ha_mem
        rw [Finset.insert_eq_of_mem ha_mem] at hcard
        have hle := toFinset_card_le_length rest
        omega
      rw [Finset.card_insert_of_notMem ha_not] at hcard
      have hrest : rest.toFinset.card = rest.length := by omega
      exact List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp ha_not,
        nodup_of_toFinset_card_eq_length hrest⟩

private lemma le_length_of_closesToKnot {n : ℕ} {w : Word n}
    (hknot : closesToKnot w) : n ≤ w.length := by
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ (w.map Prod.fst).toFinset := by
    intro m _
    obtain ⟨c, hc, rfl⟩ := every_generator_mem_of_closesToKnot hknot m
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  calc n
      = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ ≤ (w.map Prod.fst).toFinset.card := Finset.card_le_card huniv
    _ ≤ (w.map Prod.fst).length := toFinset_card_le_length _
    _ = w.length := List.length_map _

private lemma eqv_append_comm {n : ℕ} :
    ∀ (u v : Word n), Relation.EqvGen MarkovMove ⟨n, u ++ v⟩ ⟨n, v ++ u⟩
  | [], v => by
      simp only [List.nil_append, List.append_nil]
      exact Relation.EqvGen.refl _
  | c :: u, v => by
      simp only [List.cons_append]
      have h1 : Relation.EqvGen MarkovMove ⟨n, c :: (u ++ v)⟩ ⟨n, (u ++ v) ++ [c]⟩ :=
        Relation.EqvGen.rel _ _ (MarkovMove.rotate n (u ++ v) c)
      rw [List.append_assoc] at h1
      have h2 : Relation.EqvGen MarkovMove ⟨n, u ++ (v ++ [c])⟩ ⟨n, (v ++ [c]) ++ u⟩ :=
        eqv_append_comm u (v ++ [c])
      rw [List.append_assoc] at h2
      exact Relation.EqvGen.trans _ _ _ h1 h2

private lemma unknot_of_length_eq_and_surj :
    ∀ (n : ℕ) (w : Word n), w.length = n → (∀ m : Fin n, ∃ c ∈ w, c.1 = m) →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩
  | 0, w, hlen, _ => by
      rw [List.length_eq_zero_iff.mp hlen]
      exact Relation.EqvGen.refl _
  | n + 1, w, hlen, hsurj => by
      let L : List (Fin (n + 1)) := w.map Prod.fst
      have hL_univ : L.toFinset = Finset.univ := by
        ext m
        simp only [Finset.mem_univ, iff_true, List.mem_toFinset, L, List.mem_map]
        exact hsurj m
      have hL_nodup : L.Nodup := by
        apply nodup_of_toFinset_card_eq_length
        rw [hL_univ, Finset.card_fin, List.length_map, hlen]
      obtain ⟨c₀, hc₀_mem, hc₀_last⟩ := hsurj (Fin.last n)
      obtain ⟨u, v, hw_eq⟩ := List.append_of_mem hc₀_mem
      have hc₀_pair : c₀ = (Fin.last n, c₀.2) := Prod.ext hc₀_last rfl
      have hvu_not_last : ∀ c ∈ v ++ u, c.1 ≠ Fin.last n := by
        have hL_eq : L = u.map Prod.fst ++ Fin.last n :: v.map Prod.fst := by
          simp [L, hw_eq, hc₀_last]
        rw [hL_eq, List.nodup_middle, List.nodup_cons] at hL_nodup
        intro c hc heq
        apply hL_nodup.1
        rw [List.mem_append] at hc ⊢
        rcases hc with hcv | hcu
        · exact Or.inr (List.mem_map.mpr ⟨c, hcv, heq⟩)
        · exact Or.inl (List.mem_map.mpr ⟨c, hcu, heq⟩)
      have hvu_lt : ∀ x : {c : Fin (n + 1) × Bool // c ∈ v ++ u}, x.1.1.val < n := by
        intro x
        have hne := hvu_not_last x.1 x.2
        have hlt := x.1.1.isLt
        have hval_ne : x.1.1.val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let w' : Word n := (v ++ u).attach.map fun x => (⟨x.1.1.val, hvu_lt x⟩, x.1.2)
      have hw'_map : w'.map (fun c => (c.1.castSucc, c.2)) = v ++ u := by
        dsimp [w']
        rw [List.map_map]
        have hid : ((fun c : Fin n × Bool => (c.1.castSucc, c.2)) ∘
            fun x : {c : Fin (n + 1) × Bool // c ∈ v ++ u} =>
              (⟨x.1.1.val, hvu_lt x⟩, x.1.2)) = Subtype.val := by
          ext x : 1
          apply Prod.ext
          · apply Fin.ext
            rfl
          · rfl
        rw [hid, List.attach_map_subtype_val]
      have hw'_len : w'.length = n := by
        have hlen_split : w.length = u.length + 1 + v.length := by
          rw [hw_eq, List.length_append, List.length_cons]
          omega
        dsimp [w']
        rw [List.length_map, List.length_attach, List.length_append]
        omega
      have hw'_surj : ∀ m : Fin n, ∃ c ∈ w', c.1 = m := by
        intro m
        obtain ⟨c, hc_mem, hc_eq⟩ := hsurj m.castSucc
        have hc_ne_c₀ : c ≠ c₀ := by
          intro hcc
          rw [hcc, hc₀_last] at hc_eq
          have hval := congr_arg Fin.val hc_eq
          simp only [Fin.val_last, Fin.val_castSucc] at hval
          exact absurd hval (ne_of_lt m.isLt).symm
        have hc_vu : c ∈ v ++ u := by
          rw [hw_eq, List.mem_append, List.mem_cons] at hc_mem
          rw [List.mem_append]
          rcases hc_mem with hcu | rfl | hcv
          · exact Or.inr hcu
          · exact absurd rfl hc_ne_c₀
          · exact Or.inl hcv
        refine ⟨(⟨c.1.val, hvu_lt ⟨c, hc_vu⟩⟩, c.2), ?_, ?_⟩
        · dsimp [w']
          exact List.mem_map.mpr ⟨⟨c, hc_vu⟩, List.mem_attach _ _, rfl⟩
        · apply Fin.ext
          simpa using congr_arg Fin.val hc_eq
      have heqv1 : Relation.EqvGen MarkovMove ⟨n + 1, w⟩
          ⟨n + 1, (v ++ u) ++ [(Fin.last n, c₀.2)]⟩ := by
        rw [hw_eq, hc₀_pair]
        have hr1 : Relation.EqvGen MarkovMove
            ⟨n + 1, u ++ ((Fin.last n, c₀.2) :: v)⟩
            ⟨n + 1, ((Fin.last n, c₀.2) :: v) ++ u⟩ :=
          eqv_append_comm u ((Fin.last n, c₀.2) :: v)
        rw [List.cons_append] at hr1
        have hr2 : Relation.EqvGen MarkovMove
            ⟨n + 1, (Fin.last n, c₀.2) :: (v ++ u)⟩
            ⟨n + 1, (v ++ u) ++ [(Fin.last n, c₀.2)]⟩ :=
          Relation.EqvGen.rel _ _ (MarkovMove.rotate (n + 1) (v ++ u) (Fin.last n, c₀.2))
        exact Relation.EqvGen.trans _ _ _ hr1 hr2
      have heqv2 : Relation.EqvGen MarkovMove
          ⟨n + 1, (v ++ u) ++ [(Fin.last n, c₀.2)]⟩ ⟨n, w'⟩ := by
        rw [← hw'_map]
        exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (MarkovMove.stabilize n w' c₀.2))
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ heqv1 heqv2)
        (unknot_of_length_eq_and_surj n w' hw'_len hw'_surj)

private lemma unknot_of_length_le {n : ℕ} {w : Word n}
    (hknot : closesToKnot w) (hle : w.length ≤ n) :
    Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩ := by
  have hge : n ≤ w.length := le_length_of_closesToKnot hknot
  exact unknot_of_length_eq_and_surj n w (le_antisymm hle hge)
    (every_generator_mem_of_closesToKnot hknot)

private lemma sum_writhe_eq_foldr {n : ℕ} :
    ∀ w : Word n,
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) =
        w.foldr (fun c acc => if c.2 then acc + 1 else acc - 1) (0 : ℤ)
  | [] => by simp
  | c :: rest => by
      change (∑ k : Fin (rest.length + 1), if ((c :: rest).get k).2 then (1 : ℤ) else -1) = _
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.foldr_cons]
      have ih := sum_writhe_eq_foldr rest
      simp only [List.get_eq_getElem] at ih
      rw [ih]
      by_cases hc2 : c.2 = true
      · simp only [hc2, ↓reduceIte]; ring
      · simp only [Bool.not_eq_true] at hc2
        simp only [hc2, Bool.false_eq_true, ↓reduceIte]; ring

private lemma all_same_or_adj_opposite :
    ∀ w : Word 1,
      (∃ (m : ℕ) (s : Bool), w = List.replicate m (0, s)) ∨
        (∃ (p q : Word 1) (s : Bool), w = p ++ [(0, s), (0, !s)] ++ q)
  | [] => Or.inl ⟨0, true, rfl⟩
  | c :: rest => by
      have hc0 : c = (0, c.2) := Prod.ext (Subsingleton.elim c.1 0) rfl
      rcases all_same_or_adj_opposite rest with ⟨m, s, hm⟩ | ⟨p, q, s, hpq⟩
      · cases m with
        | zero =>
            refine Or.inl ⟨1, c.2, ?_⟩
            rw [hm, hc0]
            rfl
        | succ k =>
            by_cases hcs : c.2 = s
            · refine Or.inl ⟨k + 2, s, ?_⟩
              rw [hc0, hcs, hm]
              rfl
            · refine Or.inr ⟨[], List.replicate k (0, s), c.2, ?_⟩
              have hs_not : s = !c.2 := by
                revert hcs
                cases c.2 <;> cases s <;> decide
              rw [hc0, hm, hs_not]
              rfl
      · refine Or.inr ⟨c :: p, q, s, ?_⟩
        simp [hpq, List.cons_append]

private lemma foldr_replicate_one (m : ℕ) (s : Bool) :
    (List.replicate m ((0 : Fin 1), s)).foldr
      (fun c acc => if c.2 then acc + 1 else acc - 1) (0 : ℤ) =
        if s then (m : ℤ) else -(m : ℤ) := by
  induction m with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.foldr_cons, ih]
      cases s <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)

private lemma word_one_eqv_replicate_aux :
    ∀ (L : ℕ) (w : Word 1), w.length ≤ L →
      ∃ (m : ℕ) (s : Bool),
        Relation.EqvGen MarkovMove ⟨1, w⟩ ⟨1, List.replicate m (0, s)⟩ ∧
        w.foldr (fun c acc => if c.2 then acc + 1 else acc - 1) (0 : ℤ) =
          if s then (m : ℤ) else -(m : ℤ)
  | 0, w, hL => by
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)
      subst hw
      exact ⟨0, true, Relation.EqvGen.refl _, rfl⟩
  | L + 1, w, hL => by
      rcases all_same_or_adj_opposite w with ⟨m, s, rfl⟩ | ⟨p, q, s, rfl⟩
      · exact ⟨m, s, Relation.EqvGen.refl _, foldr_replicate_one m s⟩
      · have hlen_pq : (p ++ q).length ≤ L := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
          omega
        obtain ⟨m, s', heqv, hfold⟩ := word_one_eqv_replicate_aux L (p ++ q) hlen_pq
        have hcancel : Relation.EqvGen MarkovMove
            ⟨1, p ++ [(0, s), (0, !s)] ++ q⟩ ⟨1, p ++ q⟩ :=
          Relation.EqvGen.rel _ _ (MarkovMove.cancel 1 p q 0 s)
        let step : Fin 1 × Bool → ℤ → ℤ := fun c acc => if c.2 then acc + 1 else acc - 1
        have hmid : ∀ x : ℤ, [(0, s), (0, !s)].foldr step x = x := by
          intro x
          cases s <;> simp [step]
        have hfold_eq :
            (p ++ [(0, s), (0, !s)] ++ q).foldr step 0 = (p ++ q).foldr step 0 := by
          rw [List.foldr_append, List.foldr_append, hmid, ← List.foldr_append]
        exact ⟨m, s', Relation.EqvGen.trans _ _ _ hcancel heqv, hfold_eq.trans hfold⟩

private lemma odd_length_of_closesToKnot_one {w : Word 1} (hknot : closesToKnot w) :
    Odd w.length := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hprod : ∀ u : Word 1,
      (u.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod = τ ^ u.length := by
    intro u
    induction u with
    | nil => simp
    | cons c rest ih =>
        have hc0 : c.1 = 0 := Subsingleton.elim c.1 0
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, hc0]
        change τ * τ ^ rest.length = τ ^ (rest.length + 1)
        rw [pow_succ']
  by_contra hnot_odd
  have heven : Even w.length := Nat.not_odd_iff_even.mp hnot_odd
  rcases heven with ⟨m, hm⟩
  have hm2 : m + m = 2 * m := (two_mul m).symm
  have hτ_sq : τ ^ 2 = 1 := by
    ext x
    fin_cases x <;> decide
  have hσ_one : (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod = 1 := by
    rw [hprod w, hm, hm2, pow_mul, hτ_sq, one_pow]
  obtain ⟨k, hk⟩ := hknot 0 1
  change (((w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod ^ k) (0 : Fin 2)) = 1 at hk
  rw [hσ_one, one_zpow] at hk
  exact absurd hk (by decide)

private lemma foldr_writhe_mod_two {n : ℕ} :
    ∀ w : Word n,
      (w.foldr (fun c acc => if c.2 then acc + 1 else acc - 1) (0 : ℤ)) % 2 =
        (w.length : ℤ) % 2
  | [] => by simp
  | c :: rest => by
      simp only [List.foldr_cons, List.length_cons]
      have ih := foldr_writhe_mod_two rest
      cases c.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> omega

private lemma unknot_one_or_three_le_writhe (w : Word 1) (hknot : closesToKnot w) :
    Relation.EqvGen MarkovMove ⟨1, w⟩ ⟨0, []⟩ ∨
      3 ≤ (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1).natAbs := by
  have hodd : Odd w.length := odd_length_of_closesToKnot_one hknot
  obtain ⟨m, s, heqv, hfold⟩ := word_one_eqv_replicate_aux w.length w le_rfl
  have hw_eq : (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) =
      if s then (m : ℤ) else -(m : ℤ) :=
    (sum_writhe_eq_foldr w).trans hfold
  have hnatAbs : (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1).natAbs = m := by
    rw [hw_eq]
    cases s <;> simp
  have hmod : (if s then (m : ℤ) else -(m : ℤ)) % 2 = 1 := by
    rw [← hfold, foldr_writhe_mod_two]
    rcases hodd with ⟨r, hr⟩
    rw [hr]
    push_cast
    omega
  have hm_odd : m % 2 = 1 := by
    cases s <;> simp at hmod <;> omega
  by_cases hm1 : m = 1
  · left
    subst hm1
    have hstab : Relation.EqvGen MarkovMove ⟨1, [(0, s)]⟩ ⟨0, []⟩ :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (MarkovMove.stabilize 0 [] s))
    exact Relation.EqvGen.trans _ _ _ heqv hstab
  · right
    rw [hnatAbs]
    omega

def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 2 →
    ∀ w : Word n, n + 1 ≤ w.length →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      (n = 1 → Odd w.length ∧
        3 ≤ (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1).natAbs) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ w : Word n, n + 1 ≤ w.length →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_jones_unknot.main := by
  intro h1 h2 n w hknot hjones
  by_cases hlen : w.length ≤ n
  · exact unknot_of_length_le hknot hlen
  have hlen_ge : n + 1 ≤ w.length := by omega
  have hsurj : ∀ i : Fin n, ∃ c ∈ w, c.1 = i := every_generator_mem_of_closesToKnot hknot
  by_cases hn0 : n = 0
  · subst hn0
    cases w with
    | nil => exact Relation.EqvGen.refl _
    | cons c _ => exact Fin.elim0 c.1
  by_cases hn2 : n ≤ 2
  · by_cases hn1 : n = 1
    · subst hn1
      rcases unknot_one_or_three_le_writhe w hknot with hunknot | hw3
      · exact hunknot
      · exact h1 1 le_rfl (by omega) w hlen_ge hsurj
          (fun _ => ⟨odd_length_of_closesToKnot_one hknot, hw3⟩) hknot hjones
    · exact h1 n (by omega) hn2 w hlen_ge hsurj
        (fun h => absurd h hn1) hknot hjones
  · exact h2 n (by omega) w hlen_ge hsurj hknot hjones

end OMA.R_wpc_jones_unknot_R1
