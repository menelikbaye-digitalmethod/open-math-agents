import FormalConjectures.ErdosProblems.«902»

/-!
Szekeres's lower bound `f n ≥ (1/2) * n * 2^n` via Moon's in-neighborhood induction
and an explicit finite tournament with property `S_n`.
-/

open Erdos902 Finset

private noncomputable def dom {V : Type*} [Fintype V] (G : Digraph V) (A : Finset V) : Finset V := by
  classical exact univ.filter fun v => ∀ a ∈ A, G.Adj v a

private lemma many_lower (k m : ℕ) (hm : 0 < m) {V : Type} [Fintype V]
    (G : Digraph V) (hG : G.IsTournament)
    (h : ∀ A : Finset V, A.card ≤ k → m ≤ (dom G A).card) :
    2 ^ k * (m + 1) ≤ Fintype.card V + 1 := by
  classical
  induction k generalizing V with
  | zero => exact Nat.add_le_add_right (by simpa [dom] using h ∅ (by simp)) 1
  | succ k ih =>
    have hdeg (v : V) : 2 ^ k * (m + 1) ≤ (dom G {v}).card + 1 := by
      let S := dom G {v}
      let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let H : Digraph S := ⟨fun x y => G.Adj x.1 y.1⟩
      have ht : H.IsTournament :=
        ⟨fun x => hG.1 x.1, fun x y hne => hG.2 x.1 y.1 (fun he => hne (Subtype.ext he))⟩
      have hm' : ∀ A : Finset S, A.card ≤ k → m ≤ (dom H A).card := fun A hA => by
        have hd : (dom H A).map e = dom G (insert v (A.map e)) := by
          ext x; unfold dom
          simp only [mem_map, mem_filter, mem_univ, true_and, mem_insert, e, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨u, hu⟩, hdu, rfl⟩ a (rfl | ⟨a', ha', rfl⟩)
            · simpa [S, dom] using hu
            · exact hdu a' ha'
          · intro hx
            exact ⟨⟨x, by simpa [S, dom] using hx v (.inl rfl)⟩,
              fun y hy => hx y.1 (.inr ⟨y, hy, rfl⟩), rfl⟩
        rw [← card_map (f := e), hd]
        exact h _ ((card_insert_le ..).trans (by simpa using Nat.add_le_add_right hA 1))
      simpa [Fintype.card_coe, S] using ih H ht hm'
    set q := Fintype.card V
    have hpos : 0 < q := hm.trans_le (by simpa [dom] using h ∅ (by simp))
    let I (x y : V) : ℕ := if G.Adj x y then 1 else 0
    have hins (v : V) : ∑ x : V, I x v = (dom G {v}).card := by simp [I, dom]
    set tot := ∑ v : V, (dom G {v}).card
    have hsum : tot + tot + q = q * q := by
      have hpair (x y : V) : I x y + I y x + (if x = y then 1 else 0) = 1 := by
        by_cases he : x = y
        · subst he; simp [I, hG.1]
        · by_cases hxy : G.Adj x y
          · simp [I, he, hxy, (hG.2 x y he).mp hxy]
          · simp [I, he, hxy, (hG.2 y x (Ne.symm he)).mpr hxy]
      calc tot + tot + q = ∑ y : V, ∑ x : V, (I x y + I y x + (if x = y then 1 else 0)) := by
            simp only [sum_add_distrib, hins, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
              nsmul_eq_mul, mul_one]
            rw [sum_comm (f := fun y x => I y x)]; simp only [hins, tot, q, Nat.cast_id]
        _ = q * q := by simp [hpair, q]
    have hlow : q * (2 ^ k * (m + 1)) ≤ tot + q := by
      simpa [sum_add_distrib, nsmul_eq_mul, q, tot] using
        sum_le_sum fun v (_ : v ∈ univ) => hdeg v
    have h2 : q * (2 * (2 ^ k * (m + 1))) ≤ q * (q + 1) := by nlinarith
    have := Nat.le_of_mul_le_mul_left h2 hpos
    rw [pow_succ]; nlinarith

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_lower := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hex : {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}.Nonempty := by
    let M := n * (n + 1) + 1
    let V := Fin M × {S : Finset (Fin M) // S.card ≤ n}
    let idx := Fintype.equivFin V
    let sel (x y : V) : Prop := y.1 ∈ x.2.1 ∧ x.1 ∉ y.2.1
    let H : Digraph V := ⟨fun x y => sel x y ∨ (¬ sel y x ∧ idx x < idx y)⟩
    have hHt : H.IsTournament := ⟨fun x => by simp [H, sel], fun x y hne => by
      change (sel x y ∨ (¬ sel y x ∧ idx x < idx y)) ↔ ¬ (sel y x ∨ (¬ sel x y ∧ idx y < idx x))
      by_cases hxy : sel x y
      · simp [hxy, show ¬ sel y x from fun h => hxy.2 h.1]
      by_cases hyx : sel y x
      · simp [hxy, hyx]
      rcases lt_or_gt_of_ne (fun h => hne (idx.injective h)) with h | h <;>
        simp [hxy, hyx, h, not_lt_of_ge h.le]⟩
    have hHs : HasPropertyS H n := fun A hA => by
      have hU : (A.biUnion fun v => insert v.1 v.2.1).card ≤ n * (n + 1) :=
        (card_biUnion_le_card_mul A _ (n + 1) fun v _ =>
          (card_insert_le ..).trans (Nat.add_le_add_right v.2.2 1)).trans_eq (by rw [hA])
      obtain ⟨i, hi⟩ : ∃ i : Fin M, i ∉ A.biUnion fun v => insert v.1 v.2.1 := by
        by_contra! hall; rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at hU; dsimp [M] at hU; omega
      let x : V := (i, ⟨A.image Prod.fst, card_image_le.trans_eq hA⟩)
      have hd : ∀ y ∈ A, H.Adj x y := fun y hy =>
        .inl ⟨mem_image_of_mem Prod.fst hy, fun hiy => hi (mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem hiy⟩)⟩
      exact ⟨x, fun hx => hHt.1 x (hd x hx), hd⟩
    have hM : M ≤ Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun i : Fin M => ((i, ⟨∅, by simp⟩) : V)) fun _ _ he => congrArg Prod.fst he
    refine ⟨Fintype.card V, (by dsimp [M]; nlinarith : n ≤ M).trans hM,
      ⟨fun x y => H.Adj (idx.symm x) (idx.symm y)⟩,
      ⟨fun x => hHt.1 _, fun x y hne => hHt.2 _ _ fun h => hne (idx.symm.injective h)⟩,
      fun A hA => by
        obtain ⟨x, hx, hd⟩ := hHs (A.map idx.symm.toEmbedding) (by simpa using hA)
        refine ⟨idx x, fun hx' => hx (by simpa using mem_map_of_mem idx.symm.toEmbedding hx'), fun a ha => ?_⟩
        change H.Adj (idx.symm (idx x)) (idx.symm a)
        rw [Equiv.symm_apply_apply]; exact hd _ (mem_map_of_mem idx.symm.toEmbedding ha)⟩
  have hmem : Erdos902.f n ∈ {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n} :=
    Nat.sInf_mem hex
  obtain ⟨hm, G, ht, hS⟩ := hmem
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdom_le {A : Finset (Fin (Erdos902.f (k + 1)))} (hA : A.card ≤ k + 1) :
      ∃ v ∉ A, ∀ a ∈ A, G.Adj v a := by
    obtain ⟨B, hAB, _, hB⟩ := exists_subsuperset_card_eq (subset_univ A) hA (by simpa using hm)
    obtain ⟨v, hv, hd⟩ := hS B hB
    exact ⟨v, fun h => hv (hAB h), fun a ha => hd a (hAB ha)⟩
  have hmany : ∀ A : Finset (Fin (Erdos902.f (k + 1))), A.card ≤ k → k + 2 ≤ (dom G A).card := fun A hA => by
    by_contra! hsm
    obtain ⟨x, hx, hxd⟩ := hdom_le (show (dom G A).card ≤ k + 1 by omega)
    obtain ⟨y, _, hyd⟩ := hdom_le ((card_insert_le x A).trans (Nat.add_le_add_right hA 1))
    have hyA : y ∈ dom G A := by unfold dom; simp; exact fun z hz => hyd z (mem_insert_of_mem hz)
    exact ((ht.2 x y fun he => hx (he ▸ hyA)).mp (hxd y hyA)) (hyd x (mem_insert_self ..))
  have hb := many_lower k (k + 2) (by omega) G ht hmany
  rw [Fintype.card_fin] at hb
  have hpow : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by decide)
  have hnat : (k + 1) * 2 ^ (k + 1) ≤ 2 * Erdos902.f (k + 1) := by rw [pow_succ]; nlinarith
  have hreal : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) ≤ 2 * (Erdos902.f (k + 1) : ℝ) := by exact_mod_cast hnat
  linarith
