import OMAStatements.S_oeis_a259776

/-!
# Proof of OEIS A259776 Conjecture

For any `k > 0`, we prove that column `k` of `A(n, k)` (permutations of `Fin n` with
`1 <= |p(i) - i| <= k`) satisfies a constant-coefficient integer linear recurrence of order
`d = (2^k + C(2*k, k)) / 2` with nonzero trailing coefficient `c 0 = +- 1`:

1. **Symmetric `(U, V)` transfer matrix**: Scanning the banded bipartite graph on `L = Fin n`
   and `R = Fin n` (edges `(a, b)` with `1 <= |a - b| <= k`) simultaneously from `0` to `n - 1`,
   the unmatched vertices among the last `k` positions of `L` and `R` form a pair `(U, V)` of
   subsets of `Fin k` of equal cardinality `|U| = |V|`. There are `C(2*k, k)` such states, and
   `A(n, k) = (M^n) s0 s0` where `s0 = (empty, empty)`.
2. **Transpose-symmetry quotient**: Swapping `L` and `R` gives an involution `tau (U, V) = (V, U)`
   that commutes with `M` (`M (tau s) (tau t) = M s t`), fixes `s0`, and has `2^k` fixed points.
   Hence the orbit space `Orb k = State k / tau` has exact cardinality `(2^k + C(2*k, k)) / 2`,
   and the induced quotient matrix `Q` satisfies `(Q^n) [s0] [s0] = A(n, k)`.
3. **Unimodularity `det Q = +- 1`**: The maximal-cardinality transition `piState` (taking
   `none` whenever `k - 1` is absent, and `some (k - 1)` when present) is a `tau`-equivariant
   bijection on `State k`, hence induces a permutation `piOrb` of `Orb k`. Every other transition
   strictly decreases `|U|`. Consequently, the row-permuted matrix `R i j = Q (piOrb.symm i) j` is
   unit lower-triangular with respect to `wt o = |U|`, giving `det R = 1` and `det Q = +- 1 != 0`.
4. **Cayley-Hamilton**: The monic characteristic polynomial of `Q` over `ℤ` has degree
   `d = card (Orb k) = (2^k + C(2*k, k)) / 2` and constant term `(-1)^d * det Q = +- 1 != 0`.
   Evaluating `aeval Q Q.charpoly = 0` yields the desired linear recurrence for all `n >= 0`.
-/

namespace OMA.A259776Proof

open OMA.S_oeis_a259776

/-! ### Part 1: Transfer-matrix states and cardinality `C(2*k, k)` -/

private abbrev State (k : ℕ) :=
  { p : Finset (Fin k) × Finset (Fin k) // p.1.card = p.2.card }

private def s0 (k : ℕ) : State k := ⟨(∅, ∅), rfl⟩

private def tau {k : ℕ} (s : State k) : State k :=
  ⟨(s.1.2, s.1.1), s.2.symm⟩

private lemma tau_invol {k : ℕ} (s : State k) : tau (tau s) = s := by
  rcases s with ⟨⟨U, V⟩, h⟩; rfl

private lemma tau_s0 (k : ℕ) : tau (s0 k) = s0 k := rfl

private lemma card_state (k : ℕ) : Fintype.card (State k) = Nat.choose (2 * k) k := by
  -- Bijection with subsets of Fin (2*k) of cardinality k:
  -- (U, V) ↦ U in [0, k) and (univ \ V) in [k, 2k)
  let embL : Fin k ↪ Fin (2 * k) :=
    ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embR : Fin k ↪ Fin (2 * k) :=
    ⟨fun r => ⟨k + r.1, by omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hembL : ∀ r : Fin k, (embL r).1 = r.1 := fun _ => rfl
  have hembR : ∀ r : Fin k, (embR r).1 = k + r.1 := fun _ => rfl
  have hdisj : ∀ A B : Finset (Fin k), Disjoint (A.map embL) (B.map embR) := by
    intro A B
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, _, hb⟩
    have hval := congrArg Fin.val (ha.trans hb.symm)
    rw [hembL, hembR] at hval
    omega
  let toSub : State k → { S : Finset (Fin (2 * k)) // S.card = k } := fun s =>
    ⟨s.1.1.map embL ∪ (Finset.univ \ s.1.2).map embR, by
      rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hle : s.1.2.card ≤ k := by simpa using Finset.card_le_univ s.1.2
      have heq := s.2
      omega⟩
  let ofSub : { S : Finset (Fin (2 * k)) // S.card = k } → State k := fun S =>
    let U := Finset.univ.filter (fun r : Fin k => embL r ∈ S.1)
    let V := Finset.univ.filter (fun r : Fin k => embR r ∉ S.1)
    ⟨(U, V), by
      have hsplit : S.1 = U.map embL ∪ (Finset.univ \ V).map embR := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_filter, U, V, not_not]
        constructor
        · intro hx
          by_cases hlt : x.1 < k
          · left
            have hxeq : embL ⟨x.1, hlt⟩ = x := Fin.ext (hembL ⟨x.1, hlt⟩)
            exact ⟨⟨x.1, hlt⟩, hxeq.symm ▸ hx, hxeq⟩
          · right
            have hxeq : embR ⟨x.1 - k, by omega⟩ = x := Fin.ext (by rw [hembR]; dsimp only; omega)
            exact ⟨⟨x.1 - k, by omega⟩, hxeq.symm ▸ hx, hxeq⟩
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> exact hr
      have hcard := congrArg Finset.card hsplit
      rw [S.2, Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hcard
      have hle : V.card ≤ k := by simpa using Finset.card_le_univ V
      dsimp only; omega⟩
  have hequiv : State k ≃ { S : Finset (Fin (2 * k)) // S.card = k } :=
    { toFun := toSub
      invFun := ofSub
      left_inv := by
        rintro ⟨⟨U, V⟩, hUV⟩
        apply Subtype.ext; apply Prod.ext
        · ext r
          simp only [ofSub, toSub, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Finset.mem_sdiff]
          constructor
          · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
            · have : a = r := embL.injective h; rwa [← this]
            · exfalso; have hval := congrArg Fin.val h
              rw [hembR, hembL] at hval; omega
          · intro hr; left; exact ⟨r, hr, rfl⟩
        · ext r
          simp only [ofSub, toSub, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, not_or]
          constructor
          · rintro ⟨_, h2⟩
            by_contra hr
            exact h2 ⟨r, hr, rfl⟩
          · intro hr
            refine ⟨?_, ?_⟩
            · rintro ⟨a, _, h⟩
              have hval := congrArg Fin.val h
              rw [hembL, hembR] at hval; omega
            · rintro ⟨b, hb, h⟩
              have : b = r := embR.injective h; exact hb (this ▸ hr)
      right_inv := by
        rintro ⟨S, hS⟩
        apply Subtype.ext
        ext x
        simp only [toSub, ofSub, Finset.mem_union, Finset.mem_map, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_filter, not_not]
        constructor
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> exact hr
        · intro hx
          by_cases hlt : x.1 < k
          · left
            have hxeq : embL ⟨x.1, hlt⟩ = x := Fin.ext (hembL ⟨x.1, hlt⟩)
            exact ⟨⟨x.1, hlt⟩, hxeq.symm ▸ hx, hxeq⟩
          · right
            have hxeq : embR ⟨x.1 - k, by omega⟩ = x := Fin.ext (by rw [hembR]; dsimp only; omega)
            exact ⟨⟨x.1 - k, by omega⟩, hxeq.symm ▸ hx, hxeq⟩ }
  rw [Fintype.card_congr hequiv]
  have hpow : Fintype.card { S : Finset (Fin (2 * k)) // S.card = k } =
      (Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Part 2: Quotient by `tau` has exact cardinality `orderA005317 k` -/

private def tauSetoid (k : ℕ) : Setoid (State k) where
  r s t := s = t ∨ s = tau t
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro a b (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (tau_invol _).symm
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (tau_invol _) }

private abbrev Orb (k : ℕ) := Quotient (tauSetoid k)

private instance instDecidableTauRel (k : ℕ) (s t : State k) : Decidable ((tauSetoid k).r s t) := by
  change Decidable (s = t ∨ s = tau t)
  infer_instance

private lemma quot_eq_iff {k : ℕ} (s t : State k) :
    (Quotient.mk (tauSetoid k) s : Orb k) = Quotient.mk (tauSetoid k) t ↔
      s = t ∨ s = tau t :=
  Quotient.eq (r := tauSetoid k)

private lemma quot_tau {k : ℕ} (s : State k) :
    (Quotient.mk (tauSetoid k) (tau s) : Orb k) = Quotient.mk (tauSetoid k) s :=
  Quotient.sound (Or.inr rfl)

private lemma fiber_eq_pair {k : ℕ} (s : State k) :
    Finset.univ.filter (fun t : State k =>
      (Quotient.mk (tauSetoid k) t : Orb k) = Quotient.mk (tauSetoid k) s) = {s, tau s} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    quot_eq_iff]

private lemma card_orb (k : ℕ) : Fintype.card (Orb k) = orderA005317 k := by
  -- 2 * card(Orb) = card(State) + card(Fixed)
  let q : State k → Orb k := Quotient.mk (tauSetoid k)
  have hsum_fib : ∑ o : Orb k, (Finset.univ.filter (fun t : State k => q t = o)).card =
      Fintype.card (State k) := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) |>.symm
  have hfix_card : (Finset.univ.filter (fun s : State k => tau s = s)).card = 2 ^ k := by
    have hbij : (Finset.univ.filter (fun s : State k => tau s = s)).card =
        (Finset.univ : Finset (Finset (Fin k))).card := by
      apply Finset.card_bij (fun s _ => s.1.1)
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha2 : a.1.2 = a.1.1 := congrArg (fun x : State k => x.1.1) ha
        have hb2 : b.1.2 = b.1.1 := congrArg (fun x : State k => x.1.1) hb
        apply Subtype.ext; apply Prod.ext hab
        rw [ha2, hb2, hab]
      · intro U _
        exact ⟨⟨(U, U), rfl⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hfib_sum2 : ∑ o : Orb k,
      ((Finset.univ.filter (fun t : State k => q t = o)).card +
       (Finset.univ.filter (fun t : State k => q t = o ∧ tau t = t)).card) =
      2 * Fintype.card (Orb k) := by
    have heach : ∀ o : Orb k,
        (Finset.univ.filter (fun t : State k => q t = o)).card +
        (Finset.univ.filter (fun t : State k => q t = o ∧ tau t = t)).card = 2 := by
      intro o
      rcases Quotient.exists_rep o with ⟨s, rfl⟩
      have h1 : Finset.univ.filter (fun t : State k => q t = q s) = {s, tau s} := fiber_eq_pair s
      rw [h1]
      by_cases hfix : tau s = s
      · have hpair : ({s, tau s} : Finset (State k)) = {s} := by rw [hfix]; simp
        have h2 : Finset.univ.filter (fun t : State k => q t = q s ∧ tau t = t) = {s} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            q, quot_eq_iff, hfix, or_self]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hfix⟩⟩
        rw [hpair, h2]; simp
      · have h2 : Finset.univ.filter (fun t : State k => q t = q s ∧ tau t = t) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and, q, quot_eq_iff]
          rintro (rfl | rfl) ht
          · exact hfix ht
          · exact hfix ((tau_invol s).symm.trans ht).symm
        rw [Finset.card_pair (Ne.symm hfix), h2, Finset.card_empty]
    rw [Finset.sum_congr rfl (fun o _ => heach o), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have hsum_fix : ∑ o : Orb k, (Finset.univ.filter (fun t : State k => q t = o ∧ tau t = t)).card =
      (Finset.univ.filter (fun t : State k => tau t = t)).card := by
    have hrew : ∀ o : Orb k,
        Finset.univ.filter (fun t : State k => q t = o ∧ tau t = t) =
        (Finset.univ.filter (fun t : State k => tau t = t)).filter (fun t => q t = o) := by
      intro o; ext t; simp [and_comm]
    simp_rw [hrew]
    exact (Finset.card_eq_sum_card_fiberwise (f := q)
      (s := Finset.univ.filter (fun t : State k => tau t = t)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  rw [Finset.sum_add_distrib, hsum_fib, hsum_fix, hfix_card, card_state] at hfib_sum2
  unfold orderA005317
  omega

/-! ### Part 3: Transitions, transfer matrix `M`, and quotient matrix `Q` -/

private def ValidChoice (k : ℕ) (hk : 0 < k) (S : Finset (Fin k)) (c : Option (Fin k)) : Prop :=
  if (⟨k - 1, by omega⟩ : Fin k) ∈ S then c = some ⟨k - 1, by omega⟩
  else c = none ∨ ∃ r ∈ S, c = some r

private instance instDecidableValidChoice (k : ℕ) (hk : 0 < k) (S : Finset (Fin k))
    (c : Option (Fin k)) : Decidable (ValidChoice k hk S c) := by
  unfold ValidChoice; infer_instance

private def eraseOpt {k : ℕ} (S : Finset (Fin k)) : Option (Fin k) → Finset (Fin k)
  | none => S
  | some r => S.erase r

private def shiftSet (k : ℕ) (S : Finset (Fin k)) (c : Option (Fin k)) (addZero : Bool) :
    Finset (Fin k) :=
  Finset.univ.filter (fun q : Fin k =>
    if h : q.1 = 0 then addZero = true else (⟨q.1 - 1, by omega⟩ : Fin k) ∈ eraseOpt S c)

private lemma mem_shiftSet {k : ℕ} (S : Finset (Fin k)) (c : Option (Fin k)) (addZero : Bool)
    (q : Fin k) :
    q ∈ shiftSet k S c addZero ↔
      if h : q.1 = 0 then addZero = true else (⟨q.1 - 1, by omega⟩ : Fin k) ∈ eraseOpt S c := by
  simp [shiftSet]

private lemma card_shiftSet {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) (c : Option (Fin k))
    (hc : ValidChoice k hk S c) (addZero : Bool) :
    (shiftSet k S c addZero).card =
      (eraseOpt S c).card + (if addZero = true then 1 else 0) := by
  let z0 : Fin k := ⟨0, hk⟩
  have hmax_not : (⟨k - 1, by omega⟩ : Fin k) ∉ eraseOpt S c := by
    unfold ValidChoice at hc
    split_ifs at hc with hmem
    · rw [hc]; simp [eraseOpt]
    · cases c with
      | none => exact hmem
      | some r => simp [eraseOpt, hmem]
  have hsplit : shiftSet k S c addZero =
      (shiftSet k S c addZero).filter (fun q => q.1 = 0) ∪
      (shiftSet k S c addZero).filter (fun q => q.1 ≠ 0) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((shiftSet k S c addZero).filter (fun q => q.1 = 0))
      ((shiftSet k S c addZero).filter (fun q => q.1 ≠ 0)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hc0 : ((shiftSet k S c addZero).filter (fun q => q.1 = 0)).card =
      if addZero = true then 1 else 0 := by
    split_ifs with hadd
    · have hsing : (shiftSet k S c addZero).filter (fun q => q.1 = 0) = {z0} := by
        ext q
        simp only [Finset.mem_filter, mem_shiftSet, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hq0⟩; exact Fin.ext hq0
        · rintro rfl; simp [z0, hadd]
      rw [hsing, Finset.card_singleton]
    · have hemp : (shiftSet k S c addZero).filter (fun q => q.1 = 0) = ∅ := by
        ext q
        simp only [Finset.mem_filter, mem_shiftSet, Finset.notMem_empty, iff_false, not_and]
        intro h hq0
        rw [dif_pos hq0] at h
        exact hadd h
      rw [hemp, Finset.card_empty]
  have hc1 : ((shiftSet k S c addZero).filter (fun q => q.1 ≠ 0)).card = (eraseOpt S c).card := by
    apply Finset.card_bij (fun q hq => ⟨q.1 - 1, by omega⟩)
    · intro q hq
      simp only [Finset.mem_filter, mem_shiftSet] at hq
      rw [dif_neg hq.2] at hq
      exact hq.1
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      have hval := congrArg Fin.val hab; dsimp only at hval
      exact Fin.ext (by omega)
    · intro r hr
      have hr_lt : r.1 < k - 1 := by
        have hlt := r.2
        have hne : r ≠ ⟨k - 1, by omega⟩ := fun h => hmax_not (h ▸ hr)
        have : r.1 ≠ k - 1 := fun h => hne (Fin.ext h)
        omega
      refine ⟨⟨r.1 + 1, by omega⟩, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, mem_shiftSet, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dite_false, Nat.add_sub_cancel]
      exact ⟨by convert hr, Nat.succ_ne_zero _⟩
  rw [hc0, hc1, add_comm]

private lemma card_eraseOpt {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) (c : Option (Fin k))
    (hc : ValidChoice k hk S c) :
    (eraseOpt S c).card + (if c.isSome then 1 else 0) = S.card := by
  unfold ValidChoice at hc
  split_ifs at hc with hmem
  · subst hc
    simp only [eraseOpt, Option.isSome_some, ↓reduceIte]
    exact Finset.card_erase_add_one hmem
  · rcases hc with rfl | ⟨r, hr, rfl⟩
    · simp [eraseOpt]
    · simp only [eraseOpt, Option.isSome_some, ↓reduceIte]
      exact Finset.card_erase_add_one hr

private def nextState (k : ℕ) (hk : 0 < k) (s : State k) (uc vc : Option (Fin k))
    (huc : ValidChoice k hk s.1.1 uc) (hvc : ValidChoice k hk s.1.2 vc) : State k :=
  ⟨(shiftSet k s.1.1 uc vc.isNone, shiftSet k s.1.2 vc uc.isNone), by
    rw [card_shiftSet hk s.1.1 uc huc vc.isNone, card_shiftSet hk s.1.2 vc hvc uc.isNone]
    have hu := card_eraseOpt hk s.1.1 uc huc
    have hv := card_eraseOpt hk s.1.2 vc hvc
    have hUV := s.2
    cases uc <;> cases vc <;> simp at hu hv ⊢ <;> omega⟩

private def Mmat (k : ℕ) (hk : 0 < k) : Matrix (State k) (State k) ℤ :=
  fun s1 s2 =>
    ((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun p =>
      ∃ (huc : ValidChoice k hk s1.1.1 p.1) (hvc : ValidChoice k hk s1.1.2 p.2),
        nextState k hk s1 p.1 p.2 huc hvc = s2)).card

private lemma Mmat_tau {k : ℕ} (hk : 0 < k) (s1 s2 : State k) :
    Mmat k hk (tau s1) (tau s2) = Mmat k hk s1 s2 := by
  unfold Mmat
  congr 1
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro ⟨uc, vc⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨huc, hvc, hEq⟩
    refine ⟨hvc, huc, ?_⟩
    have h1 := congrArg (fun x : State k => x.1.1) hEq
    have h2 := congrArg (fun x : State k => x.1.2) hEq
    apply Subtype.ext; apply Prod.ext
    · exact h2
    · exact h1
  · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨vc, uc⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hvc, huc, hEq⟩
    refine ⟨(uc, vc), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨huc, hvc, ?_⟩
    have h1 := congrArg (fun x : State k => x.1.1) hEq
    have h2 := congrArg (fun x : State k => x.1.2) hEq
    apply Subtype.ext; apply Prod.ext
    · exact h2
    · exact h1

private def Qmat (k : ℕ) (hk : 0 < k) : Matrix (Orb k) (Orb k) ℤ :=
  fun o1 o2 =>
    Quotient.liftOn o1 (fun s1 =>
      ∑ s2 ∈ Finset.univ.filter (fun t : State k =>
        (Quotient.mk (tauSetoid k) t : Orb k) = o2), Mmat k hk s1 s2)
      (by
        intro a b hab
        rcases hab with rfl | rfl
        · rfl
        · apply Finset.sum_bij (fun s2 _ => tau s2)
          · intro s2 hs2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs2 ⊢
            rw [quot_tau, hs2]
          · intro x _ y _ hxy
            rw [← tau_invol x, ← tau_invol y, hxy]
          · intro s2 hs2
            refine ⟨tau s2, ?_, tau_invol s2⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs2 ⊢
            rw [quot_tau, hs2]
          · intro s2 _
            simpa [tau_invol] using Mmat_tau hk b (tau s2))

private lemma Qmat_mk {k : ℕ} (hk : 0 < k) (s1 : State k) (o2 : Orb k) :
    Qmat k hk (Quotient.mk (tauSetoid k) s1) o2 =
      ∑ s2 ∈ Finset.univ.filter (fun t : State k =>
        (Quotient.mk (tauSetoid k) t : Orb k) = o2), Mmat k hk s1 s2 := rfl

private lemma Qmat_pow_eq_sum {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∀ (s1 : State k) (o2 : Orb k),
      (Qmat k hk ^ n) (Quotient.mk (tauSetoid k) s1) o2 =
        ∑ s2 ∈ Finset.univ.filter (fun t : State k =>
          (Quotient.mk (tauSetoid k) t : Orb k) = o2), (Mmat k hk ^ n) s1 s2 := by
  induction n with
  | zero =>
    intro s1 o2
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : (Quotient.mk (tauSetoid k) s1 : Orb k) = o2
    · rw [if_pos h]
      rw [Finset.sum_eq_single s1]
      · simp
      · intro s2 _ hne; exact if_neg (Ne.symm hne)
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro s2 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs2
      have hne : s1 ≠ s2 := fun heq => h (heq ▸ hs2)
      exact if_neg hne
  | succ n ih =>
    intro s1 o2
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    -- Group middle sum over State k by fibers of Quotient.mk
    have hgroup : ∀ s2 : State k,
        (Mmat k hk ^ n * Mmat k hk) s1 s2 =
          ∑ o : Orb k, ∑ t ∈ Finset.univ.filter (fun t : State k =>
            (Quotient.mk (tauSetoid k) t : Orb k) = o), (Mmat k hk ^ n) s1 t * Mmat k hk t s2 := by
      intro s2
      rw [Matrix.mul_apply]
      exact (Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (tauSetoid k))
        (fun _ _ => Finset.mem_univ _) _).symm
    have hRHS :
        ∑ s2 ∈ Finset.univ.filter (fun t : State k =>
          (Quotient.mk (tauSetoid k) t : Orb k) = o2), (Mmat k hk ^ n * Mmat k hk) s1 s2 =
        ∑ o : Orb k, ∑ t ∈ Finset.univ.filter (fun t : State k =>
          (Quotient.mk (tauSetoid k) t : Orb k) = o),
            (Mmat k hk ^ n) s1 t *
              (∑ s2 ∈ Finset.univ.filter (fun u : State k =>
                (Quotient.mk (tauSetoid k) u : Orb k) = o2), Mmat k hk t s2) := by
      simp_rw [hgroup]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro o _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]
    rw [hRHS]
    apply Finset.sum_congr rfl
    intro o _
    rw [ih s1 o, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [← ht, Qmat_mk]

private lemma Qmat_pow_s0 {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (Qmat k hk ^ n) (Quotient.mk (tauSetoid k) (s0 k)) (Quotient.mk (tauSetoid k) (s0 k)) =
      (Mmat k hk ^ n) (s0 k) (s0 k) := by
  rw [Qmat_pow_eq_sum hk n (s0 k) (Quotient.mk (tauSetoid k) (s0 k))]
  rw [fiber_eq_pair (s0 k), tau_s0]
  simp

/-! ### Part 4: Unimodularity `det (Qmat k hk) != 0` -/

private def piState (k : ℕ) (hk : 0 < k) (s : State k) : State k :=
  let uc : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.1 then some ⟨k - 1, by omega⟩ else none
  let vc : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.2 then some ⟨k - 1, by omega⟩ else none
  nextState k hk s uc vc
    (by unfold ValidChoice; dsimp only [uc]; split_ifs with h <;> simp)
    (by unfold ValidChoice; dsimp only [vc]; split_ifs with h <;> simp)

private def piStateInv (k : ℕ) (hk : 0 < k) (s : State k) : State k :=
  let z0 : Fin k := ⟨0, hk⟩
  let U : Finset (Fin k) := Finset.univ.filter (fun r : Fin k =>
    if h : r.1 = k - 1 then z0 ∉ s.1.2 else (⟨r.1 + 1, by omega⟩ : Fin k) ∈ s.1.1)
  let V : Finset (Fin k) := Finset.univ.filter (fun r : Fin k =>
    if h : r.1 = k - 1 then z0 ∉ s.1.1 else (⟨r.1 + 1, by omega⟩ : Fin k) ∈ s.1.2)
  ⟨(U, V), by
    have hU : U.card = (s.1.1.erase z0).card + (if z0 ∉ s.1.2 then 1 else 0) := by
      let kl : Fin k := ⟨k - 1, by omega⟩
      have hsp : U = U.filter (fun r => r.1 = k - 1) ∪ U.filter (fun r => r.1 ≠ k - 1) := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdj : Disjoint (U.filter (fun r => r.1 = k - 1)) (U.filter (fun r => r.1 ≠ k - 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hsp, Finset.card_union_of_disjoint hdj]
      have h1 : (U.filter (fun r => r.1 = k - 1)).card = if z0 ∉ s.1.2 then 1 else 0 := by
        by_cases h0 : z0 ∈ s.1.2
        · rw [if_neg (not_not.mpr h0)]
          have he : U.filter (fun r => r.1 = k - 1) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, U]
            intro h hr; rw [dif_pos hr] at h; exact h h0
          rw [he, Finset.card_empty]
        · rw [if_pos h0]
          have hs : U.filter (fun r => r.1 = k - 1) = {kl} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, U]
            constructor
            · rintro ⟨_, hr⟩; exact Fin.ext hr
            · rintro rfl; simp [kl, h0]
          rw [hs, Finset.card_singleton]
      have h2 : (U.filter (fun r => r.1 ≠ k - 1)).card = (s.1.1.erase z0).card := by
        apply Finset.card_bij (fun r hr => ⟨r.1 + 1, by
          simp only [Finset.mem_filter] at hr; omega⟩)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hr
          rw [dif_neg hr.2] at hr
          exact Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; simp [z0] at this, hr.1⟩
        · intro a _ b _ hab
          have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)
        · intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hne, hqm⟩
          have hq0 : q.1 ≠ 0 := fun h => hne (Fin.ext h)
          refine ⟨⟨q.1 - 1, by omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
          refine ⟨?_, by omega⟩
          rw [dif_neg (by omega)]
          have : (⟨q.1 - 1 + 1, by omega⟩ : Fin k) = q := Fin.ext (by dsimp only; omega)
          rwa [this]
      rw [h1, h2, add_comm]
    have hV : V.card = (s.1.2.erase z0).card + (if z0 ∉ s.1.1 then 1 else 0) := by
      let kl : Fin k := ⟨k - 1, by omega⟩
      have hsp : V = V.filter (fun r => r.1 = k - 1) ∪ V.filter (fun r => r.1 ≠ k - 1) := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdj : Disjoint (V.filter (fun r => r.1 = k - 1)) (V.filter (fun r => r.1 ≠ k - 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hsp, Finset.card_union_of_disjoint hdj]
      have h1 : (V.filter (fun r => r.1 = k - 1)).card = if z0 ∉ s.1.1 then 1 else 0 := by
        by_cases h0 : z0 ∈ s.1.1
        · rw [if_neg (not_not.mpr h0)]
          have he : V.filter (fun r => r.1 = k - 1) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, V]
            intro h hr; rw [dif_pos hr] at h; exact h h0
          rw [he, Finset.card_empty]
        · rw [if_pos h0]
          have hs : V.filter (fun r => r.1 = k - 1) = {kl} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, V]
            constructor
            · rintro ⟨_, hr⟩; exact Fin.ext hr
            · rintro rfl; simp [kl, h0]
          rw [hs, Finset.card_singleton]
      have h2 : (V.filter (fun r => r.1 ≠ k - 1)).card = (s.1.2.erase z0).card := by
        apply Finset.card_bij (fun r hr => ⟨r.1 + 1, by
          simp only [Finset.mem_filter] at hr; omega⟩)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hr
          rw [dif_neg hr.2] at hr
          exact Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; simp [z0] at this, hr.1⟩
        · intro a _ b _ hab
          have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)
        · intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hne, hqm⟩
          have hq0 : q.1 ≠ 0 := fun h => hne (Fin.ext h)
          refine ⟨⟨q.1 - 1, by omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, V]
          refine ⟨?_, by omega⟩
          rw [dif_neg (by omega)]
          have : (⟨q.1 - 1 + 1, by omega⟩ : Fin k) = q := Fin.ext (by dsimp only; omega)
          rwa [this]
      rw [h1, h2, add_comm]
    rw [hU, hV]
    have hUV := s.2
    by_cases h1 : z0 ∈ s.1.1 <;> by_cases h2 : z0 ∈ s.1.2
    · have e1 := Finset.card_erase_add_one h1
      have e2 := Finset.card_erase_add_one h2
      simp [h1, h2]; omega
    · have e1 := Finset.card_erase_add_one h1
      rw [Finset.erase_eq_of_notMem h2]
      simp [h1, h2]; omega
    · have e2 := Finset.card_erase_add_one h2
      rw [Finset.erase_eq_of_notMem h1]
      simp [h1, h2]; omega
    · rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
      simp [h1, h2]; omega⟩

private lemma piState_left_inv {k : ℕ} (hk : 0 < k) (s : State k) :
    piStateInv k hk (piState k hk s) = s := by
  apply Subtype.ext; apply Prod.ext
  · ext r
    simp only [piStateInv, piState, nextState, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_shiftSet]
    by_cases hr : r.1 = k - 1
    · rw [dif_pos hr]
      have hreq : r = ⟨k - 1, by omega⟩ := Fin.ext hr
      rw [hreq]
      split_ifs <;> simp_all
    · rw [dif_neg hr]
      have hne0 : r.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dif_neg hne0]
      have hreq : (⟨r.1 + 1 - 1, by omega⟩ : Fin k) = r := Fin.ext (by simp)
      rw [hreq]
      split_ifs with hmem
      · simp only [eraseOpt, Finset.mem_erase, and_iff_right_iff_imp]
        intro _; intro heq; exact hr (congrArg Fin.val heq)
      · simp [eraseOpt]
  · ext r
    simp only [piStateInv, piState, nextState, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_shiftSet]
    by_cases hr : r.1 = k - 1
    · rw [dif_pos hr]
      have hreq : r = ⟨k - 1, by omega⟩ := Fin.ext hr
      rw [hreq]
      split_ifs <;> simp_all
    · rw [dif_neg hr]
      have hne0 : r.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dif_neg hne0]
      have hreq : (⟨r.1 + 1 - 1, by omega⟩ : Fin k) = r := Fin.ext (by simp)
      rw [hreq]
      split_ifs with hmem
      · simp only [eraseOpt, Finset.mem_erase, and_iff_right_iff_imp]
        intro _; intro heq; exact hr (congrArg Fin.val heq)
      · simp [eraseOpt]

private lemma piState_right_inv {k : ℕ} (hk : 0 < k) (s : State k) :
    piState k hk (piStateInv k hk s) = s := by
  apply Subtype.ext; apply Prod.ext
  · ext q
    simp only [piState, piStateInv, nextState, mem_shiftSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hq : q.1 = 0
    · rw [dif_pos hq]
      have hqeq : q = ⟨0, hk⟩ := Fin.ext hq
      rw [hqeq]
      simp only [↓reduceDIte]
      split_ifs <;> simp_all
    · rw [dif_neg hq]
      have hne : q.1 - 1 ≠ k - 1 := by omega
      have hqeq : (⟨q.1 - 1 + 1, by omega⟩ : Fin k) = q := Fin.ext (by dsimp only; omega)
      have hqne_fin : (⟨q.1 - 1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun heq =>
        hne (congrArg Fin.val heq)
      by_cases h0 : (⟨0, hk⟩ : Fin k) ∈ s.1.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, h0, not_true_eq_false,
          ↓reduceIte, eraseOpt, dif_neg hne, hqeq]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, h0, not_false_eq_true,
          ↓reduceIte, eraseOpt, Finset.mem_erase, hqne_fin, ne_eq, not_false_eq_true, dif_neg hne, hqeq]
  · ext q
    simp only [piState, piStateInv, nextState, mem_shiftSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hq : q.1 = 0
    · rw [dif_pos hq]
      have hqeq : q = ⟨0, hk⟩ := Fin.ext hq
      rw [hqeq]
      simp only [↓reduceDIte]
      split_ifs <;> simp_all
    · rw [dif_neg hq]
      have hne : q.1 - 1 ≠ k - 1 := by omega
      have hqeq : (⟨q.1 - 1 + 1, by omega⟩ : Fin k) = q := Fin.ext (by dsimp only; omega)
      have hqne_fin : (⟨q.1 - 1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun heq =>
        hne (congrArg Fin.val heq)
      by_cases h0 : (⟨0, hk⟩ : Fin k) ∈ s.1.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, h0, not_true_eq_false,
          ↓reduceIte, eraseOpt, dif_neg hne, hqeq]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, h0, not_false_eq_true,
          ↓reduceIte, eraseOpt, Finset.mem_erase, hqne_fin, ne_eq, not_false_eq_true, dif_neg hne, hqeq]

private lemma piState_tau {k : ℕ} (hk : 0 < k) (s : State k) :
    piState k hk (tau s) = tau (piState k hk s) := by
  apply Subtype.ext; apply Prod.ext <;> rfl

private lemma piStateInv_tau {k : ℕ} (hk : 0 < k) (s : State k) :
    piStateInv k hk (tau s) = tau (piStateInv k hk s) := by
  apply Subtype.ext; apply Prod.ext <;> rfl

private def piOrb (k : ℕ) (hk : 0 < k) : Equiv.Perm (Orb k) where
  toFun := Quotient.lift (fun s => Quotient.mk (tauSetoid k) (piState k hk s)) (by
    rintro a b (rfl | rfl)
    · rfl
    · rw [piState_tau, quot_tau])
  invFun := Quotient.lift (fun s => Quotient.mk (tauSetoid k) (piStateInv k hk s)) (by
    rintro a b (rfl | rfl)
    · rfl
    · rw [piStateInv_tau, quot_tau])
  left_inv := fun o => Quotient.inductionOn o (fun s => by
    change Quotient.mk (tauSetoid k) (piStateInv k hk (piState k hk s)) = _
    rw [piState_left_inv])
  right_inv := fun o => Quotient.inductionOn o (fun s => by
    change Quotient.mk (tauSetoid k) (piState k hk (piStateInv k hk s)) = _
    rw [piState_right_inv])

private def wt {k : ℕ} : Orb k → ℕ :=
  Quotient.lift (fun s : State k => s.1.1.card) (by
    rintro a b (rfl | rfl)
    · rfl
    · exact b.2.symm)

/-- Every transition from `s` has cardinality `<= (piState s).1.1.card`, with equality iff it is
the unique `piState` transition! -/
private lemma nextState_card_le_piState {k : ℕ} (hk : 0 < k) (s : State k)
    (uc vc : Option (Fin k))
    (huc : ValidChoice k hk s.1.1 uc) (hvc : ValidChoice k hk s.1.2 vc) :
    (nextState k hk s uc vc huc hvc).1.1.card ≤ (piState k hk s).1.1.card ∧
    ((nextState k hk s uc vc huc hvc).1.1.card = (piState k hk s).1.1.card ↔
      uc = (if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.1 then some ⟨k - 1, by omega⟩ else none) ∧
      vc = (if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.2 then some ⟨k - 1, by omega⟩ else none)) := by
  let uc0 : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.1 then some ⟨k - 1, by omega⟩ else none
  let vc0 : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.2 then some ⟨k - 1, by omega⟩ else none
  have huc0 : ValidChoice k hk s.1.1 uc0 := by unfold ValidChoice; dsimp only [uc0]; split_ifs <;> simp
  have hvc0 : ValidChoice k hk s.1.2 vc0 := by unfold ValidChoice; dsimp only [vc0]; split_ifs <;> simp
  have hc_lhs : (nextState k hk s uc vc huc hvc).1.1.card =
      (eraseOpt s.1.1 uc).card + (if vc.isNone = true then 1 else 0) :=
    card_shiftSet hk s.1.1 uc huc vc.isNone
  have hc_rhs : (piState k hk s).1.1.card =
      (eraseOpt s.1.1 uc0).card + (if vc0.isNone = true then 1 else 0) :=
    card_shiftSet hk s.1.1 uc0 huc0 vc0.isNone
  have hu_le : (eraseOpt s.1.1 uc).card ≤ (eraseOpt s.1.1 uc0).card ∧
      ((eraseOpt s.1.1 uc).card = (eraseOpt s.1.1 uc0).card ↔ uc = uc0) := by
    have he1 := card_eraseOpt hk s.1.1 uc huc
    have he0 := card_eraseOpt hk s.1.1 uc0 huc0
    unfold ValidChoice at huc
    by_cases hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.1
    · simp only [uc0, if_pos hmem] at huc he0 ⊢
      subst huc; simp
    · simp only [uc0, if_neg hmem] at huc he0 ⊢
      rcases huc with rfl | ⟨r, hr, rfl⟩
      · simp
      · simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          add_zero] at he1 he0
        have hpos : 0 < s.1.1.card := Finset.card_pos.mpr ⟨r, hr⟩
        exact ⟨by omega, by simp; omega⟩
  have hv_le : (if vc.isNone = true then 1 else 0) ≤ (if vc0.isNone = true then 1 else 0) ∧
      ((if vc.isNone = true then 1 else 0) = (if vc0.isNone = true then 1 else 0) ↔ vc = vc0) := by
    unfold ValidChoice at hvc
    by_cases hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ s.1.2
    · simp only [vc0, if_pos hmem] at hvc ⊢
      subst hvc; simp
    · simp only [vc0, if_neg hmem] at hvc ⊢
      rcases hvc with rfl | ⟨r, _, rfl⟩ <;> simp
  rw [hc_lhs, hc_rhs]
  constructor
  · omega
  · constructor
    · intro heq
      have h1 : (eraseOpt s.1.1 uc).card = (eraseOpt s.1.1 uc0).card := by omega
      have h2 : (if vc.isNone = true then 1 else 0) = (if vc0.isNone = true then 1 else 0) := by omega
      exact ⟨hu_le.2.mp h1, hv_le.2.mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [hu_le.2.mpr h1, hv_le.2.mpr h2]

private lemma det_Qmat_ne_zero {k : ℕ} (hk : 0 < k) : (Qmat k hk).det ≠ 0 := by
  -- Define R o1 o2 = Qmat ((piOrb k hk).symm o1) o2
  let R : Matrix (Orb k) (Orb k) ℤ := fun o1 o2 => Qmat k hk ((piOrb k hk).symm o1) o2
  have hR_tri : ∀ o1 o2 : Orb k, wt o1 < wt o2 → R o1 o2 = 0 := by
    intro o1 o2 hlt
    rcases Quotient.exists_rep o1 with ⟨s, rfl⟩
    rcases Quotient.exists_rep o2 with ⟨t, rfl⟩
    change Qmat k hk (Quotient.mk (tauSetoid k) (piStateInv k hk s)) (Quotient.mk (tauSetoid k) t) = 0
    rw [Qmat_mk]
    apply Finset.sum_eq_zero
    intro s2 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, quot_eq_iff] at hs2
    unfold Mmat
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨uc, vc⟩ _ ⟨huc, hvc, heq⟩
    have hle := (nextState_card_le_piState hk (piStateInv k hk s) uc vc huc hvc).1
    rw [piState_right_inv, heq] at hle
    have hs2_card : s2.1.1.card = t.1.1.card := by
      rcases hs2 with rfl | rfl
      · rfl
      · exact t.2.symm
    change s.1.1.card < t.1.1.card at hlt
    omega
  have hR_diag : ∀ o1 o2 : Orb k, wt o1 = wt o2 → R o1 o2 = if o1 = o2 then 1 else 0 := by
    intro o1 o2 heq_wt
    rcases Quotient.exists_rep o1 with ⟨s, rfl⟩
    rcases Quotient.exists_rep o2 with ⟨t, rfl⟩
    change Qmat k hk (Quotient.mk (tauSetoid k) (piStateInv k hk s)) (Quotient.mk (tauSetoid k) t) =
      if (Quotient.mk (tauSetoid k) s : Orb k) = Quotient.mk (tauSetoid k) t then 1 else 0
    rw [Qmat_mk]
    let s1 := piStateInv k hk s
    have hpi : piState k hk s1 = s := piState_right_inv hk s
    have hM_val : ∀ s2 : State k, s2.1.1.card = s.1.1.card →
        Mmat k hk s1 s2 = if s2 = s then 1 else 0 := by
      intro s2 hs2c
      unfold Mmat
      let uc0 : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s1.1.1 then some ⟨k - 1, by omega⟩ else none
      let vc0 : Option (Fin k) := if (⟨k - 1, by omega⟩ : Fin k) ∈ s1.1.2 then some ⟨k - 1, by omega⟩ else none
      split_ifs with hs2
      · rw [hs2]
        have hsing : Finset.univ.filter (fun p : Option (Fin k) × Option (Fin k) =>
            ∃ (huc : ValidChoice k hk s1.1.1 p.1) (hvc : ValidChoice k hk s1.1.2 p.2),
              nextState k hk s1 p.1 p.2 huc hvc = s) = {(uc0, vc0)} := by
          ext ⟨uc, vc⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨huc, hvc, hEq⟩
            have hc : (nextState k hk s1 uc vc huc hvc).1.1.card = (piState k hk s1).1.1.card := by
              rw [hEq, hpi]
            exact (nextState_card_le_piState hk s1 uc vc huc hvc).2.mp hc
          · rintro ⟨rfl, rfl⟩
            exact ⟨by unfold ValidChoice; dsimp only [uc0]; split_ifs <;> simp,
                   by unfold ValidChoice; dsimp only [vc0]; split_ifs <;> simp, hpi⟩
        rw [hsing, Finset.card_singleton]; rfl
      · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨uc, vc⟩ _ ⟨huc, hvc, hEq⟩
        have hc : (nextState k hk s1 uc vc huc hvc).1.1.card = (piState k hk s1).1.1.card := by
          rw [hEq, hpi, hs2c]
        rcases (nextState_card_le_piState hk s1 uc vc huc hvc).2.mp hc with ⟨h1, h2⟩
        subst h1; subst h2
        exact hs2 (hEq.symm.trans hpi)
    change s.1.1.card = t.1.1.card at heq_wt
    have hsum_eq :
        ∑ s2 ∈ Finset.univ.filter (fun u : State k =>
          (Quotient.mk (tauSetoid k) u : Orb k) = Quotient.mk (tauSetoid k) t), Mmat k hk s1 s2 =
        ∑ s2 ∈ Finset.univ.filter (fun u : State k =>
          (Quotient.mk (tauSetoid k) u : Orb k) = Quotient.mk (tauSetoid k) t),
            if s2 = s then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro s2 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, quot_eq_iff] at hs2
      have hc : s2.1.1.card = s.1.1.card := by
        rcases hs2 with rfl | rfl
        · exact heq_wt.symm
        · exact t.2.symm.trans heq_wt.symm
      exact hM_val s2 hc
    rw [hsum_eq, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Now prove R.det = 1 directly from Matrix.det_apply!
  have hR_det : R.det = 1 := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Orb k))]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      apply Finset.prod_eq_one
      intro o _
      rw [hR_diag o o rfl, if_pos rfl]
    · intro σ _ hσ
      suffices hzero : ∏ i : Orb k, R (σ i) i = 0 by simp [hzero]
      by_contra hne
      have hall : ∀ i : Orb k, R (σ i) i ≠ 0 := by
        intro i hi; exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hle : ∀ i : Orb k, wt i ≤ wt (σ i) := by
        intro i
        by_contra hlt
        push Not at hlt
        exact hall i (hR_tri (σ i) i hlt)
      have hsum_eq : ∑ i : Orb k, wt (σ i) = ∑ i : Orb k, wt i :=
        Equiv.sum_comp σ wt
      have heq_wt : ∀ i : Orb k, wt (σ i) = wt i := by
        intro i
        have := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
          (f := fun j => wt j) (g := fun j => wt (σ j)) (fun j _ => hle j)
        exact (this.mp hsum_eq.symm i (Finset.mem_univ i)).symm
      have hσ1 : σ = 1 := by
        ext i
        have hdi := hR_diag (σ i) i (heq_wt i)
        by_contra hne_i
        simp only [Equiv.Perm.coe_one, id_eq] at hne_i
        rw [if_neg hne_i] at hdi
        exact hall i hdi
      exact hσ hσ1
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Relate (Qmat k hk).det to R.det via multiplying permutation on the left by (piOrb k hk).symm
  have hQ_det : (Qmat k hk).det = ((Equiv.Perm.sign (piOrb k hk).symm : ℤ)) * R.det := by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    apply (Equiv.sum_comp (Equiv.mulLeft (piOrb k hk).symm)
      (fun σ : Equiv.Perm (Orb k) => (Equiv.Perm.sign σ : ℤ) • ∏ i : Orb k, Qmat k hk (σ i) i)).symm.trans
    apply Finset.sum_congr rfl
    intro σ _
    have hmul : (Equiv.mulLeft (piOrb k hk).symm) σ = (piOrb k hk).symm * σ := rfl
    rw [hmul, map_mul, Units.val_mul]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_id]
    change (((Equiv.Perm.sign (piOrb k hk).symm : ℤ) * (Equiv.Perm.sign σ : ℤ)) *
        ∏ i : Orb k, Qmat k hk ((piOrb k hk).symm (σ i)) i) =
      (Equiv.Perm.sign (piOrb k hk).symm : ℤ) * ((Equiv.Perm.sign σ : ℤ) * ∏ i : Orb k, R (σ i) i)
    ring
  rw [hQ_det, hR_det, mul_one]
  exact Units.ne_zero _

/-! ### Part 5: Partial matchings and `(Mmat k hk ^ n) (s0 k) (s0 k) = dispPermCount n k` -/

private def IsPartialMatching (k m : ℕ) (E : Finset (Fin m × Fin m)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2 ∧ Int.natAbs ((e.1.1 : ℤ) - (e.2.1 : ℤ)) ≤ k) ∧
  (∀ e1 ∈ E, ∀ e2 ∈ E, e1.1 = e2.1 → e1 = e2) ∧
  (∀ e1 ∈ E, ∀ e2 ∈ E, e1.2 = e2.2 → e1 = e2) ∧
  (∀ a : Fin m, a.1 + k < m → ∃ b : Fin m, (a, b) ∈ E) ∧
  (∀ b : Fin m, b.1 + k < m → ∃ a : Fin m, (a, b) ∈ E)

private noncomputable instance instDecidableIsPM (k m : ℕ) (E : Finset (Fin m × Fin m)) :
    Decidable (IsPartialMatching k m E) := Classical.dec _

private abbrev PM (k m : ℕ) := { E : Finset (Fin m × Fin m) // IsPartialMatching k m E }

private def bState {k m : ℕ} (E : PM k m) : State k :=
  let U := Finset.univ.filter (fun r : Fin k =>
    ∃ h : r.1 < m, ∀ b : Fin m, ((⟨m - 1 - r.1, by omega⟩ : Fin m), b) ∉ E.1)
  let V := Finset.univ.filter (fun r : Fin k =>
    ∃ h : r.1 < m, ∀ a : Fin m, (a, (⟨m - 1 - r.1, by omega⟩ : Fin m)) ∉ E.1)
  ⟨(U, V), by
    have hcardL : (E.1.image Prod.fst).card = E.1.card :=
      Finset.card_image_of_injOn (fun e1 he1 e2 he2 h => E.2.2.1 e1 he1 e2 he2 h)
    have hcardR : (E.1.image Prod.snd).card = E.1.card :=
      Finset.card_image_of_injOn (fun e1 he1 e2 he2 h => E.2.2.2.1 e1 he1 e2 he2 h)
    have hU : U.card = (Finset.univ \ E.1.image Prod.fst).card := by
      apply Finset.card_bij (fun r hr => ⟨m - 1 - r.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hr
        rcases hr with ⟨h, _⟩; omega⟩)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hr
        rcases hr with ⟨h, hno⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
          not_and]
        rintro ⟨a, b⟩ hab heq
        dsimp only at heq; rw [heq] at hab; exact hno b hab
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at ha hb
        rcases ha with ⟨ha1, _⟩; rcases hb with ⟨hb1, _⟩
        have hval := congrArg Fin.val hab; dsimp only at hval
        exact Fin.ext (by omega)
      · intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
          not_and] at ha
        have hno : ∀ b : Fin m, (a, b) ∉ E.1 := fun b hab => ha (a, b) hab rfl
        have hlt : m - 1 - a.1 < k := by
          by_contra hge
          rcases E.2.2.2.2.1 a (by omega) with ⟨b, hab⟩
          exact hno b hab
        refine ⟨⟨m - 1 - a.1, hlt⟩, ?_, by ext; dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
        refine ⟨by omega, ?_⟩
        intro b
        have : (⟨m - 1 - (m - 1 - a.1), by omega⟩ : Fin m) = a := Fin.ext (by dsimp only; omega)
        rw [this]; exact hno b
    have hV : V.card = (Finset.univ \ E.1.image Prod.snd).card := by
      apply Finset.card_bij (fun r hr => ⟨m - 1 - r.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hr
        rcases hr with ⟨h, _⟩; omega⟩)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hr
        rcases hr with ⟨h, hno⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
          not_and]
        rintro ⟨a, b⟩ hab heq
        dsimp only at heq; rw [heq] at hab; exact hno a hab
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at ha hb
        rcases ha with ⟨ha1, _⟩; rcases hb with ⟨hb1, _⟩
        have hval := congrArg Fin.val hab; dsimp only at hval
        exact Fin.ext (by omega)
      · intro b hb
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
          not_and] at hb
        have hno : ∀ a : Fin m, (a, b) ∉ E.1 := fun a hab => hb (a, b) hab rfl
        have hlt : m - 1 - b.1 < k := by
          by_contra hge
          rcases E.2.2.2.2.2 b (by omega) with ⟨a, hab⟩
          exact hno a hab
        refine ⟨⟨m - 1 - b.1, hlt⟩, ?_, by ext; dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V]
        refine ⟨by omega, ?_⟩
        intro a
        have : (⟨m - 1 - (m - 1 - b.1), by omega⟩ : Fin m) = b := Fin.ext (by dsimp only; omega)
        rw [this]; exact hno a
    rw [hU, hV, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardL, hcardR]⟩

private lemma card_pm_eq_Mmat_pow {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∀ s : State k,
      ((Finset.univ.filter (fun E : PM k m => bState E = s)).card : ℤ) =
        (Mmat k hk ^ m) (s0 k) s := by
  induction m with
  | zero =>
    intro s
    simp only [pow_zero, Matrix.one_apply]
    have hE0 : ∀ E : PM k 0, E.1 = ∅ := fun E => by
      ext e; exact Fin.elim0 e.1
    have hb0 : ∀ E : PM k 0, bState E = s0 k := by
      intro E; apply Subtype.ext; apply Prod.ext <;> (ext r; simp [bState, s0])
    by_cases hs : s0 k = s
    · rw [if_pos hs]
      have hsing : Finset.univ.filter (fun E : PM k 0 => bState E = s) =
          {⟨∅, by unfold IsPartialMatching; refine ⟨by simp, by simp, by simp, fun a => Fin.elim0 a, fun b => Fin.elim0 b⟩⟩} := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subtype.ext (hE0 E)
        · intro _; rw [hb0 E, hs]
      rw [hsing, Finset.card_singleton]; rfl
    · rw [if_neg hs]
      have hemp : Finset.univ.filter (fun E : PM k 0 => bState E = s) = ∅ := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [hb0 E]; exact hs
      rw [hemp, Finset.card_empty]; rfl
  | succ m ih =>
    intro s_out
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [← ih]
    -- Count pairs (E : PM k m, (uc, vc)) transitioning to s_out, and biject with PM k (m+1) with bState = s_out!
    have hsum_cast :
        ∑ s1 : State k,
          ((Finset.univ.filter (fun E : PM k m => bState E = s1)).card : ℤ) * Mmat k hk s1 s_out =
        ((Finset.univ.filter (fun x : PM k m × (Option (Fin k) × Option (Fin k)) =>
          ∃ (huc : ValidChoice k hk (bState x.1).1.1 x.2.1)
            (hvc : ValidChoice k hk (bState x.1).1.2 x.2.2),
            nextState k hk (bState x.1) x.2.1 x.2.2 huc hvc = s_out)).card : ℤ) := by
      -- Fiber over s1 = bState x.1
      have hnat :
          (Finset.univ.filter (fun x : PM k m × (Option (Fin k) × Option (Fin k)) =>
            ∃ (huc : ValidChoice k hk (bState x.1).1.1 x.2.1)
              (hvc : ValidChoice k hk (bState x.1).1.2 x.2.2),
              nextState k hk (bState x.1) x.2.1 x.2.2 huc hvc = s_out)).card =
          ∑ s1 : State k,
            (Finset.univ.filter (fun E : PM k m => bState E = s1)).card *
            ((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun p =>
              ∃ (huc : ValidChoice k hk s1.1.1 p.1) (hvc : ValidChoice k hk s1.1.2 p.2),
                nextState k hk s1 p.1 p.2 huc hvc = s_out)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun x => bState x.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro s1 _
        have hprod :
            (Finset.univ.filter (fun x : PM k m × (Option (Fin k) × Option (Fin k)) =>
              ∃ (huc : ValidChoice k hk (bState x.1).1.1 x.2.1)
                (hvc : ValidChoice k hk (bState x.1).1.2 x.2.2),
                nextState k hk (bState x.1) x.2.1 x.2.2 huc hvc = s_out)).filter
              (fun x => bState x.1 = s1) =
            (Finset.univ.filter (fun E : PM k m => bState E = s1)) ×ˢ
            ((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun p =>
              ∃ (huc : ValidChoice k hk s1.1.1 p.1) (hvc : ValidChoice k hk s1.1.2 p.2),
                nextState k hk s1 p.1 p.2 huc hvc = s_out)) := by
          ext ⟨E, p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
          constructor
          · rintro ⟨h, hE⟩; exact ⟨hE, hE ▸ h⟩
          · rintro ⟨hE, h⟩; exact ⟨hE.symm ▸ h, hE⟩
        rw [hprod, Finset.card_product]
      rw [hnat]
      unfold Mmat
      push_cast
      rfl
    rw [hsum_cast]
    congr 1
    -- Bijection between {E' : PM k (m+1) | bState E' = s_out} and { (E, (uc, vc)) | nextState = s_out }
    let liftEdge : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun e => (e.1.castSucc, e.2.castSucc),
       fun a b h => by
         simp only [Prod.mk.injEq] at h
         exact Prod.ext (Fin.castSucc_injective m h.1) (Fin.castSucc_injective m h.2)⟩
    -- Forward map: extend (E, (uc, vc)) to E' : PM k (m+1)
    have hopt_lt : ∀ (E : PM k m) (c : Option (Fin k)),
        (ValidChoice k hk (bState E).1.1 c → ∀ r, c = some r → ∃ hlt : r.1 < m, ∀ b, ((⟨m - 1 - r.1, by omega⟩ : Fin m), b) ∉ E.1) ∧
        (ValidChoice k hk (bState E).1.2 c → ∀ r, c = some r → ∃ hlt : r.1 < m, ∀ a, (a, (⟨m - 1 - r.1, by omega⟩ : Fin m)) ∉ E.1) := by
      intro E c
      constructor
      · intro hc r hr
        have hrm : r ∈ (bState E).1.1 := by
          unfold ValidChoice at hc; split_ifs at hc with hmem
          · rw [hr] at hc; cases hc; exact hmem
          · rcases hc with hc | ⟨r', hr', hc⟩
            · rw [hr] at hc; cases hc
            · rw [hr] at hc; cases hc; exact hr'
        simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at hrm
        rcases hrm with ⟨hlt, hno⟩; exact ⟨hlt, hno⟩
      · intro hc r hr
        have hrm : r ∈ (bState E).1.2 := by
          unfold ValidChoice at hc; split_ifs at hc with hmem
          · rw [hr] at hc; cases hc; exact hmem
          · rcases hc with hc | ⟨r', hr', hc⟩
            · rw [hr] at hc; cases hc
            · rw [hr] at hc; cases hc; exact hr'
        simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at hrm
        rcases hrm with ⟨hlt, hno⟩; exact ⟨hlt, hno⟩
    let optEdgeU : Option (Fin k) → Finset (Fin (m + 1) × Fin (m + 1)) := fun uc =>
      match uc with
      | none => ∅
      | some r => if h : r.1 < m then {(⟨m - 1 - r.1, by omega⟩, Fin.last m)} else ∅
    let optEdgeV : Option (Fin k) → Finset (Fin (m + 1) × Fin (m + 1)) := fun vc =>
      match vc with
      | none => ∅
      | some r => if h : r.1 < m then {(Fin.last m, ⟨m - 1 - r.1, by omega⟩)} else ∅
    let mkNewEdges (E : PM k m) (uc vc : Option (Fin k)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
      (E.1.map liftEdge ∪ optEdgeU uc) ∪ optEdgeV vc
    have hmem_mkNew : ∀ (E : PM k m) (uc vc : Option (Fin k)) (e : Fin (m + 1) × Fin (m + 1)),
        e ∈ mkNewEdges E uc vc ↔
          (∃ a b : Fin m, (a, b) ∈ E.1 ∧ e = (a.castSucc, b.castSucc)) ∨
          (∃ (r : Fin k) (hlt : r.1 < m), uc = some r ∧ e = (⟨m - 1 - r.1, by omega⟩, Fin.last m)) ∨
          (∃ (r : Fin k) (hlt : r.1 < m), vc = some r ∧ e = (Fin.last m, ⟨m - 1 - r.1, by omega⟩)) := by
      intro E uc vc e
      have h1 : e ∈ E.1.map liftEdge ↔
          ∃ a b : Fin m, (a, b) ∈ E.1 ∧ e = (a.castSucc, b.castSucc) := by
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩
        · rintro ⟨a, b, hab, rfl⟩; exact ⟨(a, b), hab, rfl⟩
      have h2 : e ∈ optEdgeU uc ↔
          ∃ (r : Fin k) (hlt : r.1 < m), uc = some r ∧ e = (⟨m - 1 - r.1, by omega⟩, Fin.last m) := by
        cases uc with
        | none =>
          simp only [optEdgeU, Finset.notMem_empty, reduceCtorEq, false_and, exists_false]
        | some r =>
          dsimp only [optEdgeU]
          by_cases h : r.1 < m
          · rw [dif_pos h, Finset.mem_singleton]
            constructor
            · intro he; exact ⟨r, h, rfl, he⟩
            · rintro ⟨r', _, hr, he⟩; cases hr; exact he
          · rw [dif_neg h]
            simp only [Finset.notMem_empty, false_iff, not_exists]
            rintro r' hr' ⟨heq, _⟩; cases heq; exact h hr'
      have h3 : e ∈ optEdgeV vc ↔
          ∃ (r : Fin k) (hlt : r.1 < m), vc = some r ∧ e = (Fin.last m, ⟨m - 1 - r.1, by omega⟩) := by
        cases vc with
        | none =>
          simp only [optEdgeV, Finset.notMem_empty, reduceCtorEq, false_and, exists_false]
        | some r =>
          dsimp only [optEdgeV]
          by_cases h : r.1 < m
          · rw [dif_pos h, Finset.mem_singleton]
            constructor
            · intro he; exact ⟨r, h, rfl, he⟩
            · rintro ⟨r', _, hr, he⟩; cases hr; exact he
          · rw [dif_neg h]
            simp only [Finset.notMem_empty, false_iff, not_exists]
            rintro r' hr' ⟨heq, _⟩; cases heq; exact h hr'
      simp only [mkNewEdges, Finset.mem_union, h1, h2, h3, or_assoc]
    have hmkPM : ∀ (E : PM k m) (uc vc : Option (Fin k))
        (huc : ValidChoice k hk (bState E).1.1 uc)
        (hvc : ValidChoice k hk (bState E).1.2 vc),
        IsPartialMatching k (m + 1) (mkNewEdges E uc vc) := by
      intro E uc vc huc hvc
      unfold IsPartialMatching
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rw [hmem_mkNew] at he
        rcases he with ⟨a, b, hab, rfl⟩ | ⟨r, hlt, _, rfl⟩ | ⟨r, hlt, _, rfl⟩
        · have h := E.2.1 (a, b) hab
          refine ⟨fun heq => h.1 (Fin.castSucc_injective m heq), ?_⟩
          simpa using h.2
        · refine ⟨fun heq => by have := congrArg Fin.val heq; simp [Fin.last] at this; omega, ?_⟩
          have hrk : r.1 < k := r.2
          simp only [Fin.val_last]
          have : (((m - 1 - r.1 : ℕ) : ℤ) - (m : ℤ)) = -((r.1 + 1 : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]; omega
        · refine ⟨fun heq => by have := congrArg Fin.val heq; simp [Fin.last] at this; omega, ?_⟩
          have hrk : r.1 < k := r.2
          simp only [Fin.val_last]
          have : ((m : ℤ) - ((m - 1 - r.1 : ℕ) : ℤ)) = ((r.1 + 1 : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_natCast]; omega
      · intro e1 he1 e2 he2 hfst
        rw [hmem_mkNew] at he1 he2
        rcases he1 with ⟨a1, b1, hab1, rfl⟩ | ⟨r1, hlt1, huc1, rfl⟩ | ⟨r1, hlt1, hvc1, rfl⟩ <;>
        rcases he2 with ⟨a2, b2, hab2, rfl⟩ | ⟨r2, hlt2, huc2, rfl⟩ | ⟨r2, hlt2, hvc2, rfl⟩
        · have ha : a1 = a2 := Fin.castSucc_injective m hfst
          have heq := E.2.2.1 (a1, b1) hab1 (a2, b2) hab2 ha
          cases heq; rfl
        · exfalso
          have hval : a1.1 = m - 1 - r2.1 := congrArg Fin.val hfst
          have haeq : a1 = ⟨m - 1 - r2.1, by omega⟩ := Fin.ext hval
          exact ((hopt_lt E uc).1 huc r2 huc2).2 b1 (haeq ▸ hab1)
        · exfalso; have := congrArg Fin.val hfst; simp [Fin.last] at this; omega
        · exfalso
          have hval : m - 1 - r1.1 = a2.1 := congrArg Fin.val hfst
          have haeq : a2 = ⟨m - 1 - r1.1, by omega⟩ := Fin.ext hval.symm
          exact ((hopt_lt E uc).1 huc r1 huc1).2 b2 (haeq ▸ hab2)
        · have : r1 = r2 := Option.some.inj (huc1.symm.trans huc2)
          subst this; rfl
        · exfalso; have := congrArg Fin.val hfst; simp [Fin.last] at this; omega
        · exfalso; have := congrArg Fin.val hfst; simp [Fin.last] at this; omega
        · exfalso; have := congrArg Fin.val hfst; simp [Fin.last] at this; omega
        · have : r1 = r2 := Option.some.inj (hvc1.symm.trans hvc2)
          subst this; rfl
      · intro e1 he1 e2 he2 hsnd
        rw [hmem_mkNew] at he1 he2
        rcases he1 with ⟨a1, b1, hab1, rfl⟩ | ⟨r1, hlt1, huc1, rfl⟩ | ⟨r1, hlt1, hvc1, rfl⟩ <;>
        rcases he2 with ⟨a2, b2, hab2, rfl⟩ | ⟨r2, hlt2, huc2, rfl⟩ | ⟨r2, hlt2, hvc2, rfl⟩
        · have hb : b1 = b2 := Fin.castSucc_injective m hsnd
          have heq := E.2.2.2.1 (a1, b1) hab1 (a2, b2) hab2 hb
          cases heq; rfl
        · exfalso; have := congrArg Fin.val hsnd; simp [Fin.last] at this; omega
        · exfalso
          have hval : b1.1 = m - 1 - r2.1 := congrArg Fin.val hsnd
          have hbeq : b1 = ⟨m - 1 - r2.1, by omega⟩ := Fin.ext hval
          exact ((hopt_lt E vc).2 hvc r2 hvc2).2 a1 (hbeq ▸ hab1)
        · exfalso; have := congrArg Fin.val hsnd; simp [Fin.last] at this; omega
        · have : r1 = r2 := Option.some.inj (huc1.symm.trans huc2)
          subst this; rfl
        · exfalso; have := congrArg Fin.val hsnd; simp [Fin.last] at this; omega
        · exfalso
          have hval : m - 1 - r1.1 = b2.1 := congrArg Fin.val hsnd
          have hbeq : b2 = ⟨m - 1 - r1.1, by omega⟩ := Fin.ext hval.symm
          exact ((hopt_lt E vc).2 hvc r1 hvc1).2 a2 (hbeq ▸ hab2)
        · exfalso; have := congrArg Fin.val hsnd; simp [Fin.last] at this; omega
        · have : r1 = r2 := Option.some.inj (hvc1.symm.trans hvc2)
          subst this; rfl
      · intro a ha
        have ham : a.1 < m := by omega
        let a' : Fin m := ⟨a.1, ham⟩
        by_cases hlt : a.1 + k < m
        · rcases E.2.2.2.2.1 a' hlt with ⟨b', hab'⟩
          refine ⟨b'.castSucc, ?_⟩
          rw [hmem_mkNew]; left; exact ⟨a', b', hab', by ext <;> rfl⟩
        · have heq_a : a.1 = m - k := by omega
          by_cases hmatched : ∃ b' : Fin m, (a', b') ∈ E.1
          · rcases hmatched with ⟨b', hab'⟩
            refine ⟨b'.castSucc, ?_⟩
            rw [hmem_mkNew]; left; exact ⟨a', b', hab', by ext <;> rfl⟩
          · push Not at hmatched
            have hkl_in : (⟨k - 1, by omega⟩ : Fin k) ∈ (bState E).1.1 := by
              simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ?_⟩
              intro b'
              have : (⟨m - 1 - (k - 1), by omega⟩ : Fin m) = a' := Fin.ext (by dsimp only [a']; omega)
              rw [this]; exact hmatched b'
            unfold ValidChoice at huc
            rw [if_pos hkl_in] at huc
            refine ⟨Fin.last m, ?_⟩
            rw [hmem_mkNew]; right; left
            refine ⟨⟨k - 1, by omega⟩, by omega, huc, ?_⟩
            ext; · dsimp only; omega
            · rfl
      · intro b hb
        have hbm : b.1 < m := by omega
        let b' : Fin m := ⟨b.1, hbm⟩
        by_cases hlt : b.1 + k < m
        · rcases E.2.2.2.2.2 b' hlt with ⟨a', hab'⟩
          refine ⟨a'.castSucc, ?_⟩
          rw [hmem_mkNew]; left; exact ⟨a', b', hab', by ext <;> rfl⟩
        · have heq_b : b.1 = m - k := by omega
          by_cases hmatched : ∃ a' : Fin m, (a', b') ∈ E.1
          · rcases hmatched with ⟨a', hab'⟩
            refine ⟨a'.castSucc, ?_⟩
            rw [hmem_mkNew]; left; exact ⟨a', b', hab', by ext <;> rfl⟩
          · push Not at hmatched
            have hkl_in : (⟨k - 1, by omega⟩ : Fin k) ∈ (bState E).1.2 := by
              simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ?_⟩
              intro a'
              have : (⟨m - 1 - (k - 1), by omega⟩ : Fin m) = b' := Fin.ext (by dsimp only [b']; omega)
              rw [this]; exact hmatched a'
            unfold ValidChoice at hvc
            rw [if_pos hkl_in] at hvc
            refine ⟨Fin.last m, ?_⟩
            rw [hmem_mkNew]; right; right
            refine ⟨⟨k - 1, by omega⟩, by omega, hvc, ?_⟩
            ext; · rfl
            · dsimp only; omega
    have hbState_mk : ∀ (E : PM k m) (uc vc : Option (Fin k))
        (huc : ValidChoice k hk (bState E).1.1 uc)
        (hvc : ValidChoice k hk (bState E).1.2 vc),
        bState ⟨mkNewEdges E uc vc, hmkPM E uc vc huc hvc⟩ =
          nextState k hk (bState E) uc vc huc hvc := by
      intro E uc vc huc hvc
      apply Subtype.ext; apply Prod.ext
      · ext q
        simp only [bState, nextState, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftSet]
        by_cases hq : q.1 = 0
        · rw [dif_pos hq]
          have hqlt : q.1 < m + 1 := by omega
          have hlast : (⟨m + 1 - 1 - q.1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last, hq])
          constructor
          · rintro ⟨_, hno⟩
            cases vc with
            | none => rfl
            | some r =>
              exfalso
              have hlt := ((hopt_lt E (some r)).2 hvc r rfl).1
              apply hno ⟨m - 1 - r.1, by omega⟩
              rw [hlast]
              exact (hmem_mkNew E uc (some r) _).mpr (Or.inr (Or.inr ⟨r, hlt, rfl, rfl⟩))
          · intro hvc_none
            refine ⟨hqlt, ?_⟩
            intro b hb
            rw [hlast, hmem_mkNew] at hb
            rcases hb with ⟨a, _, _, heq⟩ | ⟨r, hlt, _, heq⟩ | ⟨r, _, hvc_some, _⟩
            · have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
            · have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
            · rw [hvc_some] at hvc_none; cases hvc_none
        · rw [dif_neg hq]
          constructor
          · rintro ⟨hqlt, hno⟩
            have hq1_lt : q.1 - 1 < m := by omega
            have hnot_uc : uc ≠ some ⟨q.1 - 1, by omega⟩ := by
              intro huc_eq
              apply hno (Fin.last m)
              rw [hmem_mkNew]; right; left
              refine ⟨⟨q.1 - 1, by omega⟩, hq1_lt, huc_eq, ?_⟩
              ext; · dsimp only; omega
              · rfl
            have hnot_E : ∀ b : Fin m, (⟨m - 1 - (q.1 - 1), by omega⟩, b) ∉ E.1 := by
              intro b hb
              apply hno b.castSucc
              rw [hmem_mkNew]; left
              refine ⟨⟨m - 1 - (q.1 - 1), by omega⟩, b, hb, ?_⟩
              ext; · simp only [Fin.val_castSucc]; omega
              · rfl
            cases uc with
            | none =>
              simp only [eraseOpt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hq1_lt, hnot_E⟩
            | some r =>
              simp only [eraseOpt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun heq => hnot_uc (congrArg some heq.symm), hq1_lt, hnot_E⟩
          · intro hmem
            have h1 : (⟨q.1 - 1, by omega⟩ : Fin k) ∈ (bState E).1.1 ∧
                uc ≠ some ⟨q.1 - 1, by omega⟩ := by
              cases uc with
              | none => exact ⟨hmem, by simp⟩
              | some r =>
                rcases Finset.mem_erase.mp hmem with ⟨hne, hr⟩
                exact ⟨hr, fun h => hne (Option.some.inj h).symm⟩
            simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            rcases h1 with ⟨⟨hlt, hnoE⟩, hne_uc⟩
            refine ⟨by omega, ?_⟩
            intro b hb
            rw [hmem_mkNew] at hb
            rcases hb with ⟨a', b', hab', heq⟩ | ⟨r, hrlt, huc_eq, heq⟩ | ⟨_, _, _, heq⟩
            · have ha : a' = ⟨m - 1 - (q.1 - 1), by omega⟩ := by
                ext; dsimp only; have := congrArg (fun x => x.1.1) heq; simp only [Fin.val_castSucc] at this; omega
              exact hnoE b' (ha ▸ hab')
            · have hr : r = ⟨q.1 - 1, by omega⟩ := by
                ext; dsimp only; have := congrArg (fun x => x.1.1) heq; dsimp only at this; omega
              exact hne_uc (hr ▸ huc_eq)
            · have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
      · ext q
        simp only [bState, nextState, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftSet]
        by_cases hq : q.1 = 0
        · rw [dif_pos hq]
          have hqlt : q.1 < m + 1 := by omega
          have hlast : (⟨m + 1 - 1 - q.1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last, hq])
          constructor
          · rintro ⟨_, hno⟩
            cases uc with
            | none => rfl
            | some r =>
              exfalso
              have hlt := ((hopt_lt E (some r)).1 huc r rfl).1
              apply hno ⟨m - 1 - r.1, by omega⟩
              rw [hlast]
              exact (hmem_mkNew E (some r) vc _).mpr (Or.inr (Or.inl ⟨r, hlt, rfl, rfl⟩))
          · intro huc_none
            refine ⟨hqlt, ?_⟩
            intro a ha
            rw [hlast, hmem_mkNew] at ha
            rcases ha with ⟨_, b, _, heq⟩ | ⟨r, _, huc_some, _⟩ | ⟨r, hlt, _, heq⟩
            · have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
            · rw [huc_some] at huc_none; cases huc_none
            · have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
        · rw [dif_neg hq]
          constructor
          · rintro ⟨hqlt, hno⟩
            have hq1_lt : q.1 - 1 < m := by omega
            have hnot_vc : vc ≠ some ⟨q.1 - 1, by omega⟩ := by
              intro hvc_eq
              apply hno (Fin.last m)
              rw [hmem_mkNew]; right; right
              refine ⟨⟨q.1 - 1, by omega⟩, hq1_lt, hvc_eq, ?_⟩
              ext; · rfl
              · dsimp only; omega
            have hnot_E : ∀ a : Fin m, (a, ⟨m - 1 - (q.1 - 1), by omega⟩) ∉ E.1 := by
              intro a ha
              apply hno a.castSucc
              rw [hmem_mkNew]; left
              refine ⟨a, ⟨m - 1 - (q.1 - 1), by omega⟩, ha, ?_⟩
              ext; · rfl
              · simp only [Fin.val_castSucc]; omega
            cases vc with
            | none =>
              simp only [eraseOpt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hq1_lt, hnot_E⟩
            | some r =>
              simp only [eraseOpt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun heq => hnot_vc (congrArg some heq.symm), hq1_lt, hnot_E⟩
          · intro hmem
            have h1 : (⟨q.1 - 1, by omega⟩ : Fin k) ∈ (bState E).1.2 ∧
                vc ≠ some ⟨q.1 - 1, by omega⟩ := by
              cases vc with
              | none => exact ⟨hmem, by simp⟩
              | some r =>
                rcases Finset.mem_erase.mp hmem with ⟨hne, hr⟩
                exact ⟨hr, fun h => hne (Option.some.inj h).symm⟩
            simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            rcases h1 with ⟨⟨hlt, hnoE⟩, hne_vc⟩
            refine ⟨by omega, ?_⟩
            intro a ha
            rw [hmem_mkNew] at ha
            rcases ha with ⟨a', b', hab', heq⟩ | ⟨_, _, _, heq⟩ | ⟨r, hrlt, hvc_eq, heq⟩
            · have hb : b' = ⟨m - 1 - (q.1 - 1), by omega⟩ := by
                ext; dsimp only; have := congrArg (fun x => x.2.1) heq; simp only [Fin.val_castSucc] at this; omega
              exact hnoE a' (hb ▸ hab')
            · have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
            · have hr : r = ⟨q.1 - 1, by omega⟩ := by
                ext; dsimp only; have := congrArg (fun x => x.2.1) heq; dsimp only at this; omega
              exact hne_vc (hr ▸ hvc_eq)
    -- Now prove the cardinality equality via Finset.card_bij from (E, (uc, vc)) to E'!
    symm
    apply Finset.card_bij (fun x hx =>
      ⟨mkNewEdges x.1 x.2.1 x.2.2,
       hmkPM x.1 x.2.1 x.2.2
          ((Finset.mem_filter.mp hx).2).choose
          (((Finset.mem_filter.mp hx).2).choose_spec.choose)⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hbState_mk]
      exact hx.choose_spec.choose_spec
    · intro ⟨E1, uc1, vc1⟩ h1 ⟨E2, uc2, vc2⟩ h2 hEq
      have hset : mkNewEdges E1 uc1 vc1 = mkNewEdges E2 uc2 vc2 := congrArg Subtype.val hEq
      have hE : E1 = E2 := by
        apply Subtype.ext; ext ⟨a, b⟩
        have hmem := congrArg (fun S => (a.castSucc, b.castSucc) ∈ S) hset
        simp only [hmem_mkNew, eq_iff_iff] at hmem
        constructor
        · intro hab
          have := hmem.mp (Or.inl ⟨a, b, hab, rfl⟩)
          rcases this with ⟨a', b', hab', heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩
          · have ha : a = a' := Fin.castSucc_injective m (congrArg Prod.fst heq)
            have hb : b = b' := Fin.castSucc_injective m (congrArg Prod.snd heq)
            rwa [ha, hb]
          · exfalso; have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
          · exfalso; have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
        · intro hab
          have := hmem.mpr (Or.inl ⟨a, b, hab, rfl⟩)
          rcases this with ⟨a', b', hab', heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩
          · have ha : a = a' := Fin.castSucc_injective m (congrArg Prod.fst heq)
            have hb : b = b' := Fin.castSucc_injective m (congrArg Prod.snd heq)
            rwa [ha, hb]
          · exfalso; have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
          · exfalso; have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
      have huc : uc1 = uc2 := by
        have huc1 := ((Finset.mem_filter.mp h1).2).choose
        have huc2 := ((Finset.mem_filter.mp h2).2).choose
        cases uc1 with
        | none =>
          cases uc2 with
          | none => rfl
          | some r2 =>
            exfalso
            have hlt2 := ((hopt_lt E2 (some r2)).1 huc2 r2 rfl).1
            have hm2 : (⟨m - 1 - r2.1, by omega⟩, Fin.last m) ∈ mkNewEdges E2 (some r2) vc2 :=
              (hmem_mkNew E2 (some r2) vc2 _).mpr (Or.inr (Or.inl ⟨r2, hlt2, rfl, rfl⟩))
            rw [← hset] at hm2
            rcases (hmem_mkNew E1 none vc1 _).mp hm2 with ⟨_, b', _, heq⟩ | ⟨_, _, hnone, _⟩ | ⟨_, _, _, heq⟩
            · have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
            · cases hnone
            · have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
        | some r1 =>
          have hlt1 := ((hopt_lt E1 (some r1)).1 huc1 r1 rfl).1
          have hm1 : (⟨m - 1 - r1.1, by omega⟩, Fin.last m) ∈ mkNewEdges E1 (some r1) vc1 :=
            (hmem_mkNew E1 (some r1) vc1 _).mpr (Or.inr (Or.inl ⟨r1, hlt1, rfl, rfl⟩))
          rw [hset] at hm1
          rcases (hmem_mkNew E2 uc2 vc2 _).mp hm1 with ⟨_, b', _, heq⟩ | ⟨r2, hlt2, huc2_eq, heq⟩ | ⟨_, _, _, heq⟩
          · exfalso; have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
          · have hr : r1 = r2 := by
              ext; have := congrArg (fun x => x.1.1) heq; dsimp only at this; omega
            rw [huc2_eq, hr]
          · exfalso; have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
      have hvc : vc1 = vc2 := by
        have hvc1 := ((Finset.mem_filter.mp h1).2).choose_spec.choose
        have hvc2 := ((Finset.mem_filter.mp h2).2).choose_spec.choose
        cases vc1 with
        | none =>
          cases vc2 with
          | none => rfl
          | some r2 =>
            exfalso
            have hlt2 := ((hopt_lt E2 (some r2)).2 hvc2 r2 rfl).1
            have hm2 : (Fin.last m, ⟨m - 1 - r2.1, by omega⟩) ∈ mkNewEdges E2 uc2 (some r2) :=
              (hmem_mkNew E2 uc2 (some r2) _).mpr (Or.inr (Or.inr ⟨r2, hlt2, rfl, rfl⟩))
            rw [← hset] at hm2
            rcases (hmem_mkNew E1 uc1 none _).mp hm2 with ⟨a', _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, hnone, _⟩
            · have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
            · have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
            · cases hnone
        | some r1 =>
          have hlt1 := ((hopt_lt E1 (some r1)).2 hvc1 r1 rfl).1
          have hm1 : (Fin.last m, ⟨m - 1 - r1.1, by omega⟩) ∈ mkNewEdges E1 uc1 (some r1) :=
            (hmem_mkNew E1 uc1 (some r1) _).mpr (Or.inr (Or.inr ⟨r1, hlt1, rfl, rfl⟩))
          rw [hset] at hm1
          rcases (hmem_mkNew E2 uc2 vc2 _).mp hm1 with ⟨a', _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨r2, hlt2, hvc2_eq, heq⟩
          · exfalso; have := congrArg (fun x => x.1.1) heq; simp [Fin.last] at this; omega
          · exfalso; have := congrArg (fun x => x.2.1) heq; simp [Fin.last] at this; omega
          · have hr : r1 = r2 := by
              ext; have := congrArg (fun x => x.2.1) heq; dsimp only at this; omega
            rw [hvc2_eq, hr]
      exact Prod.ext hE (Prod.ext huc hvc)
    · -- Surjectivity: restrict E' : PM k (m+1) to Fin m × Fin m and read off (uc, vc)
      intro E' hE'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE'
      let E0_set : Finset (Fin m × Fin m) :=
        Finset.univ.filter (fun e : Fin m × Fin m => (e.1.castSucc, e.2.castSucc) ∈ E'.1)
      have hE0_pm : IsPartialMatching k m E0_set := by
        unfold IsPartialMatching
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E0_set] at he
          have h := E'.2.1 _ he
          refine ⟨fun h1 => h.1 (congrArg Fin.castSucc h1), by simpa using h.2⟩
        · intro e1 he1 e2 he2 hfst
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E0_set] at he1 he2
          have h := E'.2.2.1 _ he1 _ he2 (congrArg Fin.castSucc hfst)
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.castSucc_injective m h.1) (Fin.castSucc_injective m h.2)
        · intro e1 he1 e2 he2 hsnd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E0_set] at he1 he2
          have h := E'.2.2.2.1 _ he1 _ he2 (congrArg Fin.castSucc hsnd)
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.castSucc_injective m h.1) (Fin.castSucc_injective m h.2)
        · intro a ha
          have ha' : a.castSucc.1 + k < m + 1 := by simp only [Fin.val_castSucc]; omega
          rcases E'.2.2.2.2.1 a.castSucc ha' with ⟨b, hab⟩
          have hb_lt : b.1 < m := by
            have hd := (E'.2.1 (a.castSucc, b) hab).2
            dsimp only at hd
            simp only [Fin.val_castSucc] at hd
            omega
          refine ⟨⟨b.1, hb_lt⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E0_set]
          have hbeq : (⟨b.1, hb_lt⟩ : Fin m).castSucc = b := Fin.ext rfl
          rwa [hbeq]
        · intro b hb
          have hb' : b.castSucc.1 + k < m + 1 := by simp only [Fin.val_castSucc]; omega
          rcases E'.2.2.2.2.2 b.castSucc hb' with ⟨a, hab⟩
          have ha_lt : a.1 < m := by
            have hd := (E'.2.1 (a, b.castSucc) hab).2
            dsimp only at hd
            simp only [Fin.val_castSucc] at hd
            omega
          refine ⟨⟨a.1, ha_lt⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, E0_set]
          have haeq : (⟨a.1, ha_lt⟩ : Fin m).castSucc = a := Fin.ext rfl
          rwa [haeq]
      let E0 : PM k m := ⟨E0_set, hE0_pm⟩
      -- Read off uc and vc from edges incident to Fin.last m
      classical
      have hmem_E0 : ∀ a b : Fin m, (a, b) ∈ E0.1 ↔ (a.castSucc, b.castSucc) ∈ E'.1 := fun a b => by
        simp only [E0, E0_set, Finset.mem_filter, Finset.mem_univ, true_and]
      let uc : Option (Fin k) :=
        if h : ∃ a : Fin m, (a.castSucc, Fin.last m) ∈ E'.1 then
          some ⟨m - 1 - h.choose.1, by
            have hd := (E'.2.1 _ h.choose_spec).2
            have ha := h.choose.2
            simp only [Fin.val_castSucc, Fin.val_last] at hd
            omega⟩
        else none
      let vc : Option (Fin k) :=
        if h : ∃ b : Fin m, (Fin.last m, b.castSucc) ∈ E'.1 then
          some ⟨m - 1 - h.choose.1, by
            have hd := (E'.2.1 _ h.choose_spec).2
            have hb := h.choose.2
            simp only [Fin.val_castSucc, Fin.val_last] at hd
            omega⟩
        else none
      have huc : ValidChoice k hk (bState E0).1.1 uc := by
        unfold ValidChoice
        split_ifs with hmem
        · simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨hlt, hno⟩
          let a0 : Fin m := ⟨m - 1 - (k - 1), by omega⟩
          have ha0' : a0.castSucc.1 + k < m + 1 := by simp only [Fin.val_castSucc, a0]; omega
          rcases E'.2.2.2.2.1 a0.castSucc ha0' with ⟨b, hab⟩
          have hb_eq : b = Fin.last m := by
            by_contra hne
            have hblt : b.1 < m := by
              have := b.2
              have : b.1 ≠ m := fun h => hne (Fin.ext h)
              omega
            apply hno ⟨b.1, hblt⟩
            rw [hmem_E0]
            have hbeq : (⟨b.1, hblt⟩ : Fin m).castSucc = b := Fin.ext rfl
            rwa [hbeq]
          have hab' : (a0.castSucc, Fin.last m) ∈ E'.1 := hb_eq ▸ hab
          have hex : ∃ a : Fin m, (a.castSucc, Fin.last m) ∈ E'.1 := ⟨a0, hab'⟩
          dsimp only [uc]
          rw [dif_pos hex]
          have hch : hex.choose = a0 := by
            have h := E'.2.2.2.1 (hex.choose.castSucc, Fin.last m) hex.choose_spec
              (a0.castSucc, Fin.last m) hab' rfl
            exact Fin.castSucc_injective m (congrArg Prod.fst h)
          congr 1; ext; dsimp only; rw [hch]; dsimp only [a0]; omega
        · dsimp only [uc]
          split_ifs with hex
          · right
            have hlt_ch : m - 1 - hex.choose.1 < k := by
              have hd := (E'.2.1 _ hex.choose_spec).2
              have ha := hex.choose.2
              simp only [Fin.val_castSucc, Fin.val_last] at hd
              omega
            refine ⟨⟨m - 1 - hex.choose.1, hlt_ch⟩, ?_, rfl⟩
            change (⟨m - 1 - hex.choose.1, hlt_ch⟩ : Fin k) ∈ (bState E0).1.1
            simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            intro b hb
            rw [hmem_E0] at hb
            have haeq : (⟨m - 1 - (m - 1 - hex.choose.1), by omega⟩ : Fin m) = hex.choose :=
              Fin.ext (by dsimp only; omega)
            rw [haeq] at hb
            have h := E'.2.2.1 (hex.choose.castSucc, b.castSucc) hb
              (hex.choose.castSucc, Fin.last m) hex.choose_spec rfl
            have := congrArg (fun x => x.2.1) h
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          · left; rfl
      have hvc : ValidChoice k hk (bState E0).1.2 vc := by
        unfold ValidChoice
        split_ifs with hmem
        · simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨hlt, hno⟩
          let b0 : Fin m := ⟨m - 1 - (k - 1), by omega⟩
          have hb0' : b0.castSucc.1 + k < m + 1 := by simp only [Fin.val_castSucc, b0]; omega
          rcases E'.2.2.2.2.2 b0.castSucc hb0' with ⟨a, hab⟩
          have ha_eq : a = Fin.last m := by
            by_contra hne
            have halt : a.1 < m := by
              have := a.2
              have : a.1 ≠ m := fun h => hne (Fin.ext h)
              omega
            apply hno ⟨a.1, halt⟩
            rw [hmem_E0]
            have haeq : (⟨a.1, halt⟩ : Fin m).castSucc = a := Fin.ext rfl
            rwa [haeq]
          have hab' : (Fin.last m, b0.castSucc) ∈ E'.1 := ha_eq ▸ hab
          have hex : ∃ b : Fin m, (Fin.last m, b.castSucc) ∈ E'.1 := ⟨b0, hab'⟩
          dsimp only [vc]
          rw [dif_pos hex]
          have hch : hex.choose = b0 := by
            have h := E'.2.2.1 (Fin.last m, hex.choose.castSucc) hex.choose_spec
              (Fin.last m, b0.castSucc) hab' rfl
            exact Fin.castSucc_injective m (congrArg Prod.snd h)
          congr 1; ext; dsimp only; rw [hch]; dsimp only [b0]; omega
        · dsimp only [vc]
          split_ifs with hex
          · right
            have hlt_ch : m - 1 - hex.choose.1 < k := by
              have hd := (E'.2.1 _ hex.choose_spec).2
              have hb := hex.choose.2
              simp only [Fin.val_castSucc, Fin.val_last] at hd
              omega
            refine ⟨⟨m - 1 - hex.choose.1, hlt_ch⟩, ?_, rfl⟩
            change (⟨m - 1 - hex.choose.1, hlt_ch⟩ : Fin k) ∈ (bState E0).1.2
            simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            intro a ha
            rw [hmem_E0] at ha
            have hbeq : (⟨m - 1 - (m - 1 - hex.choose.1), by omega⟩ : Fin m) = hex.choose :=
              Fin.ext (by dsimp only; omega)
            rw [hbeq] at ha
            have h := E'.2.2.2.1 (a.castSucc, hex.choose.castSucc) ha
              (Fin.last m, hex.choose.castSucc) hex.choose_spec rfl
            have := congrArg (fun x => x.1.1) h
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          · left; rfl
      have hmk_eq : mkNewEdges E0 uc vc = E'.1 := by
        ext ⟨a, b⟩
        rw [hmem_mkNew]
        constructor
        · rintro (⟨a', b', hab', heq⟩ | ⟨r, hlt, huc_eq, heq⟩ | ⟨r, hlt, hvc_eq, heq⟩)
          · rw [hmem_E0] at hab'
            rw [heq]; exact hab'
          · dsimp only [uc] at huc_eq
            split_ifs at huc_eq with hex
            have hrv : m - 1 - hex.choose.1 = r.1 := congrArg Fin.val (Option.some.inj huc_eq)
            rw [heq]
            have haeq : (⟨m - 1 - r.1, by omega⟩ : Fin (m + 1)) = hex.choose.castSucc := by
              ext; dsimp only; simp only [Fin.val_castSucc]; omega
            rw [haeq]; exact hex.choose_spec
          · dsimp only [vc] at hvc_eq
            split_ifs at hvc_eq with hex
            have hrv : m - 1 - hex.choose.1 = r.1 := congrArg Fin.val (Option.some.inj hvc_eq)
            rw [heq]
            have hbeq : (⟨m - 1 - r.1, by omega⟩ : Fin (m + 1)) = hex.choose.castSucc := by
              ext; dsimp only; simp only [Fin.val_castSucc]; omega
            rw [hbeq]; exact hex.choose_spec
        · intro hab
          by_cases ha : a.1 < m
          · by_cases hb : b.1 < m
            · left
              refine ⟨⟨a.1, ha⟩, ⟨b.1, hb⟩, ?_, by ext <;> rfl⟩
              rw [hmem_E0]
              exact hab
            · right; left
              have hblast : b = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
              have hab' : ((⟨a.1, ha⟩ : Fin m).castSucc, Fin.last m) ∈ E'.1 := hblast ▸ hab
              have hex : ∃ a' : Fin m, (a'.castSucc, Fin.last m) ∈ E'.1 := ⟨⟨a.1, ha⟩, hab'⟩
              have hch : hex.choose = ⟨a.1, ha⟩ := by
                have h := E'.2.2.2.1 (hex.choose.castSucc, Fin.last m) hex.choose_spec
                  ((⟨a.1, ha⟩ : Fin m).castSucc, Fin.last m) hab' rfl
                exact Fin.castSucc_injective m (congrArg Prod.fst h)
              have hlt_ch : m - 1 - hex.choose.1 < k := by
                have hd := (E'.2.1 _ hex.choose_spec).2
                have ha' := hex.choose.2
                simp only [Fin.val_castSucc, Fin.val_last] at hd
                omega
              have hch_lt : (⟨m - 1 - hex.choose.1, hlt_ch⟩ : Fin k).1 < m := by
                dsimp only; have := hex.choose.2; omega
              refine ⟨⟨m - 1 - hex.choose.1, hlt_ch⟩, hch_lt, ?_, ?_⟩
              · dsimp only [uc]; rw [dif_pos hex]
              · apply Prod.ext
                · ext; dsimp only; rw [hch]; dsimp only; omega
                · exact hblast
          · have halast : a = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            have hne : a ≠ b := (E'.2.1 _ hab).1
            have hb : b.1 < m := by
              have : b.1 ≠ m := fun h => hne (halast.trans (Fin.ext h).symm)
              omega
            right; right
            have hab' : (Fin.last m, (⟨b.1, hb⟩ : Fin m).castSucc) ∈ E'.1 := halast ▸ hab
            have hex : ∃ b' : Fin m, (Fin.last m, b'.castSucc) ∈ E'.1 := ⟨⟨b.1, hb⟩, hab'⟩
            have hch : hex.choose = ⟨b.1, hb⟩ := by
              have h := E'.2.2.1 (Fin.last m, hex.choose.castSucc) hex.choose_spec
                (Fin.last m, (⟨b.1, hb⟩ : Fin m).castSucc) hab' rfl
              exact Fin.castSucc_injective m (congrArg Prod.snd h)
            have hlt_ch : m - 1 - hex.choose.1 < k := by
              have hd := (E'.2.1 _ hex.choose_spec).2
              have hb' := hex.choose.2
              simp only [Fin.val_castSucc, Fin.val_last] at hd
              omega
            have hch_lt : (⟨m - 1 - hex.choose.1, hlt_ch⟩ : Fin k).1 < m := by
              dsimp only; have := hex.choose.2; omega
            refine ⟨⟨m - 1 - hex.choose.1, hlt_ch⟩, hch_lt, ?_, ?_⟩
            · dsimp only [vc]; rw [dif_pos hex]
            · apply Prod.ext
              · exact halast
              · ext; dsimp only; rw [hch]; dsimp only; omega
      have hnext_eq : nextState k hk (bState E0) uc vc huc hvc = s_out := by
        rw [← hbState_mk E0 uc vc huc hvc]
        have hsub : (⟨mkNewEdges E0 uc vc, hmkPM E0 uc vc huc hvc⟩ : PM k (m + 1)) = E' :=
          Subtype.ext hmk_eq
        rw [hsub, hE']
      refine ⟨(E0, (uc, vc)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huc, hvc, hnext_eq⟩
      · exact Subtype.ext hmk_eq

private lemma dispPermCount_eq_Mmat_pow {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (dispPermCount n k : ℤ) = (Mmat k hk ^ n) (s0 k) (s0 k) := by
  rw [← card_pm_eq_Mmat_pow hk n (s0 k)]
  congr 1
  unfold dispPermCount
  -- Bijection between valid permutations p and PM k n with bState = s0 k!
  apply Finset.card_bij (fun p hp =>
    ⟨Finset.univ.image (fun i : Fin n => (i, p i)), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      unfold IsPartialMatching
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hi := hp i
        refine ⟨fun heq => by dsimp only at heq; rw [← heq, sub_self] at hi; omega, ?_⟩
        rw [← Int.natAbs_neg]; simpa [neg_sub] using hi.2
      · intro e1 he1 e2 he2 hfst
        rcases Finset.mem_image.mp he1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨i2, _, rfl⟩
        dsimp only at hfst; subst hfst; rfl
      · intro e1 he1 e2 he2 hsnd
        rcases Finset.mem_image.mp he1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨i2, _, rfl⟩
        dsimp only at hsnd; have := p.injective hsnd; subst this; rfl
      · intro a _; exact ⟨p a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      · intro b _; exact ⟨p.symm b, Finset.mem_image.mpr ⟨p.symm b, Finset.mem_univ _, by simp⟩⟩⟩)
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Subtype.ext; apply Prod.ext
    · ext r
      simp only [bState, s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro hlt hno
      exact hno (p ⟨n - 1 - r.1, by omega⟩) (Finset.mem_image.mpr ⟨⟨n - 1 - r.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    · ext r
      simp only [bState, s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro hlt hno
      exact hno (p.symm ⟨n - 1 - r.1, by omega⟩)
        (Finset.mem_image.mpr ⟨p.symm ⟨n - 1 - r.1, by omega⟩, Finset.mem_univ _, by simp⟩)
  · intro p1 _ p2 _ hEq
    have hset : Finset.univ.image (fun i : Fin n => (i, p1 i)) =
        Finset.univ.image (fun i : Fin n => (i, p2 i)) := congrArg Subtype.val hEq
    ext i
    have hm : (i, p1 i) ∈ Finset.univ.image (fun j : Fin n => (j, p2 j)) := by
      rw [← hset]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    simp only [Prod.mk.injEq] at hj
    rw [← hj.2, hj.1]
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    -- Every a : Fin n has a unique partner b with (a, b) ∈ E.1, and vice versa
    have hL : ∀ a : Fin n, ∃ b : Fin n, (a, b) ∈ E.1 := by
      intro a
      by_cases hlt : a.1 + k < n
      · exact E.2.2.2.2.1 a hlt
      · by_contra hno; push Not at hno
        have hmem : (⟨n - 1 - a.1, by omega⟩ : Fin k) ∈ (bState E).1.1 := by
          simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          intro b
          have : (⟨n - 1 - (n - 1 - a.1), by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
          rw [this]; exact hno b
        rw [hE] at hmem; exact Finset.notMem_empty _ hmem
    have hR : ∀ b : Fin n, ∃ a : Fin n, (a, b) ∈ E.1 := by
      intro b
      by_cases hlt : b.1 + k < n
      · exact E.2.2.2.2.2 b hlt
      · by_contra hno; push Not at hno
        have hmem : (⟨n - 1 - b.1, by omega⟩ : Fin k) ∈ (bState E).1.2 := by
          simp only [bState, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          intro a
          have : (⟨n - 1 - (n - 1 - b.1), by omega⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
          rw [this]; exact hno a
        rw [hE] at hmem; exact Finset.notMem_empty _ hmem
    classical
    let p : Equiv.Perm (Fin n) :=
      { toFun := fun a => (hL a).choose
        invFun := fun b => (hR b).choose
        left_inv := fun a => by
          have h := E.2.2.2.1 _ (hR (hL a).choose).choose_spec _ (hL a).choose_spec rfl
          exact congrArg Prod.fst h
        right_inv := fun b => by
          have h := E.2.2.1 _ (hL (hR b).choose).choose_spec _ (hR b).choose_spec rfl
          exact congrArg Prod.snd h }
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have h := E.2.1 (i, p i) (hL i).choose_spec
      dsimp only at h
      have hne : (p i : ℤ) - (i : ℤ) ≠ 0 := by
        intro h0; exact h.1 (Fin.ext (by omega)).symm
      refine ⟨by omega, ?_⟩
      rw [← Int.natAbs_neg]; simpa [neg_sub] using h.2
    · apply Subtype.ext; ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨i, rfl, rfl⟩; exact (hL i).choose_spec
      · intro hab
        refine ⟨a, rfl, ?_⟩
        exact congrArg Prod.snd (E.2.2.1 _ (hL a).choose_spec _ hab rfl)

/-! ### Part 6: Cayley-Hamilton yields the order-`orderA005317 k` linear recurrence -/

private lemma exists_recurrence_of_matrix {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℤ) (o0 : α) (hdet : Q.det ≠ 0) (d : ℕ) (hd_eq : Fintype.card α = d) :
    ∃ c : Fin d → ℤ,
      (∃ h0 : 0 < d, c ⟨0, h0⟩ ≠ 0) ∧
      ∀ n : ℕ, (Q ^ (n + d)) o0 o0 = ∑ j : Fin d, c j * (Q ^ (n + j.1)) o0 o0 := by
  have hd_pos : 0 < d := by
    rw [← hd_eq]; exact Fintype.card_pos_iff.mpr ⟨o0⟩
  let P : Polynomial ℤ := Q.charpoly
  have hP_mon : P.Monic := Matrix.charpoly_monic Q
  have hP_deg : P.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim Q, hd_eq]
  have hP_eval0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hdet0 : P.eval 0 = (-Q).det := by
      dsimp only [P]
      rw [Matrix.charpoly]
      have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) (Matrix.charmatrix Q)
      change (Polynomial.evalRingHom (0 : ℤ)) (Matrix.charmatrix Q).det = (-Q).det
      rw [hmap]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.neg_apply,
        map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      split_ifs <;> simp
    rw [hdet0, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hCH : Polynomial.aeval Q P = 0 := Matrix.aeval_self_charpoly Q
  have hQpow : Q ^ d = ∑ j : Fin d, (-P.coeff j.1) • Q ^ j.1 := by
    have hsum := Polynomial.aeval_eq_sum_range (p := P) (x := Q)
    have hlead : P.coeff d = 1 := hP_deg ▸ hP_mon.coeff_natDegree
    rw [hCH, hP_deg, Finset.sum_range_succ, hlead, one_smul] at hsum
    have hfin : ∑ i ∈ Finset.range d, P.coeff i • Q ^ i = ∑ j : Fin d, P.coeff j.1 • Q ^ j.1 :=
      (Fin.sum_univ_eq_sum_range (fun i => P.coeff i • Q ^ i) d).symm
    rw [hfin] at hsum
    have hneg : Q ^ d = -(∑ j : Fin d, P.coeff j.1 • Q ^ j.1) :=
      eq_neg_of_add_eq_zero_right hsum.symm
    rw [hneg, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp
  refine ⟨fun j => -P.coeff j.1, ⟨hd_pos, neg_ne_zero.mpr hP_eval0⟩, ?_⟩
  intro n
  have hmat : Q ^ (n + d) = ∑ j : Fin d, (-P.coeff j.1) • Q ^ (n + j.1) := by
    rw [pow_add, hQpow, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul, ← pow_add]
  have hentry := congrArg (fun M : Matrix α α ℤ => M o0 o0) hmat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  exact hentry

private lemma main_proof :
    ∀ k : ℕ, 0 < k →
      ∃ c : Fin (orderA005317 k) → ℤ,
        (∃ h0 : 0 < orderA005317 k, c ⟨0, h0⟩ ≠ 0) ∧
        ∀ n : ℕ, (dispPermCount (n + orderA005317 k) k : ℤ) =
          ∑ j : Fin (orderA005317 k), c j * (dispPermCount (n + j.1) k : ℤ) := by
  intro k hk
  rcases exists_recurrence_of_matrix (Qmat k hk) (Quotient.mk (tauSetoid k) (s0 k))
      (det_Qmat_ne_zero hk) (orderA005317 k) (card_orb k) with ⟨c, hc0, hrec⟩
  refine ⟨c, hc0, ?_⟩
  intro n
  rw [dispPermCount_eq_Mmat_pow hk (n + orderA005317 k), ← Qmat_pow_s0 hk (n + orderA005317 k),
    hrec n]
  apply Finset.sum_congr rfl; intro j _
  rw [dispPermCount_eq_Mmat_pow hk (n + j.1), ← Qmat_pow_s0 hk (n + j.1)]

end OMA.A259776Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a259776.main :=
  OMA.A259776Proof.main_proof
