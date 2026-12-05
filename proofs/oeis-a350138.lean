import OMAStatements.S_oeis_a350138

-- Problem: A350138: Number of non-weakly alternating patterns of length n.
-- Statement: statements/oeis-a350138.lean (declaration OMA.S_oeis_a350138.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof of the conjecture of Gus Wiseman (OEIS A350138, Dec 24 2021). AI-assisted (Claude).
--
-- For a property P of sequences of length n that depends only on the relative order of the
-- entries, let `wordsIn P m` be the sequences with values in {1..m} having P, and `sv P k` the
-- number of sequences with value set exactly {1..k} having P.
-- 1. (`shift_card`, n >= 2) Adding 1 at the odd positions (0-indexed) is a bijection from the
--    weakly up/down sequences over {1..m} to the up/down sequences over {1..m+1}.
-- 2. (`wordsIn_card`) #wordsIn P m = sum_k C(m,k) * sv P k: split by the value set S, and move
--    S to {1..|S|} by the order isomorphism.
-- 3. (`binom_inj`, `pascal_sum`) Two sequences with the same binomial sums are equal, so 1 and 2
--    give sv Weak k = sv Strict k + sv Strict (k+1) for every k.
-- 4. (`total`, `weak_eq_two_strict`) The number of patterns with P is sum_{k <= n} sv P k.
--    Summing 3 over k <= n gives #weakly up/down = 2 * #up/down for n >= 2 (the two boundary
--    terms sv Strict 0 and sv Strict (n+1) vanish). This is the conjecture of A350354.
-- 5. (`compl_card`, `total_congr`) w -> m + 1 - w exchanges up/down and down/up sequences over
--    {1..m}, so by 2 and 3 the two kinds of patterns are equinumerous.
-- 6. (`alt_eq_weak`) For n >= 2 an alternating pattern is up/down or down/up and not both, so
--    #alternating = 2 * #up/down = #weakly up/down. For n <= 1 every sequence has all three
--    properties.
-- 7. (`weakDownUp_eq_weakUpDown`, `neg_congr`) The same complement exchanges the two weak
--    directions, and equal counts inside the finite set of all patterns have equal complements.

namespace OMA.P_oeis_a350138

open OMA.S_oeis_a350138

variable {n : ℕ}

/-- The property depends only on the relative order of the entries. -/
def Inv (P : (Fin n → ℕ) → Prop) : Prop :=
  ∀ w w' : Fin n → ℕ, (∀ i j, w i < w j ↔ w' i < w' j) → P w → P w'

open Classical in
/-- Sequences with values in `{1..m}` having `P`. -/
noncomputable def wordsIn (P : (Fin n → ℕ) → Prop) (m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 m)).filter P

open Classical in
/-- Sequences with value set exactly `S` having `P`. -/
noncomputable def wordsOn (P : (Fin n → ℕ) → Prop) (S : Finset ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => S)).filter (fun w => Finset.univ.image w = S ∧ P w)

/-- Number of sequences with value set exactly `{1..k}` having `P`. -/
noncomputable def sv (P : (Fin n → ℕ) → Prop) (k : ℕ) : ℕ := (wordsOn P (Finset.Icc 1 k)).card

lemma mem_wordsIn (P : (Fin n → ℕ) → Prop) (m : ℕ) (w : Fin n → ℕ) :
    w ∈ wordsIn P m ↔ (∀ i, 1 ≤ w i ∧ w i ≤ m) ∧ P w := by
  simp [wordsIn, Fintype.mem_piFinset]

lemma mem_wordsOn (P : (Fin n → ℕ) → Prop) (S : Finset ℕ) (w : Fin n → ℕ) :
    w ∈ wordsOn P S ↔ (∀ i, w i ∈ S) ∧ Finset.univ.image w = S ∧ P w := by
  simp [wordsOn, Fintype.mem_piFinset]

lemma exists_tr (S T : Finset ℕ) (h : S.card = T.card) :
    ∃ tr : ℕ → ℕ, (∀ v ∈ S, tr v ∈ T) ∧ (∀ t ∈ T, ∃ v ∈ S, tr v = t) ∧
      (∀ v ∈ S, ∀ v' ∈ S, (tr v < tr v' ↔ v < v')) := by
  let e : S ≃o T := (S.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin h.symm)
  refine ⟨fun v => if hv : v ∈ S then (e ⟨v, hv⟩ : ℕ) else 0, ?_, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    exact (e ⟨v, hv⟩).2
  · intro t ht
    refine ⟨(e.symm ⟨t, ht⟩ : ℕ), (e.symm ⟨t, ht⟩).2, ?_⟩
    simp
  · intro v hv v' hv'
    simp only [dif_pos hv, dif_pos hv']
    rw [Subtype.coe_lt_coe, e.lt_iff_lt]
    exact Subtype.mk_lt_mk

lemma wordsOn_card_le {P : (Fin n → ℕ) → Prop} (hP : Inv P) (S T : Finset ℕ)
    (h : S.card = T.card) : (wordsOn P S).card ≤ (wordsOn P T).card := by
  obtain ⟨tr, h1, h2, h3⟩ := exists_tr S T h
  apply Finset.card_le_card_of_injOn (fun w => fun i => tr (w i))
  · intro w hw
    have hw' := (mem_wordsOn P S w).1 hw
    obtain ⟨hwS, him, hPw⟩ := hw'
    refine (mem_wordsOn P T _).2
      ⟨fun i => h1 _ (hwS i), ?_, hP w _ (fun i j => (h3 _ (hwS i) _ (hwS j)).symm) hPw⟩
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact h1 _ (hwS i)
    · intro ht
      obtain ⟨v, hv, rfl⟩ := h2 t ht
      rw [← him] at hv
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv
      exact ⟨i, by rw [hi]⟩
  · intro w hw w' hw' heq
    have hwS := ((mem_wordsOn P S w).1 hw).1
    have hwS' := ((mem_wordsOn P S w').1 hw').1
    funext i
    have hi : tr (w i) = tr (w' i) := congrFun heq i
    rcases lt_trichotomy (w i) (w' i) with hlt | he | hlt
    · have := (h3 _ (hwS i) _ (hwS' i)).2 hlt
      omega
    · exact he
    · have := (h3 _ (hwS' i) _ (hwS i)).2 hlt
      omega

lemma wordsOn_card {P : (Fin n → ℕ) → Prop} (hP : Inv P) (S : Finset ℕ) :
    (wordsOn P S).card = sv P S.card := by
  have h : S.card = (Finset.Icc 1 S.card).card := by simp
  exact le_antisymm (wordsOn_card_le hP _ _ h) (wordsOn_card_le hP _ _ h.symm)

lemma wordsIn_card {P : (Fin n → ℕ) → Prop} (hP : Inv P) (m : ℕ) :
    (wordsIn P m).card = ∑ k ∈ Finset.range (m + 1), m.choose k * sv P k := by
  classical
  have h1 : (wordsIn P m).card =
      ∑ S ∈ (Finset.Icc 1 m).powerset,
        ((wordsIn P m).filter (fun w => Finset.univ.image w = S)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro w hw
    have hw' := ((mem_wordsIn P m w).1 hw).1
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_Icc.2 (hw' i)
  have h2 : ∀ S ∈ (Finset.Icc 1 m).powerset,
      ((wordsIn P m).filter (fun w => Finset.univ.image w = S)).card = sv P S.card := by
    intro S hS
    rw [← wordsOn_card hP S]
    congr 1
    ext w
    simp only [Finset.mem_filter, mem_wordsIn, mem_wordsOn]
    have hS' := Finset.mem_powerset.1 hS
    constructor
    · rintro ⟨⟨_, hPw⟩, him⟩
      refine ⟨fun i => ?_, him, hPw⟩
      rw [← him]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rintro ⟨hwS, him, hPw⟩
      exact ⟨⟨fun i => Finset.mem_Icc.1 (hS' (hwS i)), hPw⟩, him⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card (fun k => sv P k)]
  simp

lemma binom_inj (a b : ℕ → ℕ)
    (h : ∀ m, ∑ k ∈ Finset.range (m + 1), m.choose k * a k =
      ∑ k ∈ Finset.range (m + 1), m.choose k * b k) : ∀ k, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := h k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, one_mul, one_mul] at h1
    have h2 : ∑ x ∈ Finset.range k, k.choose x * a x = ∑ x ∈ Finset.range k, k.choose x * b x :=
      Finset.sum_congr rfl (fun x hx => by rw [ih x (Finset.mem_range.1 hx)])
    omega

lemma pascal_sum (u : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * u k =
      ∑ k ∈ Finset.range (m + 1), m.choose k * (u k + u (k + 1)) := by
  have h1 : ∑ k ∈ Finset.range (m + 1), m.choose k * u k =
      ∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * u (k + 1) + u 0 := by
    rw [Finset.sum_range_succ' (fun k => m.choose k * u k) m,
      Finset.sum_range_succ (fun k => m.choose (k + 1) * u (k + 1)) m]
    simp
  rw [Finset.sum_range_succ' (fun k => (m + 1).choose k * u k) (m + 1)]
  simp only [Nat.choose_succ_succ', add_mul, mul_add, Finset.sum_add_distrib,
    Nat.choose_zero_right, one_mul]
  omega

lemma sv_zero (hn : 0 < n) (P : (Fin n → ℕ) → Prop) : sv P 0 = 0 := by
  rw [sv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have := ((mem_wordsOn P _ w).1 hw).1 ⟨0, hn⟩
  simp at this

lemma sv_big (P : (Fin n → ℕ) → Prop) (k : ℕ) (hk : n < k) : sv P k = 0 := by
  rw [sv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have him := ((mem_wordsOn P _ w).1 hw).2.1
  have h1 : (Finset.univ.image w).card ≤ n := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := w)
    simpa using this
  rw [him] at h1
  simp at h1
  omega

lemma mem_wordsOn_Icc (P : (Fin n → ℕ) → Prop) (k : ℕ) (w : Fin n → ℕ) :
    w ∈ wordsOn P (Finset.Icc 1 k) ↔
      (∀ v : ℕ, (∃ i : Fin n, w i = v) ↔ 1 ≤ v ∧ v ≤ k) ∧ P w := by
  rw [mem_wordsOn]
  constructor
  · rintro ⟨_, him, hPw⟩
    refine ⟨fun v => ?_, hPw⟩
    rw [← Finset.mem_Icc, ← him]
    simp
  · rintro ⟨hv, hPw⟩
    refine ⟨fun i => Finset.mem_Icc.2 ((hv _).1 ⟨i, rfl⟩), ?_, hPw⟩
    ext v
    rw [Finset.mem_Icc, ← hv v]
    simp

lemma pat_eq (P : (Fin n → ℕ) → Prop) :
    {w : Fin n → ℕ | IsPattern w ∧ P w} =
      ↑((Finset.range (n + 1)).biUnion (fun k => wordsOn P (Finset.Icc 1 k))) := by
  ext w
  simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion,
    Finset.mem_coe, mem_wordsOn_Icc, IsPattern]
  constructor
  · rintro ⟨⟨k, hk⟩, hPw⟩
    by_cases hkn : k < n + 1
    · exact ⟨k, hkn, hk, hPw⟩
    · exfalso
      have h0 : sv P k = 0 := sv_big P k (by omega)
      rw [sv, Finset.card_eq_zero] at h0
      have : w ∈ wordsOn P (Finset.Icc 1 k) := (mem_wordsOn_Icc P k w).2 ⟨hk, hPw⟩
      rw [h0] at this
      simp at this
  · rintro ⟨k, _, hk, hPw⟩
    exact ⟨⟨k, hk⟩, hPw⟩

lemma pat_finite (P : (Fin n → ℕ) → Prop) : {w : Fin n → ℕ | IsPattern w ∧ P w}.Finite := by
  rw [pat_eq]
  exact Finset.finite_toSet _

lemma total (P : (Fin n → ℕ) → Prop) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ P w} = ∑ k ∈ Finset.range (n + 1), sv P k := by
  classical
  rw [pat_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · rfl
  · intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    have h1 := ((mem_wordsOn P _ w).1 hw).2.1
    have h2 := ((mem_wordsOn P _ w).1 hw').2.1
    have h3 : (Finset.Icc 1 k).card = (Finset.Icc 1 k').card := by rw [← h1, ← h2]
    simp at h3
    exact hkk' h3

lemma inv_upDown : Inv (IsUpDown (n := n)) := by
  intro w w' h hw i j hij
  exact ⟨fun he => (h i j).1 ((hw i j hij).1 he), fun ho => (h j i).1 ((hw i j hij).2 ho)⟩

lemma inv_weaklyUpDown : Inv (IsWeaklyUpDown (n := n)) := by
  intro w w' h hw i j hij
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · have h1 := (hw i j hij).1 he
    by_contra hc
    have := (h j i).2 (not_le.1 hc)
    omega
  · have h1 := (hw i j hij).2 ho
    by_contra hc
    have := (h i j).2 (not_le.1 hc)
    omega

lemma shift_card (hn : 2 ≤ n) (m : ℕ) :
    (wordsIn (IsWeaklyUpDown (n := n)) m).card = (wordsIn (IsUpDown (n := n)) (m + 1)).card := by
  apply Finset.card_nbij' (fun (w : Fin n → ℕ) (i : Fin n) => w i + (i : ℕ) % 2)
    (fun (z : Fin n → ℕ) (i : Fin n) => z i - (i : ℕ) % 2)
  · intro w hw
    obtain ⟨hr, hud⟩ := (mem_wordsIn _ m w).1 (Finset.mem_coe.1 hw)
    refine Finset.mem_coe.2 <| (mem_wordsIn _ (m + 1) _).2 ⟨fun i => ?_, ?_⟩
    · have := hr i
      beta_reduce
      omega
    · intro i j hij
      have := hud i j hij
      simp only [Nat.even_iff, Nat.odd_iff] at this ⊢
      omega
  · intro z hz
    obtain ⟨hr, hud⟩ := (mem_wordsIn _ (m + 1) z).1 (Finset.mem_coe.1 hz)
    have hodd : ∀ i : Fin n, (i : ℕ) % 2 = 1 → 2 ≤ z i := by
      intro i hi
      have h1 := hud ⟨(i : ℕ) - 1, by omega⟩ i (by simp only; omega)
      have h2 := hr ⟨(i : ℕ) - 1, by omega⟩
      simp only [Nat.even_iff, Nat.odd_iff] at h1
      omega
    have heven : ∀ i : Fin n, (i : ℕ) % 2 = 0 → z i ≤ m := by
      intro i hi
      by_cases hlast : (i : ℕ) + 1 < n
      · have h1 := hud i ⟨(i : ℕ) + 1, hlast⟩ rfl
        have h2 := hr ⟨(i : ℕ) + 1, hlast⟩
        simp only [Nat.even_iff, Nat.odd_iff] at h1
        omega
      · have hi2 := i.2
        have h1 := hud ⟨(i : ℕ) - 1, by omega⟩ i (by simp only; omega)
        have h2 := hr ⟨(i : ℕ) - 1, by omega⟩
        simp only [Nat.even_iff, Nat.odd_iff] at h1
        omega
    refine Finset.mem_coe.2 <| (mem_wordsIn _ m _).2 ⟨fun i => ?_, ?_⟩
    · have := hr i
      have := hodd i
      have := heven i
      beta_reduce
      omega
    · intro i j hij
      have := hud i j hij
      have := hodd i
      have := hodd j
      simp only [Nat.even_iff, Nat.odd_iff] at *
      omega
  · intro w _
    funext i
    simp
  · intro z hz
    obtain ⟨hr, _⟩ := (mem_wordsIn _ (m + 1) z).1 (Finset.mem_coe.1 hz)
    funext i
    have := hr i
    simp only
    omega

lemma weak_eq_two_strict (hn : 2 ≤ n) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} =
      2 * Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w} := by
  have key : ∀ k, sv (IsWeaklyUpDown (n := n)) k =
      sv (IsUpDown (n := n)) k + sv (IsUpDown (n := n)) (k + 1) :=
    binom_inj _ (fun k => sv (IsUpDown (n := n)) k + sv (IsUpDown (n := n)) (k + 1)) (fun m => by
      rw [← wordsIn_card inv_weaklyUpDown m, shift_card hn m, wordsIn_card inv_upDown (m + 1),
        pascal_sum])
  rw [total, total, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib]
  have h1 := Finset.sum_range_succ' (fun k => sv (IsUpDown (n := n)) k) (n + 1)
  have h2 := Finset.sum_range_succ (fun k => sv (IsUpDown (n := n)) k) (n + 1)
  have h3 := sv_zero (by omega : 0 < n) (IsUpDown (n := n))
  have h4 := sv_big (IsUpDown (n := n)) (n + 1) (by omega)
  omega


/-! ### Down/up, by the complement `w ↦ m + 1 - w` -/

lemma inv_downUp : Inv (IsDownUp (n := n)) := by
  intro w w' h hw i j hij
  exact ⟨fun he => (h j i).1 ((hw i j hij).1 he), fun ho => (h i j).1 ((hw i j hij).2 ho)⟩

lemma total_congr {P Q : (Fin n → ℕ) → Prop} (hP : Inv P) (hQ : Inv Q)
    (h : ∀ m, (wordsIn P m).card = (wordsIn Q m).card) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ P w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ Q w} := by
  have key : ∀ k, sv P k = sv Q k :=
    binom_inj _ _ (fun m => by rw [← wordsIn_card hP m, h m, wordsIn_card hQ m])
  rw [total, total]
  exact Finset.sum_congr rfl (fun k _ => key k)

lemma compl_card {P Q : (Fin n → ℕ) → Prop}
    (h1 : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i, 1 ≤ w i ∧ w i ≤ m) → P w → Q (fun i => m + 1 - w i))
    (h2 : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i, 1 ≤ w i ∧ w i ≤ m) → Q w → P (fun i => m + 1 - w i))
    (m : ℕ) : (wordsIn P m).card = (wordsIn Q m).card := by
  apply Finset.card_nbij' (fun (w : Fin n → ℕ) (i : Fin n) => m + 1 - w i)
    (fun (w : Fin n → ℕ) (i : Fin n) => m + 1 - w i)
  · intro w hw
    obtain ⟨hr, hp⟩ := (mem_wordsIn _ m w).1 (Finset.mem_coe.1 hw)
    refine Finset.mem_coe.2 <| (mem_wordsIn _ m _).2 ⟨fun i => ?_, h1 m w hr hp⟩
    have := hr i
    beta_reduce
    omega
  · intro w hw
    obtain ⟨hr, hp⟩ := (mem_wordsIn _ m w).1 (Finset.mem_coe.1 hw)
    refine Finset.mem_coe.2 <| (mem_wordsIn _ m _).2 ⟨fun i => ?_, h2 m w hr hp⟩
    have := hr i
    beta_reduce
    omega
  · intro w hw
    obtain ⟨hr, _⟩ := (mem_wordsIn _ m w).1 (Finset.mem_coe.1 hw)
    funext i
    have := hr i
    simp only
    omega
  · intro w hw
    obtain ⟨hr, _⟩ := (mem_wordsIn _ m w).1 (Finset.mem_coe.1 hw)
    funext i
    have := hr i
    simp only
    omega

lemma flip_du (m : ℕ) (w : Fin n → ℕ) (hr : ∀ i, 1 ≤ w i ∧ w i ≤ m) (hw : IsDownUp w) :
    IsUpDown (fun i => m + 1 - w i) := by
  intro i j hij
  have := hw i j hij
  have := hr i
  have := hr j
  simp only [Nat.even_iff, Nat.odd_iff] at *
  omega

lemma flip_ud (m : ℕ) (w : Fin n → ℕ) (hr : ∀ i, 1 ≤ w i ∧ w i ≤ m) (hw : IsUpDown w) :
    IsDownUp (fun i => m + 1 - w i) := by
  intro i j hij
  have := hw i j hij
  have := hr i
  have := hr j
  simp only [Nat.even_iff, Nat.odd_iff] at *
  omega

lemma downUp_eq_upDown :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsDownUp w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w} :=
  total_congr inv_downUp inv_upDown (compl_card flip_du flip_ud)

/-- A345194 (the conjecture of that entry): alternating patterns and weakly up/down patterns are
equinumerous, for every length. -/
lemma alt_eq_weak :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsAlternating w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} := by
  by_cases hn : 2 ≤ n
  · have hU : {w : Fin n → ℕ | IsPattern w ∧ IsAlternating w} =
        {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w} ∪ {w : Fin n → ℕ | IsPattern w ∧ IsDownUp w} := by
      ext w
      show (IsPattern w ∧ (IsUpDown w ∨ IsDownUp w)) ↔
        ((IsPattern w ∧ IsUpDown w) ∨ (IsPattern w ∧ IsDownUp w))
      tauto
    have hdisj : Disjoint {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w}
        {w : Fin n → ℕ | IsPattern w ∧ IsDownUp w} := by
      rw [Set.disjoint_left]
      intro w hu hd
      have h1 := (hu.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).1 ⟨0, rfl⟩
      have h2 := (hd.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).1 ⟨0, rfl⟩
      exact absurd h1 (not_lt.2 h2.le)
    rw [hU, Set.ncard_union_eq hdisj (pat_finite _) (pat_finite _), weak_eq_two_strict hn,
      downUp_eq_upDown]
    omega
  · have hv : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → False := by
      intro i j hij
      have := i.2
      have := j.2
      omega
    congr 1
    ext w
    show (IsPattern w ∧ IsAlternating w) ↔ (IsPattern w ∧ IsWeaklyUpDown w)
    exact ⟨fun h => ⟨h.1, fun i j hij => (hv i j hij).elim⟩,
      fun h => ⟨h.1, Or.inl (fun i j hij => (hv i j hij).elim)⟩⟩

/-! ### The weak down/up direction and the complements inside the set of all patterns -/

lemma inv_weaklyDownUp : Inv (IsWeaklyDownUp (n := n)) := by
  intro w w' h hw i j hij
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · have h1 := (hw i j hij).1 he
    by_contra hc
    have := (h i j).2 (not_le.1 hc)
    omega
  · have h1 := (hw i j hij).2 ho
    by_contra hc
    have := (h j i).2 (not_le.1 hc)
    omega

lemma flip_wdu (m : ℕ) (w : Fin n → ℕ) (hr : ∀ i, 1 ≤ w i ∧ w i ≤ m) (hw : IsWeaklyDownUp w) :
    IsWeaklyUpDown (fun i => m + 1 - w i) := by
  intro i j hij
  have := hw i j hij
  have := hr i
  have := hr j
  simp only [Nat.even_iff, Nat.odd_iff] at *
  omega

lemma flip_wud (m : ℕ) (w : Fin n → ℕ) (hr : ∀ i, 1 ≤ w i ∧ w i ≤ m) (hw : IsWeaklyUpDown w) :
    IsWeaklyDownUp (fun i => m + 1 - w i) := by
  intro i j hij
  have := hw i j hij
  have := hr i
  have := hr j
  simp only [Nat.even_iff, Nat.odd_iff] at *
  omega

lemma weakDownUp_eq_weakUpDown :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyDownUp w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} :=
  total_congr inv_weaklyDownUp inv_weaklyUpDown (compl_card flip_wdu flip_wud)

lemma split_card (P : (Fin n → ℕ) → Prop) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ P w} +
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ P w} = Set.ncard {w : Fin n → ℕ | IsPattern w} := by
  have hdisj : Disjoint {w : Fin n → ℕ | IsPattern w ∧ P w}
      {w : Fin n → ℕ | IsPattern w ∧ ¬ P w} := by
    rw [Set.disjoint_left]
    intro w h1 h2
    exact h2.2 h1.2
  have hU : {w : Fin n → ℕ | IsPattern w ∧ P w} ∪ {w : Fin n → ℕ | IsPattern w ∧ ¬ P w} =
      {w : Fin n → ℕ | IsPattern w} := by
    ext w
    show ((IsPattern w ∧ P w) ∨ (IsPattern w ∧ ¬ P w)) ↔ IsPattern w
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      by_cases hp : P w
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩
  rw [← hU]
  exact (Set.ncard_union_eq hdisj (pat_finite P) (pat_finite (fun w => ¬ P w))).symm

lemma neg_congr (P Q : (Fin n → ℕ) → Prop)
    (h : Set.ncard {w : Fin n → ℕ | IsPattern w ∧ P w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ Q w}) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ P w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ Q w} := by
  have h1 := split_card P
  have h2 := split_card Q
  omega

lemma nonAlt_eq_nonWeakUp :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyUpDown w} :=
  neg_congr _ _ alt_eq_weak

lemma nonAlt_eq_nonWeakDown :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyDownUp w} :=
  neg_congr _ _ (alt_eq_weak.trans weakDownUp_eq_weakUpDown.symm)

end OMA.P_oeis_a350138

theorem OMA.solution : type_of% @OMA.S_oeis_a350138.main := by
  intro n
  exact ⟨OMA.P_oeis_a350138.nonAlt_eq_nonWeakUp.symm, OMA.P_oeis_a350138.nonAlt_eq_nonWeakDown.symm⟩
