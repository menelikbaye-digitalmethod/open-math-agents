import OMAStatements.S_mo_179206

/-!
Proof of MathOverflow 179206:
The maximum total revenue of `M` sequential auctions over `N` bidders with non-negative
valuations `v i j ≥ 0` equals the maximum weight of a bipartite matching between bidders
and items.
-/

namespace OMA.Proof_mo_179206

open OMA.S_mo_179206

/-- A bipartite matching restricted to subsets `A` of bidders and `B` of items. -/
private def IsMatchingOn {N M : ℕ} (A : Finset (Fin N)) (B : Finset (Fin M))
    (X : Finset (Fin N × Fin M)) : Prop :=
  IsMatching X ∧ ∀ p ∈ X, p.1 ∈ A ∧ p.2 ∈ B

/-- `X` is a maximum-weight bipartite matching restricted to `(A, B)`. -/
private def IsMaxMatchingOn {N M : ℕ} (A : Finset (Fin N)) (B : Finset (Fin M))
    (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) : Prop :=
  IsMatchingOn A B X ∧ ∀ Y : Finset (Fin N × Fin M), IsMatchingOn A B Y →
    matchingWeight v Y ≤ matchingWeight v X

/-- Sequential validity of a winner assignment `win` along a list `L` of items,
starting from active bidder set `A`. -/
private def ValidRunSeq {N M : ℕ} (v : Fin N → Fin M → ℝ) (A : Finset (Fin N)) :
    List (Fin M) → (Fin M → Option (Fin N)) → Prop
  | [], _ => True
  | j :: js, win =>
      (match win j with
      | none => A = ∅
      | some w => w ∈ A ∧ ∀ i ∈ A, v i j ≤ v w j) ∧
      ValidRunSeq v (match win j with | none => A | some w => A.erase w) js win

private lemma exists_max_matching {N M : ℕ} (v : Fin N → Fin M → ℝ) :
    ∃ X : Finset (Fin N × Fin M), IsMaxMatching v X := by
  classical
  let S : Finset (Finset (Fin N × Fin M)) := Finset.univ.filter IsMatching
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsMatching]⟩⟩
  obtain ⟨X, hXS, hXmax⟩ := S.exists_max_image (matchingWeight v) hne
  refine ⟨X, (Finset.mem_filter.mp hXS).2, fun Y hY => ?_⟩
  exact hXmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)

private lemma upper_bound {N M : ℕ} (v : Fin N → Fin M → ℝ)
    {X : Finset (Fin N × Fin M)} (hMax : IsMaxMatching v X)
    (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N))
    (hRun : ValidAuctionRun v σ winners) :
    auctionRevenue v σ winners ≤ matchingWeight v X := by
  classical
  let f : Fin M → Finset (Fin N × Fin M) := fun t =>
    match winners t with
    | none => ∅
    | some w => {(w, σ t)}
  let Y : Finset (Fin N × Fin M) := Finset.univ.biUnion f
  have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) f := by
    intro s _ t _ hst
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hps hpt
    cases hs : winners s <;> cases ht : winners t
    · simp [f, hs] at hps
    · simp [f, hs] at hps
    · simp [f, ht] at hpt
    · simp only [f, hs, ht, Finset.mem_singleton] at hps hpt
      have hσ : σ s = σ t := congrArg Prod.snd (hps.symm.trans hpt)
      exact hst (σ.injective hσ)
  have hYmatch : IsMatching Y := by
    constructor
    · intro a ha b hb hab
      rw [Finset.mem_biUnion] at ha hb
      obtain ⟨s, _, has⟩ := ha
      obtain ⟨t, _, hbt⟩ := hb
      cases hs : winners s <;> simp [f, hs] at has
      cases ht : winners t <;> simp [f, ht] at hbt
      subst has hbt
      rcases lt_trichotomy s t with hst | rfl | hts
      · have hrt := hRun t
        simp only [ht] at hrt
        exact absurd (hs ▸ congrArg some hab) (hrt.1 s hst)
      · rw [hs] at ht
        cases ht
        rfl
      · have hrs := hRun s
        simp only [hs] at hrs
        exact absurd (ht ▸ congrArg some hab.symm) (hrs.1 t hts)
    · intro a ha b hb hab
      rw [Finset.mem_biUnion] at ha hb
      obtain ⟨s, _, has⟩ := ha
      obtain ⟨t, _, hbt⟩ := hb
      cases hs : winners s <;> simp [f, hs] at has
      cases ht : winners t <;> simp [f, ht] at hbt
      subst has hbt
      have hst : s = t := σ.injective hab
      subst hst
      rw [hs] at ht
      cases ht
      rfl
  have hWeight : matchingWeight v Y = auctionRevenue v σ winners := by
    unfold matchingWeight auctionRevenue
    rw [Finset.sum_biUnion (fun s _ t _ hst => hDisj (Finset.mem_univ s) (Finset.mem_univ t) hst)]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases ht : winners t <;> simp [f, ht]
  rw [← hWeight]
  exact hMax.2 Y hYmatch

private lemma cycle_gives_strict_winner {N M : ℕ} {A : Finset (Fin N)} {B : Finset (Fin M)}
    {v : Fin N → Fin M → ℝ} {X : Finset (Fin N × Fin M)}
    (hMax : IsMaxMatchingOn A B v X) (hXne : X.Nonempty) :
    ∃ p ∈ X, ∀ i ∈ A, v i p.2 ≤ v p.1 p.2 := by
  classical
  by_contra hAll
  push Not at hAll
  have hStep : ∀ p : Fin N × Fin M, p ∈ X → ∃ q ∈ X, v p.1 p.2 < v q.1 p.2 := by
    intro p hp
    obtain ⟨i, hiA, hiLt⟩ := hAll p hp
    by_cases hiMatched : ∃ q ∈ X, q.1 = i
    · obtain ⟨q, hqX, hq1⟩ := hiMatched
      exact ⟨q, hqX, hq1 ▸ hiLt⟩
    · exfalso
      let Y := insert (i, p.2) (X.erase p)
      have hY : IsMatchingOn A B Y := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a ha b hb hab
          rw [Finset.mem_insert, Finset.mem_erase] at ha hb
          rcases ha with rfl | ⟨_, haX⟩ <;> rcases hb with rfl | ⟨_, hbX⟩
          · rfl
          · exact absurd hab.symm (fun h => hiMatched ⟨b, hbX, h⟩)
          · exact absurd hab (fun h => hiMatched ⟨a, haX, h⟩)
          · exact hMax.1.1.1 a haX b hbX hab
        · intro a ha b hb hab
          rw [Finset.mem_insert, Finset.mem_erase] at ha hb
          rcases ha with rfl | ⟨hne, haX⟩ <;> rcases hb with rfl | ⟨hne', hbX⟩
          · rfl
          · exact absurd (hMax.1.1.2 b hbX p hp hab.symm) hne'
          · exact absurd (hMax.1.1.2 a haX p hp hab) hne
          · exact hMax.1.1.2 a haX b hbX hab
        · intro q hq
          rw [Finset.mem_insert, Finset.mem_erase] at hq
          rcases hq with rfl | ⟨_, hqX⟩
          · exact ⟨hiA, (hMax.1.2 p hp).2⟩
          · exact hMax.1.2 q hqX
      have hNotMem : (i, p.2) ∉ X.erase p := by
        intro hmem
        exact hiMatched ⟨(i, p.2), (Finset.mem_erase.mp hmem).2, rfl⟩
      have hWt : matchingWeight v Y = matchingWeight v X - v p.1 p.2 + v i p.2 := by
        unfold matchingWeight
        rw [Finset.sum_insert hNotMem, Finset.sum_erase_eq_sub hp]
        ring
      have hLe := hMax.2 Y hY
      linarith
  let f : Fin N × Fin M → Fin N × Fin M := fun p =>
    if hp : p ∈ X then Classical.choose (hStep p hp) else p
  have hf_mem : ∀ {p}, p ∈ X → f p ∈ X := fun {p} hp => by
    simp only [f, dif_pos hp]
    exact (Classical.choose_spec (hStep p hp)).1
  have hf_lt : ∀ {p}, p ∈ X → v p.1 p.2 < v (f p).1 p.2 := fun {p} hp => by
    simp only [f, dif_pos hp]
    exact (Classical.choose_spec (hStep p hp)).2
  have hf_iter_mem : ∀ k : ℕ, ∀ {p}, p ∈ X → (f^[k]) p ∈ X := by
    intro k p hp
    induction k generalizing p with
    | zero => exact hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hf_mem (ih hp)
  obtain ⟨p₀, hp₀⟩ := hXne
  have hExCycle : ∃ r : ℕ, 0 < r ∧ ∃ q ∈ X, (f^[r]) q = q := by
    let g : ℕ → Fin N × Fin M := fun k => (f^[k]) p₀
    have hMaps : ∀ k ∈ Finset.range (X.card + 1), g k ∈ X :=
      fun k _ => hf_iter_mem k hp₀
    have hCard : X.card < (Finset.range (X.card + 1)).card := by
      rw [Finset.card_range]; omega
    obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCard hMaps
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, g a, hf_iter_mem a hp₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq.symm
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, g b, hf_iter_mem b hp₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      exact heq
  let r := Nat.find hExCycle
  have hr_spec : 0 < r ∧ ∃ q ∈ X, (f^[r]) q = q := Nat.find_spec hExCycle
  have hr_pos : 0 < r := hr_spec.1
  obtain ⟨q₀, hq₀X, hq₀Fix⟩ := hr_spec.2
  let c : Fin r → Fin N × Fin M := fun t => (f^[t.1]) q₀
  have hc_mem : ∀ t : Fin r, c t ∈ X := fun t => hf_iter_mem t.1 hq₀X
  have hc_inj : Function.Injective c := by
    intro s t hst
    wlog hle : s.1 ≤ t.1 generalizing s t
    · exact (this hst.symm (le_of_not_ge hle)).symm
    by_cases heq : s.1 = t.1
    · exact Fin.ext heq
    · exfalso
      have hlt : s.1 < t.1 := lt_of_le_of_ne hle heq
      have hsub_pos : 0 < t.1 - s.1 := Nat.sub_pos_of_lt hlt
      have hsub_lt : t.1 - s.1 < r := by omega
      have hfix : (f^[t.1 - s.1]) (c s) = c s := by
        dsimp [c]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact hst.symm
      exact Nat.find_min hExCycle hsub_lt ⟨hsub_pos, c s, hc_mem s, hfix⟩
  let next : Fin r → Fin r := fun t => ⟨(t.1 + 1) % r, Nat.mod_lt _ hr_pos⟩
  have hc_next : ∀ t : Fin r, c (next t) = f (c t) := by
    intro t
    dsimp [c, next]
    by_cases hlast : t.1 + 1 = r
    · simp [hlast, hq₀Fix, ← Function.iterate_succ_apply']
    · have hlt : t.1 + 1 < r := lt_of_le_of_ne t.2 hlast
      rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
  let rot : Fin r → Fin N × Fin M := fun t => ((f (c t)).1, (c t).2)
  have hrot_inj : Function.Injective rot := by
    intro s t hst
    have h2 : (c s).2 = (c t).2 := by simpa [rot] using congrArg Prod.snd hst
    exact hc_inj (hMax.1.1.2 (c s) (hc_mem s) (c t) (hc_mem t) h2)
  let C : Finset (Fin N × Fin M) := Finset.univ.image c
  let R : Finset (Fin N × Fin M) := Finset.univ.image rot
  have hCX : C ⊆ X := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨t, _, rfl⟩ := hp
    exact hc_mem t
  have hC_snd : ∀ p ∈ X \ C, ∀ t : Fin r, p.2 ≠ (c t).2 := by
    intro p hp t h2
    rw [Finset.mem_sdiff] at hp
    have heq : p = c t := hMax.1.1.2 p hp.1 (c t) (hc_mem t) h2
    exact hp.2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)
  have hC_fst : ∀ p ∈ X \ C, ∀ t : Fin r, p.1 ≠ (c t).1 := by
    intro p hp t h1
    rw [Finset.mem_sdiff] at hp
    have heq : p = c t := hMax.1.1.1 p hp.1 (c t) (hc_mem t) h1
    exact hp.2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)
  let Y : Finset (Fin N × Fin M) := (X \ C) ∪ R
  have hDisjYR : Disjoint (X \ C) R := by
    rw [Finset.disjoint_left]
    intro p hpXC hpR
    rw [Finset.mem_image] at hpR
    obtain ⟨t, _, rfl⟩ := hpR
    exact hC_snd _ hpXC t rfl
  have hY : IsMatchingOn A B Y := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with haXC | haR <;> rcases hb with hbXC | hbR
      · exact hMax.1.1.1 a (Finset.mem_sdiff.mp haXC).1 b (Finset.mem_sdiff.mp hbXC).1 hab
      · exfalso
        rw [Finset.mem_image] at hbR
        obtain ⟨t, _, rfl⟩ := hbR
        dsimp [rot] at hab
        rw [← hc_next t] at hab
        exact hC_fst a haXC (next t) hab
      · exfalso
        rw [Finset.mem_image] at haR
        obtain ⟨t, _, rfl⟩ := haR
        dsimp [rot] at hab
        rw [← hc_next t] at hab
        exact hC_fst b hbXC (next t) hab.symm
      · rw [Finset.mem_image] at haR hbR
        obtain ⟨s, _, rfl⟩ := haR
        obtain ⟨t, _, rfl⟩ := hbR
        dsimp [rot] at hab
        rw [← hc_next s, ← hc_next t] at hab
        have hcn : c (next s) = c (next t) :=
          hMax.1.1.1 _ (hc_mem (next s)) _ (hc_mem (next t)) hab
        have hns : next s = next t := hc_inj hcn
        have hst : s = t := by
          apply Fin.ext
          have hmod : (s.1 + 1) % r = (t.1 + 1) % r := congrArg Fin.val hns
          by_cases hs1 : s.1 + 1 = r <;> by_cases ht1 : t.1 + 1 = r
          · omega
          · have hlt : t.1 + 1 < r := lt_of_le_of_ne t.2 ht1
            rw [hs1, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hmod
            omega
          · have hlt : s.1 + 1 < r := lt_of_le_of_ne s.2 hs1
            rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hmod
            omega
          · have hs_lt : s.1 + 1 < r := lt_of_le_of_ne s.2 hs1
            have ht_lt : t.1 + 1 < r := lt_of_le_of_ne t.2 ht1
            rw [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt ht_lt] at hmod
            omega
        rw [hst]
    · intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with haXC | haR <;> rcases hb with hbXC | hbR
      · exact hMax.1.1.2 a (Finset.mem_sdiff.mp haXC).1 b (Finset.mem_sdiff.mp hbXC).1 hab
      · exfalso
        rw [Finset.mem_image] at hbR
        obtain ⟨t, _, rfl⟩ := hbR
        exact hC_snd a haXC t hab
      · exfalso
        rw [Finset.mem_image] at haR
        obtain ⟨t, _, rfl⟩ := haR
        exact hC_snd b hbXC t hab.symm
      · rw [Finset.mem_image] at haR hbR
        obtain ⟨s, _, rfl⟩ := haR
        obtain ⟨t, _, rfl⟩ := hbR
        have hst : s = t := hc_inj (hMax.1.1.2 (c s) (hc_mem s) (c t) (hc_mem t) hab)
        rw [hst]
    · intro p hp
      rw [Finset.mem_union] at hp
      rcases hp with hpXC | hpR
      · exact hMax.1.2 p (Finset.mem_sdiff.mp hpXC).1
      · rw [Finset.mem_image] at hpR
        obtain ⟨t, _, rfl⟩ := hpR
        exact ⟨(hMax.1.2 (f (c t)) (hf_mem (hc_mem t))).1, (hMax.1.2 (c t) (hc_mem t)).2⟩
  have hSumC : matchingWeight v C = ∑ t : Fin r, v (c t).1 (c t).2 := by
    unfold matchingWeight
    rw [Finset.sum_image (fun s _ t _ h => hc_inj h)]
  have hSumR : matchingWeight v R = ∑ t : Fin r, v (f (c t)).1 (c t).2 := by
    unfold matchingWeight
    rw [Finset.sum_image (fun s _ t _ h => hrot_inj h)]
  have hCLtR : matchingWeight v C < matchingWeight v R := by
    rw [hSumC, hSumR]
    have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    exact Finset.sum_lt_sum (fun t _ => (hf_lt (hc_mem t)).le)
      ⟨⟨0, hr_pos⟩, Finset.mem_univ _, hf_lt (hc_mem ⟨0, hr_pos⟩)⟩
  have hSumX : matchingWeight v X = matchingWeight v (X \ C) + matchingWeight v C := by
    unfold matchingWeight
    rw [← Finset.sum_sdiff hCX, add_comm]
  have hSumY : matchingWeight v Y = matchingWeight v (X \ C) + matchingWeight v R := by
    unfold matchingWeight
    exact Finset.sum_union hDisjYR
  have hLe := hMax.2 Y hY
  linarith

private lemma validRunSeq_congr {N M : ℕ} (v : Fin N → Fin M → ℝ)
    (A : Finset (Fin N)) (L : List (Fin M)) (win win' : Fin M → Option (Fin N))
    (hAgree : ∀ k ∈ L, win k = win' k) (hSeq : ValidRunSeq v A L win') :
    ValidRunSeq v A L win := by
  induction L generalizing A with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := hSeq
    have hkwin : win k = win' k := hAgree k List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simpa only [hkwin] using hk
    · rw [hkwin]
      exact ih (match win' k with | none => A | some w => A.erase w)
        (fun m hm => hAgree m (List.mem_cons_of_mem k hm)) hks

private lemma exists_validRunSeq_of_maxMatchingOn {N M : ℕ} (v : Fin N → Fin M → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) :
    ∀ (n : ℕ) (A : Finset (Fin N)) (B : Finset (Fin M)) (X : Finset (Fin N × Fin M)),
      B.card = n → IsMaxMatchingOn A B v X →
      ∃ (L : List (Fin M)) (win : Fin M → Option (Fin N)),
        L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ B) ∧ ValidRunSeq v A L win ∧
        (∑ j ∈ B, match win j with | none => 0 | some w => v w j) = matchingWeight v X := by
  classical
  intro n
  induction n with
  | zero =>
    intro A B X hcard hMax
    have hB : B = ∅ := Finset.card_eq_zero.mp hcard
    subst hB
    have hX : X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact (Finset.notMem_empty p.2) (hMax.1.2 p hp).2
    subst hX
    refine ⟨[], fun _ => none, List.nodup_nil, by simp, trivial, by simp [matchingWeight]⟩
  | succ n ih =>
    intro A B X hcard hMax
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hXne : X.Nonempty
    · obtain ⟨p₀, hp₀X, hp₀Max⟩ := cycle_gives_strict_winner hMax hXne
      obtain ⟨hp₀A, hp₀B⟩ := hMax.1.2 p₀ hp₀X
      let A' := A.erase p₀.1
      let B' := B.erase p₀.2
      let X' := X.erase p₀
      have hB'card : B'.card = n := by
        rw [Finset.card_erase_of_mem hp₀B, hcard]; omega
      have hMax' : IsMaxMatchingOn A' B' v X' := by
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro a ha b hb hab
          exact hMax.1.1.1 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab
        · intro a ha b hb hab
          exact hMax.1.1.2 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab
        · intro q hq
          obtain ⟨hqne, hqX⟩ := Finset.mem_erase.mp hq
          obtain ⟨hqA, hqB⟩ := hMax.1.2 q hqX
          refine ⟨Finset.mem_erase.mpr ⟨fun h => hqne (hMax.1.1.1 q hqX p₀ hp₀X h), hqA⟩,
            Finset.mem_erase.mpr ⟨fun h => hqne (hMax.1.1.2 q hqX p₀ hp₀X h), hqB⟩⟩
        · intro Y hY
          let Y' := insert p₀ Y
          have hY' : IsMatchingOn A B Y' := by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro a ha b hb hab
              rw [Finset.mem_insert] at ha hb
              rcases ha with rfl | haY <;> rcases hb with rfl | hbY
              · rfl
              · exact absurd hab.symm (Finset.mem_erase.mp (hY.2 b hbY).1).1
              · exact absurd hab (Finset.mem_erase.mp (hY.2 a haY).1).1
              · exact hY.1.1 a haY b hbY hab
            · intro a ha b hb hab
              rw [Finset.mem_insert] at ha hb
              rcases ha with rfl | haY <;> rcases hb with rfl | hbY
              · rfl
              · exact absurd hab.symm (Finset.mem_erase.mp (hY.2 b hbY).2).1
              · exact absurd hab (Finset.mem_erase.mp (hY.2 a haY).2).1
              · exact hY.1.2 a haY b hbY hab
            · intro q hq
              rw [Finset.mem_insert] at hq
              rcases hq with rfl | hqY
              · exact ⟨hp₀A, hp₀B⟩
              · exact ⟨Finset.mem_of_mem_erase (hY.2 q hqY).1,
                  Finset.mem_of_mem_erase (hY.2 q hqY).2⟩
          have hp₀NotY : p₀ ∉ Y := fun hmem =>
            (Finset.mem_erase.mp (hY.2 p₀ hmem).1).1 rfl
          have hLe := hMax.2 Y' hY'
          unfold matchingWeight at hLe ⊢
          dsimp [X']
          rw [Finset.sum_insert hp₀NotY] at hLe
          rw [Finset.sum_erase_eq_sub hp₀X]
          linarith
      obtain ⟨L', win', hNodup', hMem', hSeq', hSum'⟩ := ih A' B' X' hB'card hMax'
      let win : Fin M → Option (Fin N) := fun j => if j = p₀.2 then some p₀.1 else win' j
      have hNotMemL' : p₀.2 ∉ L' := by
        rw [hMem']
        exact Finset.notMem_erase p₀.2 B
      have hSeqCongr : ValidRunSeq v A' L' win :=
        validRunSeq_congr v A' L' win win'
          (fun k hk => if_neg (fun heq : k = p₀.2 => hNotMemL' (heq ▸ hk))) hSeq'
      refine ⟨p₀.2 :: L', win, List.nodup_cons.mpr ⟨hNotMemL', hNodup'⟩, ?_, ?_, ?_⟩
      · intro j
        rw [List.mem_cons, hMem', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hjB⟩)
          · exact hp₀B
          · exact hjB
        · intro hjB
          by_cases hj : j = p₀.2
          · exact Or.inl hj
          · exact Or.inr ⟨hj, hjB⟩
      · refine ⟨?_, ?_⟩
        · simp only [win, ↓reduceIte]
          exact ⟨hp₀A, hp₀Max⟩
        · simpa [win, A'] using hSeqCongr
      · have hB_eq : B = insert p₀.2 B' := (Finset.insert_erase hp₀B).symm
        conv_lhs => rw [hB_eq, Finset.sum_insert (Finset.notMem_erase p₀.2 B)]
        have hSumCongr : (∑ j ∈ B', match win j with | none => 0 | some w => v w j) =
            ∑ j ∈ B', match win' j with | none => 0 | some w => v w j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ p₀.2 := (Finset.mem_erase.mp hj).1
          simp [win, hne]
        rw [hSumCongr, hSum']
        simp only [win, ↓reduceIte]
        unfold matchingWeight
        rw [Finset.sum_erase_eq_sub hp₀X]
        ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hXne
      subst hXne
      obtain ⟨j₀, hj₀B⟩ := hBne
      have hv_zero : ∀ i ∈ A, ∀ j ∈ B, v i j = 0 := by
        intro i hiA j hjB
        have hSing : IsMatchingOn A B {(i, j)} := by
          refine ⟨⟨by simp, by simp⟩, by simp [hiA, hjB]⟩
        have hLe := hMax.2 {(i, j)} hSing
        simp [matchingWeight] at hLe
        exact le_antisymm hLe (hv i j)
      let B' := B.erase j₀
      have hB'card : B'.card = n := by
        rw [Finset.card_erase_of_mem hj₀B, hcard]; omega
      by_cases hAne : A.Nonempty
      · obtain ⟨w₀, hw₀A⟩ := hAne
        let A' := A.erase w₀
        have hMax' : IsMaxMatchingOn A' B' v ∅ := by
          refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, fun Y hY => ?_⟩
          have hY_AB : IsMatchingOn A B Y :=
            ⟨hY.1, fun q hq => ⟨Finset.mem_of_mem_erase (hY.2 q hq).1,
              Finset.mem_of_mem_erase (hY.2 q hq).2⟩⟩
          exact hMax.2 Y hY_AB
        obtain ⟨L', win', hNodup', hMem', hSeq', hSum'⟩ := ih A' B' ∅ hB'card hMax'
        let win : Fin M → Option (Fin N) := fun j => if j = j₀ then some w₀ else win' j
        have hNotMemL' : j₀ ∉ L' := by rw [hMem']; exact Finset.notMem_erase j₀ B
        have hSeqCongr : ValidRunSeq v A' L' win :=
          validRunSeq_congr v A' L' win win'
            (fun k hk => if_neg (fun heq : k = j₀ => hNotMemL' (heq ▸ hk))) hSeq'
        refine ⟨j₀ :: L', win, List.nodup_cons.mpr ⟨hNotMemL', hNodup'⟩, ?_, ?_, ?_⟩
        · intro j
          rw [List.mem_cons, hMem', Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hjB⟩)
            · exact hj₀B
            · exact hjB
          · intro hjB
            by_cases hj : j = j₀
            · exact Or.inl hj
            · exact Or.inr ⟨hj, hjB⟩
        · refine ⟨?_, ?_⟩
          · simp only [win, ↓reduceIte]
            refine ⟨hw₀A, fun i hiA => ?_⟩
            rw [hv_zero i hiA j₀ hj₀B, hv_zero w₀ hw₀A j₀ hj₀B]
          · simpa [win, A'] using hSeqCongr
        · have hB_eq : B = insert j₀ B' := (Finset.insert_erase hj₀B).symm
          conv_lhs => rw [hB_eq, Finset.sum_insert (Finset.notMem_erase j₀ B)]
          have hSumCongr : (∑ j ∈ B', match win j with | none => 0 | some w => v w j) =
              ∑ j ∈ B', match win' j with | none => 0 | some w => v w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [win, (Finset.mem_erase.mp hj).1]
          rw [hSumCongr, hSum']
          simp [win, hv_zero w₀ hw₀A j₀ hj₀B]
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        subst hAne
        have hMax' : IsMaxMatchingOn (∅ : Finset (Fin N)) B' v ∅ := by
          refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, fun Y hY => ?_⟩
          have hY_AB : IsMatchingOn (∅ : Finset (Fin N)) B Y :=
            ⟨hY.1, fun q hq => ⟨(hY.2 q hq).1, Finset.mem_of_mem_erase (hY.2 q hq).2⟩⟩
          exact hMax.2 Y hY_AB
        obtain ⟨L', win', hNodup', hMem', hSeq', hSum'⟩ := ih ∅ B' ∅ hB'card hMax'
        let win : Fin M → Option (Fin N) := fun j => if j = j₀ then none else win' j
        have hNotMemL' : j₀ ∉ L' := by rw [hMem']; exact Finset.notMem_erase j₀ B
        have hSeqCongr : ValidRunSeq v (∅ : Finset (Fin N)) L' win :=
          validRunSeq_congr v (∅ : Finset (Fin N)) L' win win'
            (fun k hk => if_neg (fun heq : k = j₀ => hNotMemL' (heq ▸ hk))) hSeq'
        refine ⟨j₀ :: L', win, List.nodup_cons.mpr ⟨hNotMemL', hNodup'⟩, ?_, ?_, ?_⟩
        · intro j
          rw [List.mem_cons, hMem', Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hjB⟩)
            · exact hj₀B
            · exact hjB
          · intro hjB
            by_cases hj : j = j₀
            · exact Or.inl hj
            · exact Or.inr ⟨hj, hjB⟩
        · refine ⟨?_, ?_⟩
          · simp [win]
          · simpa [win] using hSeqCongr
        · have hB_eq : B = insert j₀ B' := (Finset.insert_erase hj₀B).symm
          conv_lhs => rw [hB_eq, Finset.sum_insert (Finset.notMem_erase j₀ B)]
          have hSumCongr : (∑ j ∈ B', match win j with | none => 0 | some w => v w j) =
              ∑ j ∈ B', match win' j with | none => 0 | some w => v w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [win, (Finset.mem_erase.mp hj).1]
          rw [hSumCongr, hSum']
          simp [win]

private lemma validRunSeq_to_validAuctionRun {N M : ℕ} (v : Fin N → Fin M → ℝ)
    (L : List (Fin M)) (hNodup : L.Nodup) (hMem : ∀ j, j ∈ L ↔ j ∈ (Finset.univ : Finset (Fin M)))
    (win : Fin M → Option (Fin N)) (hSeq : ValidRunSeq v Finset.univ L win) :
    ∃ (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N)),
      ValidAuctionRun v σ winners ∧
      auctionRevenue v σ winners = ∑ j : Fin M, match win j with | none => 0 | some w => v w j := by
  classical
  have hLen : L.length = M := by
    rw [← List.toFinset_card_of_nodup hNodup]
    have hEq : L.toFinset = Finset.univ := by
      ext j
      rw [List.mem_toFinset, hMem j]
    rw [hEq, Finset.card_fin]
  let f : Fin M → Fin M := fun t => L[t.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro s t hst
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hNodup).mp hst
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin M) := Equiv.ofBijective f hf_bij
  let winners : Fin M → Option (Fin N) := fun t => win (σ t)
  have hDropState : ∀ (k : ℕ), k ≤ M →
      ∃ A : Finset (Fin N),
        (∀ i : Fin N, i ∈ A ↔ ∀ s : Fin M, s.1 < k → winners s ≠ some i) ∧
        ValidRunSeq v A (L.drop k) win := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Finset.univ, by simp, ?_⟩
      simpa using hSeq
    | succ k ih =>
      intro hk
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      obtain ⟨A, hA, hSeqK⟩ := ih hk_lt.le
      have hDropEq : L.drop k = L[k]'(by omega) :: L.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hDropEq] at hSeqK
      let tk : Fin M := ⟨k, hk_lt⟩
      have hσk : σ tk = L[k]'(by omega) := by
        simp [σ, f, tk]
      let A' := match winners tk with | none => A | some w => A.erase w
      refine ⟨A', ?_, ?_⟩
      · intro i
        have hSplit : (∀ s : Fin M, s.1 < k + 1 → winners s ≠ some i) ↔
            (∀ s : Fin M, s.1 < k → winners s ≠ some i) ∧ winners tk ≠ some i := by
          constructor
          · intro h
            exact ⟨fun s hs => h s (Nat.lt_succ_of_lt hs), h tk (Nat.lt_succ_self k)⟩
          · rintro ⟨h1, h2⟩ s hs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
            · exact h1 s hlt
            · have hst : s = tk := Fin.ext heq
              exact hst ▸ h2
        rw [hSplit, ← hA i]
        dsimp [A']
        cases hwk : winners tk with
        | none => simp
        | some w =>
          rw [Finset.mem_erase, ne_comm]
          simp [and_comm]
      · have hSeqK' := hSeqK.2
        dsimp [A', winners]
        rw [hσk]
        exact hSeqK'
  refine ⟨σ, winners, ?_, ?_⟩
  · intro t
    obtain ⟨A, hA, hSeqT⟩ := hDropState t.1 t.2.le
    have hDropEq : L.drop t.1 = L[t.1]'(by omega) :: L.drop (t.1 + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hDropEq] at hSeqT
    have hHead := hSeqT.1
    have hσt : σ t = L[t.1]'(by omega) := by
      simp [σ, f]
    rw [← hσt] at hHead
    change (match winners t with
      | none => A = ∅
      | some w => w ∈ A ∧ ∀ i ∈ A, v i (σ t) ≤ v w (σ t)) at hHead
    cases hwt : winners t with
    | none =>
      rw [hwt] at hHead
      intro i
      by_contra hNo
      push Not at hNo
      have hiA : i ∈ A := (hA i).mpr hNo
      rw [hHead] at hiA
      exact Finset.notMem_empty i hiA
    | some w =>
      rw [hwt] at hHead
      refine ⟨(hA w).mp hHead.1, fun i hi => hHead.2 i ((hA i).mpr hi)⟩
  · unfold auctionRevenue
    dsimp [winners]
    exact Equiv.sum_comp σ (fun j => match win j with | none => 0 | some w => v w j)

end OMA.Proof_mo_179206

theorem OMA.solution : type_of% @OMA.S_mo_179206.main := by
  intro N M v hv
  obtain ⟨X, hMax⟩ := OMA.Proof_mo_179206.exists_max_matching v
  refine ⟨X, hMax, fun σ winners hRun => OMA.Proof_mo_179206.upper_bound v hMax σ winners hRun, ?_⟩
  have hMaxOn : OMA.Proof_mo_179206.IsMaxMatchingOn Finset.univ Finset.univ v X :=
    ⟨⟨hMax.1, fun p _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      fun Y hY => hMax.2 Y hY.1⟩
  obtain ⟨L, win, hNodup, hMem, hSeq, hSum⟩ :=
    OMA.Proof_mo_179206.exists_validRunSeq_of_maxMatchingOn v hv M Finset.univ Finset.univ X
      (Finset.card_fin M) hMaxOn
  obtain ⟨σ, winners, hRun, hRev⟩ :=
    OMA.Proof_mo_179206.validRunSeq_to_validAuctionRun v L hNodup hMem win hSeq
  exact ⟨σ, winners, hRun, hRev.trans hSum⟩
