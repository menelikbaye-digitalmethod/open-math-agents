import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

/-!
# Rank-five entrances and short return words for the Černý bound

For every finite synchronizing DFA with at least thirteen states, one letter of rank
at most five suffices. For smaller machines, the lemmas give explicit bounds from
a short rank-four entrance, a reserve of quickly merged pairs, or a cyclic return
on a five-point image. All lengths count original input letters.

The general transitive five-point return table used in the accompanying manuscript
can have several permutation generators. Only the explicit five-cycle case and
the forward-ball cut inequality are established for returns in this file. The two
remaining propositions state the small residual and the high-rank residual.

Credit: @wzcxykcywl233 for this reduction. The Lean proofs of short_fiber_collision,
pin_image_compression, sync_of_one and short_exit are reused from @neiam00,
lefttosolve2/open-math-agents PR #174417, blob 5e012862d21595e1af91e860c1cd88121f83e321,
under Apache-2.0. The mathematical compression estimate is due to J.-E. Pin.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- A short word makes the composite from a set of representatives to the fibers
of a surjection noninjective. The representatives may be any states. -/
theorem short_fiber_collision {α Q : Type*} [Fintype Q] {I : Type*} [Fintype I] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → I) (hf : Function.Surjective f) (e : I → Q) (hi : 2 ≤ Fintype.card I) :
    ∃ v : List α, v.length ≤ Fintype.card Q - Fintype.card I + 1 ∧
      ¬ Function.Injective (fun i => f (M.evalFrom (e i) v)) := by
  classical
  let Z : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i : I, LinearMap.proj i
  have Z_apply (g : I → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : I, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let lift : Z.ker →ₗ[ℚ] (Q → ℚ) := (LinearMap.funLeft ℚ ℚ f).comp Z.ker.subtype
  let orbit (v : List α) (g : Z.ker) : Q → ℚ := fun q => g.val (f (M.evalFrom q v))
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : Z.ker), w.length ≤ k ∧ x = orbit w g}
  have gen (w : List α) (g : Z.ker) {k} (hw : w.length ≤ k) : orbit w g ∈ V k :=
    Submodule.subset_span ⟨w, g, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, g, hl, rfl⟩
    exact ⟨w, g, hl.trans h, rfl⟩
  have lift_inj : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f hf).comp Subtype.val_injective
  have lift_le : LinearMap.range lift ≤ V 0 := by
    rintro _ ⟨g, rfl⟩
    exact gen [] g le_rfl
  have dim0 : Fintype.card I ≤ Module.finrank ℚ (V 0) + 1 := by
    have h1 := Submodule.finrank_mono lift_le
    rw [LinearMap.finrank_range_of_inj lift_inj] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Z
    rw [Module.finrank_pi] at h2
    have h3 := Submodule.finrank_le (LinearMap.range Z)
    rw [Module.finrank_self] at h3
    omega
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
    omega
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let s := f z
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  let g₀ : I → ℚ := fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0)
  have hg₀ : g₀ ∈ Z.ker := by
    rw [LinearMap.mem_ker, Z_apply]
    simp [g₀, Finset.sum_sub_distrib]
  have escape : orbit r ⟨g₀, hg₀⟩ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit, hz, g₀, s, Ne.symm ht] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r _ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, g, hl, rfl⟩
        exact gen (a :: w) g (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) (g : Z.ker) : orbit w g ∈ V j := by
      induction w with
      | nil => exact gen [] g (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r _))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card I + j ≤ Module.finrank ℚ (V j) + 1 := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q - Fintype.card I + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (g : Z.ker), w.length ≤ d ∧ orbit w g ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, g, hl, rfl⟩
    exact h w g hl
  obtain ⟨w, g, hw, hbad⟩ := witness
  refine ⟨w, hw.trans dlen, fun hinj => hbad ((memH _).mpr ?_)⟩
  let p : I ≃ I := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  calc
    ∑ i, orbit w g (e i) = ∑ i, g.val (p i) := rfl
    _ = ∑ i, g.val i := p.sum_comp _
    _ = 0 := (Z_apply _).symm.trans g.property

/-- Pin's 1978 compression estimate. A word reaching k states can be replaced by
a lower-rank word whose length is at most twice its length plus n - k + 1. -/
theorem pin_image_compression {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) :
    ∃ w : List α, (Finset.univ.image (fun q => M.evalFrom q w)).card < (Finset.univ.image (fun q => M.evalFrom q u)).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card) + 1 := by
  classical
  let R := Finset.univ.image (fun q => M.evalFrom q u)
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa only [Fintype.card_coe, R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : Finset.univ.image (fun q => M.evalFrom q (u ++ v ++ u)) = R.image step := by
    ext q
    simp [R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_⟩
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card + 1 at hv
    omega

theorem sync_of_one {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) {w : List α}
    (h : (Finset.univ.image (fun q => M.evalFrom q w)).card ≤ 1) : M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨M.start, Finset.mem_univ _, rfl⟩

/-- A fiber with b states supplies at least 2b−3 immediately mergeable pairs. -/
private theorem fiber_ineq (b : ℕ) : 2 * b ≤ b.choose 2 + 3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2 = b.choose 1 + b.choose 2 from Nat.choose_succ_succ b 1,
      Nat.choose_one_right]
    by_cases hb : b < 2
    · interval_cases b <;> decide
    · omega

private theorem one_rep_ineq (b : ℕ) : b ≤ b.choose 2 + 1 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2 = b.choose 1 + b.choose 2 from Nat.choose_succ_succ b 1,
      Nat.choose_one_right]
    by_cases hb : b = 0
    · subst b; decide
    · omega

/-- Count distinct two-element subsets contained in the fibers of a letter. -/
theorem collision_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P ⊆ Finset.univ.powersetCard 2 ∧
      Fintype.card Q ≤ P.card + (Finset.univ.image (fun q => M.step q a)).card ∧
      2 * Fintype.card Q ≤ P.card + 3 * (Finset.univ.image (fun q => M.step q a)).card ∧
      ∀ p ∈ P, ∀ x ∈ p, ∀ y ∈ p, M.step x a = M.step y a := by
  classical
  let f := fun q => M.step q a
  let R := Finset.univ.image f
  let B := fun i => Finset.univ.filter (fun q => f q = i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi, hn⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨hj, _⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
    exact hij ((Finset.mem_filter.mp (hi hx)).2.symm.trans (Finset.mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R, (B i).card) = Fintype.card Q := by
    apply Eq.trans (Finset.sum_card_fiberwise_eq_card_filter Finset.univ R f)
    have he : Finset.univ.filter (fun i => f i ∈ R) = Finset.univ := by
      ext x
      simp [R]
    rw [he, Finset.card_univ]
  have pool : P.card = ∑ i ∈ R, (B i).card.choose 2 := by
    change (R.biUnion C).card = _
    rw [Finset.card_biUnion dis]
    simp only [C, Finset.card_powersetCard]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hi).2⟩
  · change Fintype.card Q ≤ P.card + R.card
    have h := Finset.sum_le_sum (s := R) (fun i _ => one_rep_ineq (B i).card)
    simpa [count, Finset.sum_add_distrib, ← pool] using h
  · change 2 * Fintype.card Q ≤ P.card + 3 * R.card
    have h := Finset.sum_le_sum (s := R) (fun i _ => fiber_ineq (B i).card)
    simpa [← Finset.mul_sum, count, Finset.sum_add_distrib, ← pool, Nat.mul_comm R.card 3] using h
  · intro p hp x hx y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    have sub := (Finset.mem_powersetCard.mp hi).1
    exact (Finset.mem_filter.mp (sub hx)).2.trans (Finset.mem_filter.mp (sub hy)).2.symm

/-- A rank-four word of length t reaches rank two within 4t+3n−8 letters. -/
theorem rank_two_prefix {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4) :
    ∃ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 2 ∧
      v.length ≤ 4 * u.length + 3 * Fintype.card Q - 8 := by
  have step : ∃ z : List α, (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 3 ∧
      z.length ≤ 2 * u.length + Fintype.card Q - 3 := by
    by_cases h : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 3
    · exact ⟨u, h, by omega⟩
    obtain ⟨z, hz, hl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨z, by omega, by omega⟩
  obtain ⟨z, hz, hl⟩ := step
  by_cases h : (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 2
  · exact ⟨z, h, by omega⟩
  obtain ⟨v, hv, hlv⟩ := pin_image_compression M hs z (by omega)
  exact ⟨v, by omega, by omega⟩

/-- Combine the actual rank-two prefix with the shortest path of its last pair. -/
theorem short_rank_four_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 5) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (4 * u.length + 3 * Fintype.card Q - 8) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q - 5) (2 * Fintype.card Q - 15)) + 1 := by
  classical
  obtain ⟨v, hv, hlen⟩ := rank_two_prefix M hs hn u hu
  obtain ⟨P, hP, hN, hM, hcoll⟩ := collision_pool M a
  let E := Finset.univ.powersetCard 2 \ P
  have covers : ∀ x y, M.step x a ≠ M.step y a → {x,y} ∈ E := by
    intro x y hd
    have hxy : x ≠ y := fun h => hd (congrArg (fun z => M.step z a) h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hxy⟩,
      fun hp => hd (hcoll _ hp x (by simp) y (by simp))⟩
  have ecard : E.card ≤ (Fintype.card Q).choose 2 - max (Fintype.card Q - 5) (2 * Fintype.card Q - 15) := by
    change (Finset.univ.powersetCard 2 \ P).card ≤ _
    rw [Finset.card_sdiff_of_subset hP, Finset.card_powersetCard, Finset.card_univ]
    omega
  let S := Finset.univ.image (fun q => M.evalFrom q v)
  by_cases hone : S.card ≤ 1
  · exact ⟨v, sync_of_one M hone, by omega⟩
  have htwo : S.card = 2 := by
    change S.card ≤ 2 at hv
    omega
  obtain ⟨x,y,hxy,hS⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨t, heq, ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v ++ t, ⟨M.evalFrom x t, ?_⟩, ?_⟩
  · intro q
    have hq : M.evalFrom q v ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hS] at hq
    rw [DFA.evalFrom_of_append]
    rcases Finset.mem_insert.mp hq with hx | hy
    · rw [hx]
    · rw [Finset.mem_singleton.mp hy]; exact heq.symm
  · rw [List.length_append]; omega

/-- Starting from one low-rank letter gives an unconditional bound for n ≥ 13. -/
theorem rank_five_of_thirteen {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 13 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  have entry : ∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      u.length ≤ Fintype.card Q - 2 := by
    change (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 5 at ha
    by_cases h : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 4
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u, hu, hl⟩ := pin_image_compression M hs [a] (by omega)
    simp only [List.length_singleton] at hl
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hl⟩ := entry
  obtain ⟨w, hw, bound⟩ := short_rank_four_reset M hs (by omega) a ha u hu
  refine ⟨w, hw, bound.trans ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk] at hl ⊢
  rw [Nat.choose_two_right]
  have h : 13 + k - 1 = k + 12 := by omega
  have h' : 2*(13+k)-15 = 2*k+11 := by omega
  have hmax : max (13+k-5) (2*(13+k)-15) = 2*(13+k)-15 := max_eq_right (by omega)
  rw [h,hmax,h']
  have prod : (13+k)*(k+12) = k*k+25*k+156 := by ring
  rw [prod]
  have sq : (k+12)^2 = k*k+24*k+144 := by ring
  rw [sq]
  omega
set_option maxHeartbeats 3000000 in
/-- A nonconstant five-point indegree vector has a positive cyclic translate
on every nonempty proper subset. The five rotations have equal average. -/
private theorem positive_translate (s : Fin 5 → Fin 5) (hs : ¬ Function.Injective s)
    (T : Finset (Fin 5)) (hT : 0 < T.card) (ht : T.card < 5) :
    ∃ j : Fin 5, T.card < (Finset.univ.filter fun i => s i + j ∈ T).card := by
  classical
  let wt (i : Fin 5) := (Finset.univ.filter fun x => s x = i).card
  have wsum : ∑ i, wt i = 5 := by
    simpa [wt] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ s
  have notone : ¬ ∀ i, wt i ≤ 1 := by
    intro hall
    apply hs
    intro x y hxy
    apply Finset.card_le_one.mp (hall (s x))
    · simp
    · simp [hxy]
  have weighted (j : Fin 5) :
      (Finset.univ.filter fun i => s i + j ∈ T).card =
        ∑ i : Fin 5, if i+j ∈ T then wt i else 0 := by
    let V := Finset.univ.filter (fun i : Fin 5 => i+j ∈ T)
    have hf : (Finset.univ.filter fun i => s i ∈ V) =
        Finset.univ.filter (fun i => s i+j ∈ T) := by ext; simp [V]
    rw [← hf, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ V s]
    exact Finset.sum_filter _ _
  have size : T.card = ∑ i : Fin 5, if i ∈ T then 1 else 0 := by simp
  by_contra! bad
  have bound (j : Fin 5) := (weighted j).symm.trans_le (bad j)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  have b4 := bound 4
  simp only [Fin.sum_univ_five] at wsum size b0 b1 b2 b3 b4
  simp only [show (0 + 0 : Fin 5) = 0 by decide,
    show (0 + 1 : Fin 5) = 1 by decide,
    show (0 + 2 : Fin 5) = 2 by decide,
    show (0 + 3 : Fin 5) = 3 by decide,
    show (0 + 4 : Fin 5) = 4 by decide,
    show (1 + 0 : Fin 5) = 1 by decide,
    show (1 + 1 : Fin 5) = 2 by decide,
    show (1 + 2 : Fin 5) = 3 by decide,
    show (1 + 3 : Fin 5) = 4 by decide,
    show (1 + 4 : Fin 5) = 0 by decide,
    show (2 + 0 : Fin 5) = 2 by decide,
    show (2 + 1 : Fin 5) = 3 by decide,
    show (2 + 2 : Fin 5) = 4 by decide,
    show (2 + 3 : Fin 5) = 0 by decide,
    show (2 + 4 : Fin 5) = 1 by decide,
    show (3 + 0 : Fin 5) = 3 by decide,
    show (3 + 1 : Fin 5) = 4 by decide,
    show (3 + 2 : Fin 5) = 0 by decide,
    show (3 + 3 : Fin 5) = 1 by decide,
    show (3 + 4 : Fin 5) = 2 by decide,
    show (4 + 0 : Fin 5) = 4 by decide,
    show (4 + 1 : Fin 5) = 0 by decide,
    show (4 + 2 : Fin 5) = 1 by decide,
    show (4 + 3 : Fin 5) = 2 by decide,
    show (4 + 4 : Fin 5) = 3 by decide] at b0 b1 b2 b3 b4
  apply notone
  have allwt : wt 0 ≤ 1 ∧ wt 1 ≤ 1 ∧ wt 2 ≤ 1 ∧ wt 3 ≤ 1 ∧ wt 4 ≤ 1 := by
    by_cases t0 : (0 : Fin 5) ∈ T <;> by_cases t1 : (1 : Fin 5) ∈ T <;>
      by_cases t2 : (2 : Fin 5) ∈ T <;> by_cases t3 : (3 : Fin 5) ∈ T <;>
      by_cases t4 : (4 : Fin 5) ∈ T <;>
      simp only [*, if_true, if_false] at size b0 b1 b2 b3 b4 <;> omega
  intro i
  fin_cases i
  · exact allwt.1
  · exact allwt.2.1
  · exact allwt.2.2.1
  · exact allwt.2.2.2.1
  · exact allwt.2.2.2.2

private theorem rotation_word {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (p : List α) (hp : ∀ i, M.evalFrom (e i) p = e (i+1)) (k : ℕ) :
    ∃ u : List α, u.length = k*p.length ∧ ∀ i, M.evalFrom (e i) u = e (i + k • (1 : Fin 5)) := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, hl, hm⟩ := ih
    refine ⟨u ++ p, ?_, ?_⟩
    · simp [hl, Nat.succ_mul]
    · intro i
      simp [DFA.evalFrom_of_append, hm, hp, succ_nsmul, add_assoc]

/-- A five-cycle return of price p and a singular return of price l reset the
five points in at most 12p+4l original letters. -/
theorem cyclic_return_bound {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (p z : List α) (s : Fin 5 → Fin 5) (hp : ∀ i, M.evalFrom (e i) p = e (i+1))
    (hz : ∀ i, M.evalFrom (e i) z = e (s i)) (hs : ¬ Function.Injective s) :
    ∃ (w : List α) (x : Q), (∀ i, M.evalFrom (e i) w = x) ∧
      w.length ≤ 12*p.length + 4*z.length := by
  classical
  have expand (k : ℕ) : ∀ (T : Finset (Fin 5)), 0 < T.card → 5 ≤ T.card+k →
      ∃ w : List α, w.length ≤ k*(4*p.length+z.length) ∧
        ∀ i, ∃ j ∈ T, M.evalFrom (e i) w = e j := by
    induction k with
    | zero =>
      intro T ht h
      have eq : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
      exact ⟨[], by simp, fun i => ⟨i, by simp [eq], by simp⟩⟩
    | succ k ih =>
      intro T ht h
      by_cases large : 5 ≤ T.card
      · have eq : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using large)
        exact ⟨[], by simp, fun i => ⟨i, by simp [eq], by simp⟩⟩
      obtain ⟨j, hj⟩ := positive_translate s hs T ht (by omega)
      let U := Finset.univ.filter (fun i => s i + j ∈ T)
      change T.card < U.card at hj
      obtain ⟨w,hw,hm⟩ := ih U (by omega) (by omega)
      obtain ⟨r,hr,hrot⟩ := rotation_word M e p hp j.val
      have hcost : j.val*p.length ≤ 4*p.length := Nat.mul_le_mul_right _ (by omega)
      refine ⟨w ++ z ++ r, ?_, ?_⟩
      · simp only [List.length_append]; rw [Nat.succ_mul]; omega
      · intro i
        obtain ⟨a,ha,ea⟩ := hm i
        have hjcast : j.val • (1 : Fin 5) = j := by fin_cases j <;> decide
        exact ⟨s a+j, (Finset.mem_filter.mp ha).2, by
          simp only [DFA.evalFrom_of_append, ea, hz, hrot, hjcast]⟩
  classical
  obtain ⟨i,j,equal,ne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    by_contra! h
    exact hs (fun _ _ he => h _ _ he)
  let T := Finset.univ.filter (fun x => s x = s i)
  have hsub : ({i,j} : Finset (Fin 5)) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · simp [T,h]
    · simp [T,Finset.mem_singleton.mp h,equal]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair ne] at hcard
  obtain ⟨w, hw, hm⟩ := expand 3 T (by omega) (by omega)
  refine ⟨w ++ z, e (s i), ?_, ?_⟩
  · intro q
    obtain ⟨x,hx,eq⟩ := hm q
    rw [DFA.evalFrom_of_append, eq, hz, (Finset.mem_filter.mp hx).2]
  · simp only [List.length_append]; omega

/-- Pin supplies the singular return for any labelling of the five-point image. -/
theorem five_cycle_entrance {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (e : Fin 5 → Q) (g : Q → Fin 5)
    (onto : Function.Surjective g) (entry : ∀ q, M.step q a = e (g q))
    (p : List α) (rot : ∀ i, M.evalFrom (e i) p = e (i+1)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 1 + 12*p.length + 4*(Fintype.card Q - 5 + 2) := by
  obtain ⟨v, hv, hbad⟩ := short_fiber_collision M hs g onto e (by decide)
  simp only [Fintype.card_fin] at hv
  let s (i : Fin 5) := g (M.evalFrom (e i) v)
  have hz (i : Fin 5) : M.evalFrom (e i) (v ++ [a]) = e (s i) := by
    simpa [DFA.evalFrom_of_append, s] using entry (M.evalFrom (e i) v)
  obtain ⟨w,x,hw,hl⟩ := cyclic_return_bound M e p (v ++ [a]) s rot hz hbad
  refine ⟨[a] ++ w, ⟨x, fun q => ?_⟩, ?_⟩
  · rw [DFA.evalFrom_of_append]; change M.evalFrom (M.step q a) w = x; rw [entry]; exact hw _
  · simp only [List.length_append, List.length_singleton] at hl ⊢; omega
/-- A forward ball around a nonempty finite set gains a state at every
radius until it fills a strongly connected DFA. -/
theorem short_ball {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (S D : Finset Q) (hS : S.Nonempty) (hD : D ≠ Finset.univ) (k : ℕ)
    (inside : ∀ x ∈ S, ∀ w : List α, w.length ≤ k → M.evalFrom x w ∈ D) :
    S.card + k ≤ D.card := by
  classical
  let ball (j : ℕ) := Finset.univ.filter (fun y => ∃ x ∈ S, ∃ w : List α,
    w.length ≤ j ∧ M.evalFrom x w = y)
  have start (j : ℕ) : S ⊆ ball j := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, [], by simp, rfl⟩
  have mono (j : ℕ) : ball j ⊆ ball (j+1) := by
    intro y hy
    obtain ⟨x, hx, w, hw, he⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w, by omega, he⟩
  have next (j : ℕ) (hj : j < k) : (ball j).card < (ball (j+1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨mono j, ?_⟩
    intro eq
    have closed (y) (hy : y ∈ ball j) (a : α) : M.step y a ∈ ball j := by
      obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
      rw [eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w ++ [a],
        by simp; omega, by simp [DFA.evalFrom_of_append, he]⟩
    have allwords (w : List α) (x) (hx : x ∈ ball j) : M.evalFrom x w ∈ ball j := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (closed _ hx a)
    apply hD
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := hS
    obtain ⟨w,he⟩ := reach x y
    have hy := allwords w x (start j hx)
    rw [he] at hy
    obtain ⟨b,hb,v,hv,ev⟩ := (Finset.mem_filter.mp hy).2
    exact ev ▸ inside b hb v (by omega)
  have grow (j : ℕ) (hj : j ≤ k) : S.card+j ≤ (ball j).card := by
    induction j with
    | zero => simpa using Finset.card_le_card (start 0)
    | succ j ih =>
      have h := ih (show j ≤ k by omega)
      have h' := next j (by omega)
      omega
  have sub : ball k ⊆ D := by
    intro y hy
    obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
    exact he ▸ inside x hx w hw
  exact (grow k le_rfl).trans (Finset.card_le_card sub)

/-- If all short returns preserve both sides of a nontrivial cut of the
image, their disjoint fiber pools require at least |A|+|B|+2k states. -/
theorem short_return_cut {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (a : α) (A B : Finset Q) (hA : A.Nonempty) (hB : B.Nonempty) (dis : Disjoint A B)
    (k : ℕ) (left : ∀ x ∈ A, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ A)
    (right : ∀ x ∈ B, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ B) :
    A.card+B.card+2*k ≤ Fintype.card Q := by
  classical
  let U := Finset.univ.filter (fun x => M.step x a ∈ A)
  let V := Finset.univ.filter (fun x => M.step x a ∈ B)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  have hu : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hx [] (by simp)⟩
  have hv : y ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hy [] (by simp)⟩
  have uProper : U ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV (eq ▸ Finset.mem_univ y) hv
  have vProper : V ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV hu (eq ▸ Finset.mem_univ x)
  have l := short_ball M reach A U ⟨x,hx⟩ uProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hq w hw⟩)
  have r := short_ball M reach B V ⟨y,hy⟩ vProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hq w hw⟩)
  have total : U.card + V.card ≤ Fintype.card Q := by
    rw [← Finset.card_union_of_disjoint hUV]
    exact Finset.card_le_univ _
  omega
/-- Any reachable exit from a finite set is reachable in at most its cardinality
steps, since a shortest exit path visits each interior state at most once. -/
theorem short_exit {α : Type*} {S : Type*} (A : DFA α S) (x : S) (D : Finset S)
    (hex : ∃ w : List α, A.evalFrom x w ∉ D) :
    ∃ w : List α, A.evalFrom x w ∉ D ∧ w.length ≤ D.card := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ A.evalFrom x w ∉ D
  have ex : ∃ k, P k := by
    obtain ⟨w, h⟩ := hex
    exact ⟨_, w, rfl, h⟩
  obtain ⟨w, hl, hout⟩ := Nat.find_spec ex
  have shortest (u : List α) (hu : A.evalFrom x u ∉ D) : w.length ≤ u.length :=
    hl ▸ Nat.find_min' ex ⟨u, rfl, hu⟩
  let s (i : ℕ) := A.evalFrom x (w.take i)
  have inside (i : ℕ) (hi : i < w.length) : s i ∈ D := by
    by_contra h
    have h' := shortest (w.take i) h
    simp [List.length_take, min_eq_left hi.le] at h'
    omega
  have different {i j : ℕ} (hij : i < j) (hj : j < w.length) : s i ≠ s j := by
    intro eq
    have hu : A.evalFrom x (w.take i ++ w.drop j) ∉ D := by
      rw [DFA.evalFrom_of_append, show A.evalFrom x (w.take i) = A.evalFrom x (w.take j) from eq,
        ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hout
    have h' := shortest _ hu
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at h'
    omega
  have inj : Set.InjOn s ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (different h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (different h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn s
    (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  exact ⟨w, hout, by simpa using count⟩

/-- The last pair is reached after a rank-four entrance. Credit for the
finite shortest-exit argument used below belongs to @neiam00, PR #174417. -/
theorem pair_pool_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d := by
  classical
  obtain ⟨v,hv,hl⟩ := rank_two_prefix M hs hn u hu
  let S := Finset.univ.image (fun q => M.evalFrom q v)
  let A : DFA α (Finset Q) := { step := fun X a => X.image (fun q => M.step q a), start := S, accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image (fun q => M.evalFrom q w) := by
    induction w generalizing X with
    | nil => simp
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  let D := Finset.univ.powersetCard 2 \ P
  obtain ⟨r,z,hr⟩ := hs
  have blanket : (A.evalFrom S r).card ≤ 1 := by
    rw [eval]
    apply Finset.card_le_one.mpr
    rintro _ hx _ hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hr x).trans (hr y).symm
  have out : A.evalFrom S r ∉ D := by
    intro h
    have c := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    omega
  obtain ⟨t,ht,tl⟩ := short_exit A S D ⟨r,out⟩
  let X := A.evalFrom S t
  have xle : X.card ≤ 2 := by
    change (A.evalFrom S t).card ≤ 2
    rw [eval]; exact Finset.card_image_le.trans hv
  have last : ∃ l : List α, l.length ≤ d ∧ (A.evalFrom X l).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact ⟨[], by simp, h⟩
    have exactTwo : X.card = 2 := by omega
    have hp : X ∈ P := by
      by_contra h'
      apply ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, exactTwo⟩, h'⟩
    obtain ⟨l,hl,hx⟩ := fast _ hp
    exact ⟨l,hl,by rw [eval]; exact hx⟩
  obtain ⟨l,ll,lx⟩ := last
  have finalImg : Finset.univ.image (fun q => M.evalFrom q (v ++ t ++ l)) = A.evalFrom X l := by
    simp [X, S, eval, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨v ++ t ++ l, sync_of_one M (finalImg ▸ lx), ?_⟩
  change t.length ≤ (Finset.univ.powersetCard 2 \ P).card at tl
  rw [Finset.card_sdiff_of_subset hP, Finset.card_powersetCard, Finset.card_univ] at tl
  simp only [List.length_append]; omega
/-- Real-letter bounds for the singular-return branch; u is any rank-four entrance. -/
theorem small_short_entrance {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 5)
    (u : List α) (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (B : ℕ) (size :
      (Fintype.card Q = 9 ∧ u.length ≤ 3 ∧ B = 64) ∨
      (Fintype.card Q = 10 ∧ u.length ≤ 4 ∧ B = 79) ∨
      (Fintype.card Q = 11 ∧ u.length ≤ 6 ∧ B = 98) ∨
      (Fintype.card Q = 12 ∧ u.length ≤ 6 ∧ B = 110) ∨
      (Fintype.card Q = 12 ∧ u.length ≤ 8 ∧ B = 118)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B := by
  have hn : 5 ≤ Fintype.card Q := by rcases size with h|h|h|h|h <;> omega
  obtain ⟨w,hw,hl⟩ := short_rank_four_reset M hs hn a ha u hu
  refine ⟨w,hw,hl.trans ?_⟩
  rcases size with ⟨h,b,rfl⟩|⟨h,b,rfl⟩|⟨h,b,rfl⟩|⟨h,b,rfl⟩|⟨h,b,rfl⟩ <;>
    rw [h] <;> norm_num [Nat.choose] <;> omega

/-- At ten states a five-letter rank-four entrance leaves exactly 39 steps for the last pair.
The surplus |P|−d ≥ 6 is sufficient, including P made up of pairs with different suffixes. -/
theorem ten_pair_surplus {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : Fintype.card Q = 10) (u : List α) (hl : u.length ≤ 5)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2) (reserve : d+6 ≤ P.card)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 81 := by
  obtain ⟨w,hw,h⟩ := pair_pool_reset M hs (by omega) u hu P d hP fast
  have bound := Finset.card_le_card hP
  rw [Finset.card_powersetCard, Finset.card_univ, hn] at bound
  rw [hn] at h
  norm_num [Nat.choose] at bound h
  exact ⟨w,hw,by omega⟩

/-- Explicit prices on the cyclic branch. -/
theorem small_five_cycle {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (e : Fin 5 → Q) (g : Q → Fin 5)
    (onto : Function.Surjective g) (entry : ∀ q, M.step q a = e (g q))
    (p : List α) (rot : ∀ i, M.evalFrom (e i) p = e (i+1))
    (B : ℕ) (size : (Fintype.card Q = 9 ∧ p.length ≤ 3 ∧ B = 61) ∨
       (Fintype.card Q = 10 ∧ p.length ≤ 4 ∧ B = 77) ∨
       (Fintype.card Q = 11 ∧ p.length ≤ 5 ∧ B = 93) ∨
       (Fintype.card Q = 12 ∧ p.length ≤ 5 ∧ B = 97)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B := by
  obtain ⟨w,hw,hl⟩ := five_cycle_entrance M hs a e g onto entry p rot
  refine ⟨w,hw,hl.trans ?_⟩
  rcases size with ⟨h,b,rfl⟩|⟨h,b,rfl⟩|⟨h,b,rfl⟩|⟨h,b,rfl⟩ <;> omega
/-- The remaining small-state low-rank case. All three missing certificates
are stated in the original letter metric, for a specified low-rank letter. -/
def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    Fintype.card Q ≤ 12 → M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (b : α) (x y z : Q), ∀ q, M.step q b = x ∨ M.step q b = y ∨ M.step q b = z) →
    ∀ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5 →
    ¬ (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

/-- All letters have rank at least six. -/
def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ a : α, 6 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H2 := by
  intro hsmall hlarge α Q inst M hn hs reach hard norank3
  classical
  by_cases low : ∃ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5
  · obtain ⟨a,ha⟩ := low
    by_cases big : 13 ≤ Fintype.card Q
    · exact rank_five_of_thirteen M hs big a ha
    by_cases simple : (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2)
    · obtain ⟨u,hu,ub⟩ := simple
      obtain ⟨w,hw,hl⟩ := short_rank_four_reset M hs (by omega) a ha u hu
      exact ⟨w,hw,hl.trans ub⟩
    by_cases pool : (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2)
    · obtain ⟨u,P,d,hu,hP,fast,ub⟩ := pool
      obtain ⟨w,hw,hl⟩ := pair_pool_reset M hs (by omega) u hu P d hP fast
      exact ⟨w,hw,hl.trans ub⟩
    by_cases cyclic : (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2)
    · obtain ⟨e,g,p,hg,he,hp,ub⟩ := cyclic
      obtain ⟨w,hw,hl⟩ := five_cycle_entrance M hs a e g hg he p hp
      exact ⟨w,hw,hl.trans ub⟩
    exact hsmall M hn (by omega) hs reach hard norank3 a ha simple pool cyclic
  · apply hlarge M hn hs reach hard
    intro a
    by_contra! h
    exact low ⟨a,by omega⟩

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
