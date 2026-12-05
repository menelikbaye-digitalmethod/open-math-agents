import FormalConjectures.Wikipedia.CernyConjecture

/-!
# A finite subset formulation of the Černý bound

A reset-distance label on each subset determines all admissible state maps.
This removes the unbounded alphabet from both remaining problems. Pin's
image compression estimate and a count of pairs collapsed by one letter
exclude low-rank admissible maps from the large-state problem.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3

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

/-- Starting with a letter of rank at most four, the image reaches at most two
states within 3n - 4 letters. -/
theorem rank_two_from_four {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 4) :
    ∃ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 2 ∧ v.length ≤ 3 * Fintype.card Q - 4 := by
  have three : ∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 3 ∧ u.length ≤ Fintype.card Q - 1 := by
    by_cases h : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 3
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u, hr, hu⟩ := pin_image_compression M hsync [a] (by omega)
    simp only [List.length_singleton] at hu
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hul⟩ := three
  by_cases h : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 2
  · exact ⟨u, h, by omega⟩
  obtain ⟨v, hr, hv⟩ := pin_image_compression M hsync u (by omega)
  exact ⟨v, by omega, by omega⟩

/-- An n-state synchronizing automaton with a letter of rank at most four has a
reset word of length at most 7n - 9 when n is at least four. -/
theorem rank_four_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 7 * Fintype.card Q - 9 := by
  obtain ⟨v, hv, hvl⟩ := rank_two_from_four M hsync hn a ha
  by_cases h : (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 1
  · exact ⟨v, sync_of_one M h, by omega⟩
  obtain ⟨w, hr, hw⟩ := pin_image_compression M hsync v (by omega)
  exact ⟨w, sync_of_one M (by omega), by omega⟩

theorem cerny_rank_four_of_eight {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 8 ≤ Fintype.card Q) (a : α) (ha : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  obtain ⟨w, hs, hl⟩ := rank_four_reset M hsync (by omega) a ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨w, hs, hl.trans ?_⟩
  rw [hk]
  have h1 : 8 + k - 1 = k + 7 := by omega
  have h2 : 7 * (8 + k) - 9 = 7*k+47 := by omega
  rw [h1, h2]
  nlinarith [Nat.zero_le (k*k)]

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

/-- At least n - rank(a) unordered pairs merge in one step under the given letter. -/
theorem pair_reserve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P.card = Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q [a])).card ∧
      P ⊆ Finset.univ.powersetCard 2 ∧
      ∀ p ∈ P, (p.image (fun q => M.step q a)).card ≤ 1 := by
  classical
  let R := Finset.univ.image (fun q => M.evalFrom q [a])
  let f (q : Q) : R := ⟨M.step q a, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  let g := Function.surjInv surj
  have right : Function.RightInverse g f := Function.rightInverse_surjInv surj
  let reps := Finset.univ.image g
  let rest := Finset.univ \ reps
  let pair (q : Q) : Finset Q := {q, g (f q)}
  have rep_mem (q : Q) : g (f q) ∈ reps := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have different (q : Q) (hq : q ∈ rest) : q ≠ g (f q) := by
    intro eq
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ rep_mem q)
  have inj : Set.InjOn pair rest := by
    intro p hp q _ eq
    have mem : p ∈ pair q := eq ▸ Finset.mem_insert_self p _
    rcases Finset.mem_insert.mp mem with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp hp).2 (Finset.mem_singleton.mp h ▸ rep_mem q)).elim
  refine ⟨rest.image pair, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset (Finset.subset_univ reps)]
    simp only [reps, Finset.card_image_of_injective _ right.injective, Finset.card_univ,
      Fintype.card_coe, R]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (different q hq)⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have same : M.step (g (f q)) a = M.step q a := congrArg Subtype.val (right (f q))
    simp [pair, same]

/-- From any image containing at most two states, the pair automaton omits at
least n - rank(a) single-letter collisions before its last transition. -/
theorem pair_merge_with_reserve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (a : α) (S : Finset Q) (hS : S.card ≤ 2) :
    ∃ w : List α, (S.image fun q => M.evalFrom q w).card ≤ 1 ∧
      w.length ≤ (Fintype.card Q).choose 2 - (Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q [a])).card) + 1 := by
  classical
  obtain ⟨P, hP, hsub, hmerge⟩ := pair_reserve M a
  let D := Finset.univ.powersetCard 2 \ P
  let A : DFA α (Finset Q) := {
    step := fun X c => X.image (fun q => M.step q c)
    start := S
    accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image fun q => M.evalFrom q w := by
    induction w generalizing X with
    | nil => simp
    | cons c w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  obtain ⟨r, z, hr⟩ := hsync
  have exit : A.evalFrom S r ∉ D := by
    intro h
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    rw [eval] at hc
    have hle : (S.image fun q => M.evalFrom q r).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro x hx y hy
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
      exact (hr x').trans (hr y').symm
    omega
  obtain ⟨w, hw, hl⟩ := short_exit A S D ⟨r, exit⟩
  let X := A.evalFrom S w
  have small : X.card ≤ 2 := by
    rw [show X = _ from eval S w]
    exact Finset.card_image_le.trans hS
  have after : (X.image (fun q => M.step q a)).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact Finset.card_image_le.trans h
    have htwo : X ∈ Finset.univ.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by omega⟩
    by_contra bad
    exact hw (Finset.mem_sdiff.mpr ⟨htwo, fun hx => bad (hmerge X hx)⟩)
  refine ⟨w ++ [a], ?_, ?_⟩
  · rw [← eval, DFA.evalFrom_of_append]
    exact after
  · simp only [D, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ, hP] at hl
    simp only [List.length_append, List.length_singleton]
    omega

/-- Černý's quadratic bound for every DFA with at least seven states and a
letter of rank at most four. -/
theorem cerny_of_rank_four {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 7 ≤ Fintype.card Q) (a : α) (ha : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  by_cases h8 : 8 ≤ Fintype.card Q
  · exact cerny_rank_four_of_eight M hsync h8 a ha
  have h7 : Fintype.card Q = 7 := by omega
  obtain ⟨u, hu, hul⟩ := rank_two_from_four M hsync (by omega) a ha
  obtain ⟨w, hw, hwl⟩ := pair_merge_with_reserve M hsync a (Finset.univ.image (fun q => M.evalFrom q u)) hu
  have hcomp : Finset.univ.image (fun q => M.evalFrom q (u ++ w)) = (Finset.univ.image (fun q => M.evalFrom q u)).image fun q => M.evalFrom q w := by
    simp [Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨u ++ w, sync_of_one M (hcomp ▸ hw), ?_⟩
  rw [h7] at hul hwl ⊢
  norm_num [Nat.choose] at hul hwl ha ⊢
  omega

/-- Iterating Pin's compression estimate from an arbitrary word. The rank
parameter k may be any upper bound on the number of states reached by u. -/
theorem reset_length_of_rank {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hsync : M.IsSynchronizing) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card Q) (u : List α) (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ k) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + Fintype.card Q + 1 ≤ 2^(k-1) * (u.length + (Fintype.card Q-k) + 2) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      refine ⟨u, sync_of_one M hu, ?_⟩
      simp
      omega
    have step : ∃ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ k ∧
        v.length ≤ 2*u.length + (Fintype.card Q-(k+1)) + 1 := by
      by_cases small : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ k
      · exact ⟨u, small, by omega⟩
      obtain ⟨v, hv, hl⟩ := pin_image_compression M hsync u (by omega)
      exact ⟨v, by omega, by omega⟩
    obtain ⟨v, hv, hl⟩ := step
    obtain ⟨w, hw, hlength⟩ := ih (by omega) (by omega) v hv
    refine ⟨w, hw, hlength.trans ?_⟩
    have capacity : v.length + (Fintype.card Q-k) + 2 ≤
        2 * (u.length + (Fintype.card Q-(k+1)) + 2) := by omega
    have exp : 2^k = 2^(k-1)*2 := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    simp only [Nat.succ_sub_one, exp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ capacity
theorem short_distances {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hs : M.IsSynchronizing) :
    ∃ h : Finset Q → ℕ,
      (∀ S, h S = 0 ↔ S.card ≤ 1) ∧ Monotone h ∧
      (∀ S, 1 < S.card → ∃ f : Q → Q,
        (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) ∧
      ∃ w, M.IsSynchronizingWord w ∧ w.length = h Finset.univ := by
  classical
  let im (S : Finset Q) (w : List α) := S.image (fun q => M.evalFrom q w)
  have nilIm (S : Finset Q) : im S [] = S := by simp [im]
  have consIm (S : Finset Q) (a : α) (w : List α) :
      im S (a :: w) = im (S.image (fun q => M.step q a)) w := by
    simp [im, Finset.image_image, Function.comp_def, DFA.evalFrom_cons]
  have small (w : List α) : (im Finset.univ w).card ≤ 1 ↔ M.IsSynchronizingWord w := by
    constructor
    · intro b
      refine ⟨M.evalFrom M.start w, fun q => Finset.card_le_one.mp b _ ?_ _ ?_⟩ <;>
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rintro ⟨p, hp⟩
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hp q).trans (hp r).symm
  have ex (S : Finset Q) : ∃ k, ∃ w : List α, w.length = k ∧ (im S w).card ≤ 1 := by
    obtain ⟨w, hw⟩ := hs
    refine ⟨_, w, rfl, le_trans (Finset.card_le_card ?_) ((small w).2 hw)⟩
    exact Finset.image_subset_image (Finset.subset_univ S)
  let h (S : Finset Q) := Nat.find (ex S)
  have witness (S : Finset Q) :
      ∃ w : List α, w.length = h S ∧ (im S w).card ≤ 1 := Nat.find_spec (ex S)
  have minimal (S : Finset Q) (w : List α) (b : (im S w).card ≤ 1) :
      h S ≤ w.length := Nat.find_min' (ex S) ⟨w, rfl, b⟩
  have admiss (a : α) (S : Finset Q) : h S ≤ h (S.image (fun q => M.step q a)) + 1 := by
    obtain ⟨w, hw, hc⟩ := witness (S.image (fun q => M.step q a))
    simpa [hw] using minimal S (a :: w) (by rwa [consIm])
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro S
    constructor
    · intro hS
      obtain ⟨w, hw, hc⟩ := witness S
      have : w = [] := List.length_eq_zero_iff.mp (hw.trans hS)
      simpa [this, nilIm] using hc
    · intro hS
      simpa using minimal S [] (by simpa [nilIm] using hS)
  · intro S T sub
    obtain ⟨w, hw, hc⟩ := witness T
    rw [← hw]
    exact minimal S w ((Finset.card_le_card (Finset.image_subset_image sub)).trans hc)
  · intro S hS
    obtain ⟨w, hw, hc⟩ := witness S
    cases w with
    | nil => simp [nilIm] at hc; omega
    | cons a w =>
      refine ⟨_, admiss a, ?_⟩
      rw [consIm] at hc
      have hmin := minimal _ w hc
      simp at hw
      omega
  · obtain ⟨w, hw, hc⟩ := witness Finset.univ
    exact ⟨w, (small w).1 hc, hw⟩

theorem height_range {Q : Type*} [Fintype Q] [DecidableEq Q] (h : Finset Q → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) (S : Finset Q) :
    h S < 2 ^ Fintype.card Q := by
  classical
  have level (U : Finset Q) (k : ℕ) (hk : k ≤ h U) : ∃ T, h T = k := by
    induction hd : h U using Nat.strong_induction_on generalizing U with
    | h d ih =>
      by_cases same : k = h U
      · exact ⟨U, same.symm⟩
      have big : 1 < U.card := by
        by_contra! small
        have := (zero U).2 small
        omega
      obtain ⟨f, hf, hlt⟩ := down U big
      have := hf U
      exact ih _ (hd ▸ hlt) _ (by omega) rfl
  have sub : Finset.range (h S + 1) ⊆ (Finset.univ : Finset (Finset Q)).image h := by
    intro k hk
    obtain ⟨T, hT⟩ := level S k (by simpa using Finset.mem_range.mp hk)
    exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hT⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

theorem canonical_word {Q : Type*} [Fintype Q] [DecidableEq Q] (h : Finset Q → ℕ)
    (M : DFA {f : Q → Q // ∀ T, h T ≤ h (T.image f) + 1} Q)
    (step : ∀ q a, M.step q a = a.val q)
    (down : ∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (S : Finset Q) : ∃ w, (S.image (fun q => M.evalFrom q w)).card ≤ 1 := by
  by_cases small : S.card ≤ 1
  · exact ⟨[], by simpa using small⟩
  · obtain ⟨f, hf, hlt⟩ := down S (by omega)
    obtain ⟨w, hw⟩ := canonical_word h M step down (S.image f)
    exact ⟨⟨f, hf⟩ :: w, by simpa [Finset.image_image, Function.comp_def, DFA.evalFrom_cons, step] using hw⟩
termination_by h S

theorem canonical_bound {Q : Type*} [Fintype Q] [DecidableEq Q] (h : Finset Q → ℕ)
    (M : DFA {f : Q → Q // ∀ T, h T ≤ h (T.image f) + 1} Q)
    (step : ∀ q a, M.step q a = a.val q)
    (S : Finset Q) (w : List {f : Q → Q // ∀ T, h T ≤ h (T.image f) + 1}) :
    h S ≤ h (S.image (fun q => M.evalFrom q w)) + w.length := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    have ha := a.property S
    have ht := ih (S.image a.val)
    simp [Finset.image_image, Function.comp_def, DFA.evalFrom_cons, step] at ht ⊢
    omega
/-- The bounded finite calculation on at most six labeled states. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    h Finset.univ ≤ (n-1)^2

/-- The extremal problem for seven or more states. Each map that decreases
all subset labels by at most one must survive both rank tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    h Finset.univ ≤ (n-1)^2

theorem main : H1 → H2 → type_of% @CernyConjecture.cerny_conjecture := by
  intro small large α σ inst M hM
  classical
  let n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  let P : DFA α (Fin n) := ⟨fun i a => e (M.step (e.symm i) a), e M.start, ∅⟩
  have transport (q : σ) (w : List α) : P.evalFrom (e q) w = e (M.evalFrom q w) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [DFA.evalFrom_cons]
      change P.evalFrom (e (M.step (e.symm (e q)) a)) w = _
      rw [e.symm_apply_apply, ih]
  have equivReset (w : List α) : P.IsSynchronizingWord w ↔ M.IsSynchronizingWord w := by
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨e.symm p, fun q => e.injective ?_⟩
      rw [e.apply_symm_apply, ← transport, hp]
    · rintro ⟨q, hq⟩
      refine ⟨e q, fun p => ?_⟩
      rw [← e.apply_symm_apply p, transport, hq]
  obtain ⟨u, hu⟩ := hM
  obtain ⟨h, zero, mono, down, w, hw, length⟩ :=
    short_distances P ⟨u, (equivReset u).2 hu⟩
  refine ⟨w, (equivReset w).1 hw, ?_⟩
  rw [length]
  change h Finset.univ ≤ (n-1)^2
  have finiteH (S : Finset (Fin n)) : h S < 2^n := by
    simpa using height_range h zero down S
  by_cases few : n ≤ 6
  · exact small n few h zero mono finiteH down
  have hn : 7 ≤ n := by omega
  by_contra bad
  apply bad
  apply large n hn h zero mono finiteH down
  let A := {f : Fin n → Fin n // ∀ T, h T ≤ h (T.image f) + 1}
  let C : DFA A (Fin n) := ⟨fun q a => a.val q, e M.start, ∅⟩
  have step (q : Fin n) (a : A) : C.step q a = a.val q := rfl
  have cs : C.IsSynchronizing := by
    obtain ⟨v, hv⟩ := canonical_word h C step down Finset.univ
    exact ⟨v, sync_of_one C hv⟩
  have lower (v : List A) (hv : C.IsSynchronizingWord v) : h Finset.univ ≤ v.length := by
    obtain ⟨p, hp⟩ := hv
    have z : (Finset.univ.image (fun q => C.evalFrom q v)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro _ hx _ hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hp x).trans (hp y).symm
    simpa only [(zero _).2 z, Nat.zero_add] using canonical_bound h C step Finset.univ v
  intro f hf
  let a : A := ⟨f, hf⟩
  let r := (Finset.univ.image f).card
  have card : Fintype.card (Fin n) = n := Fintype.card_fin n
  have rank : (Finset.univ.image (fun q => C.evalFrom q [a])).card = r := rfl
  have positive : 1 ≤ r := Finset.card_pos.mpr
    ⟨f (e M.start), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  constructor
  · by_contra! lt
    obtain ⟨v, hv, hl⟩ := cerny_of_rank_four C cs (by simpa only [card] using hn) a
      (by rw [rank]; omega)
    rw [card] at hl
    exact bad ((lower v hv).trans hl)
  · by_contra! numeric
    obtain ⟨v, hv, hl⟩ := reset_length_of_rank C cs r positive
      (by simpa only [← Finset.card_univ] using (Finset.card_image_le (s := Finset.univ) (f := f)))
      [a] rank.le
    rw [card, List.length_singleton] at hl
    change 2^(r-1) * (n-r+3) ≤ (n-1)^2 + n + 1 at numeric
    have eq : 1 + (n-r) + 2 = n-r+3 := by omega
    rw [eq] at hl
    have := lower v hv
    omega

end OMA.R_CernyConjecture_cerny_conjecture_R3
