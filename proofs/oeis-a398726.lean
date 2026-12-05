import OMAStatements.S_oeis_a398726
import Mathlib

namespace OMA.P_oeis_a398726

open OMA.S_oeis_a398726
open Classical

private lemma minimalPeriod_le_of_isPeriodicPt {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (hn : 0 < n) (h : Function.IsPeriodicPt f n x) : Function.minimalPeriod f x ≤ n :=
  Nat.le_of_dvd hn h.minimalPeriod_dvd

/-- Every element under a permutation of a finite type has positive minimal period at most `|α|`. -/
private lemma minimalPeriod_bounds {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    1 ≤ Function.minimalPeriod σ x ∧ Function.minimalPeriod σ x ≤ Fintype.card α := by
  have hper : x ∈ Function.periodicPts σ := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    show (σ ^ orderOf σ) x = x
    rw [pow_orderOf_eq_one]; rfl
  have hpos : 0 < Function.minimalPeriod σ x := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj : Function.Injective (fun i : Fin (Function.minimalPeriod σ x) => σ^[i.val] x) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exfalso
      have hsub : σ^[j.val - i.val] x = x := by
        have h1 : σ^[i.val] (σ^[j.val - i.val] x) = σ^[i.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij.symm
        exact σ.injective.iterate i.val h1
      have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
      omega
    · exact Fin.ext heq
    · exfalso
      have hsub : σ^[i.val - j.val] x = x := by
        have h1 : σ^[j.val] (σ^[i.val - j.val] x) = σ^[j.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]; exact hij
        exact σ.injective.iterate j.val h1
      have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
      omega
  have hle : Function.minimalPeriod σ x ≤ Fintype.card α := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact ⟨hpos, hle⟩

/-- Every element in the orbit of `x` under `σ` has the same minimal period as `x`. -/
private lemma minimalPeriod_apply_perm {α : Type*} (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  have hiff : ∀ n : ℕ, Function.IsPeriodicPt σ n (σ x) ↔ Function.IsPeriodicPt σ n x := by
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']
    exact σ.injective.eq_iff
  by_cases hper : x ∈ Function.periodicPts σ
  · have hper' : σ x ∈ Function.periodicPts σ := by
      rcases hper with ⟨n, hn, h⟩
      exact ⟨n, hn, (hiff n).mpr h⟩
    have h1 : Function.minimalPeriod σ (σ x) ≤ Function.minimalPeriod σ x :=
      minimalPeriod_le_of_isPeriodicPt (Function.minimalPeriod_pos_of_mem_periodicPts hper)
        ((hiff _).mpr Function.iterate_minimalPeriod)
    have h2 : Function.minimalPeriod σ x ≤ Function.minimalPeriod σ (σ x) :=
      minimalPeriod_le_of_isPeriodicPt (Function.minimalPeriod_pos_of_mem_periodicPts hper')
        ((hiff _).mp Function.iterate_minimalPeriod)
    omega
  · have hper' : σ x ∉ Function.periodicPts σ := by
      rintro ⟨n, hn, h⟩
      exact hper ⟨n, hn, (hiff n).mp h⟩
    unfold Function.minimalPeriod
    rw [dif_neg hper, dif_neg hper']

private lemma minimalPeriod_iterate_perm {α : Type*} (σ : Equiv.Perm α) (x : α) (j : ℕ) :
    Function.minimalPeriod σ (σ^[j] x) = Function.minimalPeriod σ x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', minimalPeriod_apply_perm, ih]

/-- Orbit finset `{σ^j x | j < k}` when `minimalPeriod σ x = k`. -/
private noncomputable def orbitFinset {α : Type*} (σ : Equiv.Perm α) (x : α) (k : ℕ) : Finset α :=
  (Finset.univ : Finset (Fin k)).image (fun j => σ^[j.val] x)

private lemma orbitFinset_card {α : Type*} (σ : Equiv.Perm α) (x : α) {k : ℕ}
    (hk : Function.minimalPeriod σ x = k) :
    (orbitFinset σ x k).card = k := by
  dsimp [orbitFinset]
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exfalso
      have hsub : σ^[j.val - i.val] x = x := by
        have h1 : σ^[i.val] (σ^[j.val - i.val] x) = σ^[i.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij.symm
        exact σ.injective.iterate i.val h1
      have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
      omega
    · exact Fin.ext heq
    · exfalso
      have hsub : σ^[i.val - j.val] x = x := by
        have h1 : σ^[j.val] (σ^[i.val - j.val] x) = σ^[j.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]; exact hij
        exact σ.injective.iterate j.val h1
      have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
      omega

private lemma mem_orbitFinset_iff {α : Type*} (σ : Equiv.Perm α) (x : α) (k : ℕ) (y : α) :
    y ∈ orbitFinset σ x k ↔ ∃ j < k, σ^[j] x = y := by
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩

private lemma orbitFinset_closed {α : Type*} (σ : Equiv.Perm α) (x : α) {k : ℕ}
    (hk : Function.minimalPeriod σ x = k) (hk_pos : 1 ≤ k) :
    ∀ y, y ∈ orbitFinset σ x k ↔ σ y ∈ orbitFinset σ x k := by
  have hpk : σ^[k] x = x := by
    rw [← hk]; exact Function.iterate_minimalPeriod
  have hfwd : ∀ y, y ∈ orbitFinset σ x k → σ y ∈ orbitFinset σ x k := by
    intro y hy
    rw [mem_orbitFinset_iff] at hy ⊢
    obtain ⟨j, hj, rfl⟩ := hy
    by_cases hj1 : j + 1 < k
    · exact ⟨j + 1, hj1, by rw [Function.iterate_succ_apply']⟩
    · have hjk : j + 1 = k := by omega
      refine ⟨0, by omega, ?_⟩
      rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, hjk, hpk]
  intro y
  refine ⟨hfwd y, fun hsy => ?_⟩
  rw [mem_orbitFinset_iff] at hsy ⊢
  obtain ⟨j, hj, hjeq⟩ := hsy
  rcases j with _ | j'
  · refine ⟨k - 1, by omega, ?_⟩
    apply σ.injective
    rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos, hpk, ← hjeq]
    rfl
  · refine ⟨j', by omega, ?_⟩
    apply σ.injective
    rw [← Function.iterate_succ_apply' σ, hjeq]

/-- Two orbits of size `k` are either equal or disjoint. -/
private lemma orbitFinset_disjoint_of_not_mem {α : Type*} (σ : Equiv.Perm α) (x y : α) {k : ℕ}
    (hx : Function.minimalPeriod σ x = k) (_hy : Function.minimalPeriod σ y = k) (hk : 1 ≤ k)
    (hnot : y ∉ orbitFinset σ x k) :
    Disjoint (orbitFinset σ x k) (orbitFinset σ y k) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [mem_orbitFinset_iff] at hzy
  obtain ⟨j, hj, rfl⟩ := hzy
  have hstep : ∀ t : ℕ, σ^[t] y ∈ orbitFinset σ x k → y ∈ orbitFinset σ x k := by
    intro t
    induction t with
    | zero => exact id
    | succ t ih =>
      intro ht
      apply ih
      rw [orbitFinset_closed σ x hx hk]
      simpa [Function.iterate_succ_apply'] using ht
  exact hnot (hstep j hzx)

/-- Exact count of permutations of a finite type `α` (`|α| = m`) for which a fixed `x : α` has
minimal period `k` (`1 ≤ k ≤ m`): it is always `(m - 1)!`. -/
private lemma card_perm_minimalPeriod_eq {α : Type*} [Fintype α] (x : α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ Fintype.card α) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => Function.minimalPeriod σ x = k)).card =
      (Fintype.card α - 1).factorial := by
  set m := Fintype.card α
  let Sx := {y : α // y ≠ x}
  let Emb := Fin (k - 1) ↪ Sx
  let Comp (t : Emb) := {y : α // y ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ y}
  let T := Σ t : Emb, Equiv.Perm (Comp t)
  -- Build a bijection between `{σ : Perm α // minimalPeriod σ x = k}` and `T`!
  let fwd : {σ : Equiv.Perm α // Function.minimalPeriod σ x = k} → T := fun ⟨σ, hσ⟩ =>
    let t : Emb :=
      ⟨fun i => ⟨σ^[i.val + 1] x, by
          intro heq
          have hle := minimalPeriod_le_of_isPeriodicPt (by omega) heq
          omega⟩,
        fun i j hij => by
          have hv : σ^[i.val + 1] x = σ^[j.val + 1] x := congr_arg Subtype.val hij
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · exfalso
            have hsub : σ^[j.val - i.val] x = x := by
              have h1 : σ^[i.val + 1] (σ^[j.val - i.val] x) = σ^[i.val + 1] x := by
                rw [← Function.iterate_add_apply,
                  show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
                exact hv.symm
              exact σ.injective.iterate (i.val + 1) h1
            have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
            omega
          · exact Fin.ext heq
          · exfalso
            have hsub : σ^[i.val - j.val] x = x := by
              have h1 : σ^[j.val + 1] (σ^[i.val - j.val] x) = σ^[j.val + 1] x := by
                rw [← Function.iterate_add_apply,
                  show j.val + 1 + (i.val - j.val) = i.val + 1 by omega]
                exact hv
              exact σ.injective.iterate (j.val + 1) h1
            have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
            omega⟩
    have hcomp_iff : ∀ y : α, (y ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ y) ↔ y ∉ orbitFinset σ x k := by
      intro y
      rw [mem_orbitFinset_iff]
      constructor
      · rintro ⟨hyx, hyt⟩ ⟨j, hj, rfl⟩
        rcases j with _ | j'
        · exact hyx rfl
        · exact hyt ⟨j', by omega⟩ rfl
      · intro hnot
        refine ⟨fun h => hnot ⟨0, by omega, h.symm⟩, fun i hi => hnot ⟨i.val + 1, by omega, hi⟩⟩
    have hcl : ∀ y : α, (y ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ y) ↔
        (σ y ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ σ y) := by
      intro y; rw [hcomp_iff, hcomp_iff, not_iff_not]; exact orbitFinset_closed σ x hσ hk1 y
    let τ : Equiv.Perm (Comp t) :=
      { toFun := fun ⟨y, hy⟩ => ⟨σ y, (hcl y).mp hy⟩
        invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, (hcl (σ.symm y)).mpr (by simpa using hy)⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (σ.symm_apply_apply y)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
    ⟨t, τ⟩
  -- Build the inverse map `bwd : T → {σ : Perm α // minimalPeriod σ x = k}`!
  let cycEl (t : Emb) : Fin k → α := fun i =>
    if h : i.val = 0 then x else (t ⟨i.val - 1, by omega⟩).val
  have hcyc_inj : ∀ t : Emb, Function.Injective (cycEl t) := by
    intro t i j hij
    dsimp [cycEl] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (t ⟨j.val - 1, by omega⟩).property
    · exact absurd hij (t ⟨i.val - 1, by omega⟩).property
    · have heq := t.injective (Subtype.ext hij)
      have hv := congr_arg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
  let bwdFun (p : T) (y : α) : α :=
    if h : ∃ i : Fin k, cycEl p.1 i = y then
      let i := Classical.choose h
      cycEl p.1 ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    else
      have hy : y ≠ x ∧ ∀ i : Fin (k - 1), (p.1 i).val ≠ y := by
        refine ⟨fun hyx => h ⟨⟨0, by omega⟩, by simp [cycEl, hyx]⟩,
          fun i hi => h ⟨⟨i.val + 1, by omega⟩, by simp [cycEl, hi]⟩⟩
      (p.2 ⟨y, hy⟩).val
  let bwdInv (p : T) (y : α) : α :=
    if h : ∃ i : Fin k, cycEl p.1 i = y then
      let i := Classical.choose h
      cycEl p.1 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    else
      have hy : y ≠ x ∧ ∀ i : Fin (k - 1), (p.1 i).val ≠ y := by
        refine ⟨fun hyx => h ⟨⟨0, by omega⟩, by simp [cycEl, hyx]⟩,
          fun i hi => h ⟨⟨i.val + 1, by omega⟩, by simp [cycEl, hi]⟩⟩
      (p.2.symm ⟨y, hy⟩).val
  have hbwd_cyc : ∀ (p : T) (i : Fin k),
      bwdFun p (cycEl p.1 i) = cycEl p.1 ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro p i
    have hex : ∃ j : Fin k, cycEl p.1 j = cycEl p.1 i := ⟨i, rfl⟩
    dsimp [bwdFun]
    rw [dif_pos hex]
    have hch : Classical.choose hex = i := hcyc_inj p.1 (Classical.choose_spec hex)
    rw [hch]
  have hbwdInv_cyc : ∀ (p : T) (i : Fin k),
      bwdInv p (cycEl p.1 i) = cycEl p.1 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro p i
    have hex : ∃ j : Fin k, cycEl p.1 j = cycEl p.1 i := ⟨i, rfl⟩
    dsimp [bwdInv]
    rw [dif_pos hex]
    have hch : Classical.choose hex = i := hcyc_inj p.1 (Classical.choose_spec hex)
    rw [hch]
  have hcomp_not_cyc : ∀ (p : T) (z : Comp p.1), ¬ ∃ i : Fin k, cycEl p.1 i = z.val := by
    intro p z ⟨i, hi⟩
    dsimp [cycEl] at hi
    split_ifs at hi with h0
    · exact z.property.1 hi.symm
    · exact z.property.2 ⟨i.val - 1, by omega⟩ hi
  let hbwd_perm : T → Equiv.Perm α := fun p =>
    { toFun := bwdFun p
      invFun := bwdInv p
      left_inv := fun y => by
        by_cases h : ∃ i : Fin k, cycEl p.1 i = y
        · obtain ⟨i, rfl⟩ := h
          rw [hbwd_cyc, hbwdInv_cyc]
          congr 1; apply Fin.ext; dsimp
          have hi := i.isLt
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + k - 1 = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have h2 : i.val + 1 = k := by omega
            rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        · have hy : y ≠ x ∧ ∀ i : Fin (k - 1), (p.1 i).val ≠ y :=
            ⟨fun hyx => h ⟨⟨0, by omega⟩, by simp [cycEl, hyx]⟩,
              fun i hi => h ⟨⟨i.val + 1, by omega⟩, by simp [cycEl, hi]⟩⟩
          have h1 : bwdFun p y = (p.2 ⟨y, hy⟩).val := by dsimp [bwdFun]; rw [dif_neg h]
          rw [h1]
          have hnot : ¬ ∃ i : Fin k, cycEl p.1 i = (p.2 ⟨y, hy⟩).val := hcomp_not_cyc p (p.2 ⟨y, hy⟩)
          dsimp [bwdInv]; rw [dif_neg hnot]
          exact congr_arg Subtype.val (p.2.symm_apply_apply ⟨y, hy⟩)
      right_inv := fun y => by
        by_cases h : ∃ i : Fin k, cycEl p.1 i = y
        · obtain ⟨i, rfl⟩ := h
          rw [hbwdInv_cyc, hbwd_cyc]
          congr 1; apply Fin.ext; dsimp
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · have h1 : (0 + k - 1) % k = k - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h0, h1, Nat.sub_add_cancel hk1, Nat.mod_self]
          · have h1 : (i.val + k - 1) % k = i.val - 1 := by
              rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
        · have hy : y ≠ x ∧ ∀ i : Fin (k - 1), (p.1 i).val ≠ y :=
            ⟨fun hyx => h ⟨⟨0, by omega⟩, by simp [cycEl, hyx]⟩,
              fun i hi => h ⟨⟨i.val + 1, by omega⟩, by simp [cycEl, hi]⟩⟩
          have h1 : bwdInv p y = (p.2.symm ⟨y, hy⟩).val := by dsimp [bwdInv]; rw [dif_neg h]
          rw [h1]
          have hnot : ¬ ∃ i : Fin k, cycEl p.1 i = (p.2.symm ⟨y, hy⟩).val :=
            hcomp_not_cyc p (p.2.symm ⟨y, hy⟩)
          dsimp [bwdFun]; rw [dif_neg hnot]
          exact congr_arg Subtype.val (p.2.apply_symm_apply ⟨y, hy⟩) }
  have hbwd_iter : ∀ (p : T) (j : ℕ),
      (hbwd_perm p)^[j] x = cycEl p.1 ⟨j % k, Nat.mod_lt _ (by omega)⟩ := by
    intro p j
    induction j with
    | zero => simp [cycEl]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      show bwdFun p (cycEl p.1 ⟨j % k, _⟩) = _
      rw [hbwd_cyc]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hbwd_mp : ∀ p : T, Function.minimalPeriod (hbwd_perm p) x = k := by
    intro p
    have hpk : Function.IsPeriodicPt (hbwd_perm p) k x := by
      show (hbwd_perm p)^[k] x = x
      rw [hbwd_iter]
      have hfin : (⟨k % k, Nat.mod_lt k (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (Nat.mod_self k)
      rw [hfin]; simp [cycEl]
    have hle : Function.minimalPeriod (hbwd_perm p) x ≤ k :=
      minimalPeriod_le_of_isPeriodicPt (by omega) hpk
    have hpos : 0 < Function.minimalPeriod (hbwd_perm p) x :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, by omega, hpk⟩
    by_contra hne
    have hlt : Function.minimalPeriod (hbwd_perm p) x < k := by omega
    have heq : (hbwd_perm p)^[Function.minimalPeriod (hbwd_perm p) x] x = x :=
      Function.iterate_minimalPeriod
    rw [hbwd_iter] at heq
    have h0 : cycEl p.1 ⟨0, by omega⟩ = x := by simp [cycEl]
    have hinj := hcyc_inj p.1 (heq.trans h0.symm)
    have hv := congr_arg Fin.val hinj
    dsimp at hv
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  let bwd : T → {σ : Equiv.Perm α // Function.minimalPeriod σ x = k} :=
    fun p => ⟨hbwd_perm p, hbwd_mp p⟩
  have hequiv : {σ : Equiv.Perm α // Function.minimalPeriod σ x = k} ≃ T :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro y
        change bwdFun (fwd ⟨σ, hσ⟩) y = σ y
        have hcyc_eq : ∀ i : Fin k, cycEl (fwd ⟨σ, hσ⟩).1 i = σ^[i.val] x := by
          intro i
          dsimp only [cycEl]
          split_ifs with h0
          · rw [h0]; rfl
          · change σ^[i.val - 1 + 1] x = σ^[i.val] x
            rw [Nat.sub_add_cancel (by omega)]
        by_cases hy : y ∈ orbitFinset σ x k
        · rw [mem_orbitFinset_iff] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have h1 := hbwd_cyc (fwd ⟨σ, hσ⟩) ⟨j, hj⟩
          rw [hcyc_eq ⟨j, hj⟩, hcyc_eq] at h1
          rw [h1]
          simp only
          by_cases hj1 : j + 1 < k
          · rw [Nat.mod_eq_of_lt hj1, Function.iterate_succ_apply']
          · have hjk : j + 1 = k := by omega
            rw [hjk, Nat.mod_self, Function.iterate_zero_apply,
              ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, hjk,
              ← hσ, Function.iterate_minimalPeriod]
        · have hnot : ¬ ∃ i : Fin k, cycEl (fwd ⟨σ, hσ⟩).1 i = y := by
            rintro ⟨i, hi⟩
            rw [hcyc_eq i] at hi
            exact hy ((mem_orbitFinset_iff σ x k y).mpr ⟨i.val, i.isLt, hi⟩)
          dsimp only [bwdFun]; rw [dif_neg hnot]; rfl
      right_inv := fun ⟨t, τ⟩ => by
        have ht : (fwd (bwd ⟨t, τ⟩)).1 = t := by
          ext i
          show (hbwd_perm ⟨t, τ⟩)^[i.val + 1] x = (t i).val
          rw [hbwd_iter]
          have hfin : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hfin]; simp [cycEl]
        refine Sigma.ext ht ?_
        have hcast : ∀ (t' : Emb) (heq : t' = t) (τ' : Equiv.Perm (Comp t')),
            (∀ u : Comp t', (τ' u).val = (τ ⟨u.val, by rw [← heq]; exact u.property⟩).val) →
            HEq τ' τ := by
          intro t' heq τ' hval
          subst heq
          exact heq_of_eq (Equiv.ext fun u => Subtype.ext (hval u))
        refine hcast (fwd (bwd ⟨t, τ⟩)).1 ht (fwd (bwd ⟨t, τ⟩)).2 (fun u => ?_)
        change bwdFun ⟨t, τ⟩ u.val = _
        have hnot' : ¬ ∃ i : Fin k, cycEl t i = u.val := by
          have hu : u.val ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ u.val :=
            ⟨u.property.1, fun i => by
              have hti : (fwd (bwd ⟨t, τ⟩)).1 i = t i := congr_fun (congr_arg DFunLike.coe ht) i
              rw [← hti]; exact u.property.2 i⟩
          exact hcomp_not_cyc ⟨t, τ⟩ ⟨u.val, hu⟩
        dsimp only [bwdFun]; rw [dif_neg hnot'] }
  -- Compute `|T|`!
  have hcard_lhs : (Finset.univ.filter (fun σ : Equiv.Perm α => Function.minimalPeriod σ x = k)).card =
      Fintype.card {σ : Equiv.Perm α // Function.minimalPeriod σ x = k} := by
    rw [Fintype.card_subtype]
  rw [hcard_lhs, Fintype.card_congr hequiv, Fintype.card_sigma]
  have hcomp_card : ∀ t : Emb, Fintype.card (Comp t) = m - k := by
    intro t
    have hset : (Finset.univ.filter (fun y : α => y ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ y)) =
        Finset.univ \ (Finset.univ.image (cycEl t)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · rintro ⟨hyx, hyt⟩ ⟨i, hi⟩
        dsimp [cycEl] at hi; split_ifs at hi with h0
        · exact hyx hi.symm
        · exact hyt ⟨i.val - 1, by omega⟩ hi
      · intro hnot
        refine ⟨fun h => hnot ⟨⟨0, by omega⟩, by simp [cycEl, h]⟩,
          fun i hi => hnot ⟨⟨i.val + 1, by omega⟩, by simp [cycEl, hi]⟩⟩
    rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_image_of_injective _ (hcyc_inj t), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [Fintype.card_perm, hcomp_card]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard_Sx : Fintype.card Sx = m - 1 := by
    have h1 : Fintype.card {y : α // y = x} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1]
  rw [hcard_Sx, mul_comm]
  have hsub : m - 1 - (k - 1) = m - k := by omega
  rw [← hsub]
  exact Nat.factorial_mul_descFactorial (by omega)

/-- Upper bound on the number of permutations of `Fin n` in which two distinct elements `x ≠ y`
lie in DIFFERENT `k`-cycles: at most `(n - 2)!`. -/
private lemma card_perm_two_disjoint_k_cycles_le (n : ℕ) (x y : Fin n) (hxy : x ≠ y)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      Function.minimalPeriod σ x = k ∧ Function.minimalPeriod σ y = k ∧
      y ∉ orbitFinset σ x k)).card ≤ (n - 2).factorial := by
  by_cases h2k : 2 * k ≤ n
  · let Sxy := {z : Fin n // z ≠ x ∧ z ≠ y}
    let Emb := Fin (k - 1) ↪ Sxy
    let Comp (t : Emb) := {z : Fin n // z ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ z}
    let yIn (t : Emb) : Comp t := ⟨y, hxy.symm, fun i => (t i).property.2⟩
    let T := Σ t : Emb, {τ : Equiv.Perm (Comp t) // Function.minimalPeriod τ (yIn t) = k}
    let A := {σ : Equiv.Perm (Fin n) //
      Function.minimalPeriod σ x = k ∧ Function.minimalPeriod σ y = k ∧ y ∉ orbitFinset σ x k}
    -- Build an INJECTION `A → T`!
    let emb : A → T := fun ⟨σ, hx, hy, hnot⟩ =>
      let t : Emb :=
        ⟨fun i => ⟨σ^[i.val + 1] x, by
            refine ⟨?_, ?_⟩
            · intro heq
              have hle := minimalPeriod_le_of_isPeriodicPt (by omega) heq
              omega
            · intro heq; exact hnot ((mem_orbitFinset_iff σ x k y).mpr ⟨i.val + 1, by omega, heq⟩)⟩,
          fun i j hij => by
            have hv : σ^[i.val + 1] x = σ^[j.val + 1] x := congr_arg Subtype.val hij
            rcases lt_trichotomy i.val j.val with hlt | heq | hgt
            · exfalso
              have hsub : σ^[j.val - i.val] x = x := by
                have h1 : σ^[i.val + 1] (σ^[j.val - i.val] x) = σ^[i.val + 1] x := by
                  rw [← Function.iterate_add_apply,
                    show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
                  exact hv.symm
                exact σ.injective.iterate (i.val + 1) h1
              have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
              omega
            · exact Fin.ext heq
            · exfalso
              have hsub : σ^[i.val - j.val] x = x := by
                have h1 : σ^[j.val + 1] (σ^[i.val - j.val] x) = σ^[j.val + 1] x := by
                  rw [← Function.iterate_add_apply,
                    show j.val + 1 + (i.val - j.val) = i.val + 1 by omega]
                  exact hv
                exact σ.injective.iterate (j.val + 1) h1
              have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hsub
              omega⟩
      have hcomp_iff : ∀ z : Fin n, (z ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ z) ↔
          z ∉ orbitFinset σ x k := by
        intro z; rw [mem_orbitFinset_iff]
        constructor
        · rintro ⟨hzx, hzt⟩ ⟨j, hj, rfl⟩
          rcases j with _ | j'
          · exact hzx rfl
          · exact hzt ⟨j', by omega⟩ rfl
        · intro hn
          exact ⟨fun h => hn ⟨0, by omega, h.symm⟩, fun i hi => hn ⟨i.val + 1, by omega, hi⟩⟩
      have hcl : ∀ z : Fin n, (z ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ z) ↔
          (σ z ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ σ z) := by
        intro z; rw [hcomp_iff, hcomp_iff, not_iff_not]; exact orbitFinset_closed σ x hx hk1 z
      let τ : Equiv.Perm (Comp t) :=
        { toFun := fun ⟨z, hz⟩ => ⟨σ z, (hcl z).mp hz⟩
          invFun := fun ⟨z, hz⟩ => ⟨σ.symm z, (hcl (σ.symm z)).mpr (by simpa using hz)⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (σ.symm_apply_apply z)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (σ.apply_symm_apply z) }
      have hτ_iter : ∀ j : ℕ, (τ^[j] (yIn t)).val = σ^[j] y := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congr_arg σ ih
      have hτ_mp : Function.minimalPeriod τ (yIn t) = k := by
        have hper : Function.IsPeriodicPt τ k (yIn t) := by
          apply Subtype.ext; rw [hτ_iter]; change σ^[k] y = y
          rw [← hy]; exact Function.iterate_minimalPeriod
        have hle := minimalPeriod_le_of_isPeriodicPt (by omega) hper
        have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, by omega, hper⟩
        have hge : k ≤ Function.minimalPeriod τ (yIn t) := by
          rw [← hy]
          refine minimalPeriod_le_of_isPeriodicPt hpos ?_
          show σ^[Function.minimalPeriod τ (yIn t)] y = y
          rw [← hτ_iter]
          exact congr_arg Subtype.val Function.iterate_minimalPeriod
        omega
      ⟨t, ⟨τ, hτ_mp⟩⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨σ1, hx1, hy1, hnot1⟩ ⟨σ2, hx2, hy2, hnot2⟩ heq
      have ht : (emb ⟨σ1, hx1, hy1, hnot1⟩).1 = (emb ⟨σ2, hx2, hy2, hnot2⟩).1 := congr_arg Sigma.fst heq
      have hiter_eq : ∀ j < k, σ1^[j] x = σ2^[j] x := by
        intro j hj
        rcases j with _ | j'
        · rfl
        · have hi := congr_arg (fun f : Emb => (f ⟨j', by omega⟩).val) ht
          exact hi
      apply Subtype.ext; apply Equiv.ext; intro z
      by_cases hz : z ∈ orbitFinset σ1 x k
      · rw [mem_orbitFinset_iff] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        by_cases hj1 : j + 1 < k
        · calc σ1 (σ1^[j] x) = σ1^[j + 1] x := (Function.iterate_succ_apply' σ1 j x).symm
            _ = σ2^[j + 1] x := hiter_eq (j + 1) hj1
            _ = σ2 (σ2^[j] x) := Function.iterate_succ_apply' σ2 j x
            _ = σ2 (σ1^[j] x) := by rw [hiter_eq j hj]
        · have hjk : j + 1 = k := by omega
          calc σ1 (σ1^[j] x) = σ1^[k] x := by rw [← hjk, Function.iterate_succ_apply']
            _ = x := by rw [← hx1]; exact Function.iterate_minimalPeriod
            _ = σ2^[k] x := by rw [← hx2]; exact Function.iterate_minimalPeriod.symm
            _ = σ2 (σ2^[j] x) := by rw [← hjk, Function.iterate_succ_apply']
            _ = σ2 (σ1^[j] x) := by rw [hiter_eq j hj]
      · have hz1 : z ≠ x ∧ ∀ i : Fin (k - 1), ((emb ⟨σ1, hx1, hy1, hnot1⟩).1 i).val ≠ z := by
          refine ⟨fun h => hz ((mem_orbitFinset_iff _ _ _ _).mpr ⟨0, by omega, h.symm⟩),
            fun i hi => hz ((mem_orbitFinset_iff _ _ _ _).mpr ⟨i.val + 1, by omega, hi⟩)⟩
        have hz2 : z ≠ x ∧ ∀ i : Fin (k - 1), ((emb ⟨σ2, hx2, hy2, hnot2⟩).1 i).val ≠ z := by
          rwa [← ht]
        have hτ_heq : HEq (emb ⟨σ1, hx1, hy1, hnot1⟩).2 (emb ⟨σ2, hx2, hy2, hnot2⟩).2 :=
          (Sigma.ext_iff.mp heq).2
        have hval_eq : ∀ (t1 t2 : Emb) (h12 : t1 = t2)
            (p1 : {τ : Equiv.Perm (Comp t1) // Function.minimalPeriod τ (yIn t1) = k})
            (p2 : {τ : Equiv.Perm (Comp t2) // Function.minimalPeriod τ (yIn t2) = k})
            (hp : HEq p1 p2) (u1 : Comp t1) (u2 : Comp t2) (hu : u1.val = u2.val),
            (p1.1 u1).val = (p2.1 u2).val := by
          intro t1 t2 h12 p1 p2 hp u1 u2 hu
          subst h12; cases eq_of_heq hp; have : u1 = u2 := Subtype.ext hu; rw [this]
        exact hval_eq _ _ ht _ _ hτ_heq ⟨z, hz1⟩ ⟨z, hz2⟩ rfl
    have hcard_le : Fintype.card A ≤ Fintype.card T := Fintype.card_le_of_injective emb hemb_inj
    have hcard_A : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        Function.minimalPeriod σ x = k ∧ Function.minimalPeriod σ y = k ∧
        y ∉ orbitFinset σ x k)).card = Fintype.card A := by
      rw [Fintype.card_subtype]
    rw [hcard_A]
    refine hcard_le.trans (le_of_eq ?_)
    rw [Fintype.card_sigma]
    have hcomp_card : ∀ t : Emb, Fintype.card (Comp t) = n - k := by
      intro t
      let f : Fin k → Fin n := fun i =>
        if h : i.val = 0 then x else (t ⟨i.val - 1, by omega⟩).val
      have hfinj : Function.Injective f := by
        intro i j hij; dsimp [f] at hij; split_ifs at hij with hi hj hj
        · exact Fin.ext (by omega)
        · exact absurd hij.symm (t ⟨j.val - 1, by omega⟩).property.1
        · exact absurd hij (t ⟨i.val - 1, by omega⟩).property.1
        · have hv := congr_arg Fin.val (t.injective (Subtype.ext hij)); dsimp at hv
          exact Fin.ext (by omega)
      have hset : Finset.univ.filter (fun z : Fin n => z ≠ x ∧ ∀ i : Fin (k - 1), (t i).val ≠ z) =
          Finset.univ \ (Finset.univ.image f) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image]
        constructor
        · rintro ⟨hzx, hzt⟩ ⟨i, hi⟩; dsimp [f] at hi; split_ifs at hi with h0
          · exact hzx hi.symm
          · exact hzt ⟨i.val - 1, by omega⟩ hi
        · intro hn
          exact ⟨fun h => hn ⟨⟨0, by omega⟩, by simp [f, h]⟩,
            fun i hi => hn ⟨⟨i.val + 1, by omega⟩, by simp [f, hi]⟩⟩
      rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    have hfiber : ∀ t : Emb,
        Fintype.card {τ : Equiv.Perm (Comp t) // Function.minimalPeriod τ (yIn t) = k} =
          (n - k - 1).factorial := by
      intro t
      rw [Fintype.card_subtype]
      have h := card_perm_minimalPeriod_eq (yIn t) hk1 (by rw [hcomp_card]; omega)
      rw [hcomp_card] at h
      convert h
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin]
    have hcard_Sxy : Fintype.card Sxy = n - 2 := by
      have hset : Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y) =
          Finset.univ \ ({x, y} : Finset (Fin n)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hxy]
    rw [hcard_Sxy, mul_comm]
    have hsub : n - 2 - (k - 1) = n - k - 1 := by omega
    rw [← hsub]
    exact Nat.factorial_mul_descFactorial (by omega)
  · -- When `2 * k > n`, no permutation can have two disjoint `k`-cycles!
    have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        Function.minimalPeriod σ x = k ∧ Function.minimalPeriod σ y = k ∧
        y ∉ orbitFinset σ x k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro σ _ ⟨hx, hy, hnot⟩
      have hdisj := orbitFinset_disjoint_of_not_mem σ x y hx hy hk1 hnot
      have hle : (orbitFinset σ x k ∪ orbitFinset σ y k).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (orbitFinset σ x k ∪ orbitFinset σ y k)
      rw [Finset.card_union_of_disjoint hdisj, orbitFinset_card σ x hx, orbitFinset_card σ y hy] at hle
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_sdiff_pairs {α : Type*} [DecidableEq α] (A : Finset α)
    (f : α → Finset α) (k : ℕ) (hsub : ∀ x ∈ A, f x ⊆ A) (hcard : ∀ x ∈ A, (f x).card = k) :
    ((A ×ˢ A).filter (fun p => p.2 ∉ f p.1)).card = A.card * (A.card - k) := by
  have hfib : ((A ×ˢ A).filter (fun p => p.2 ∉ f p.1)).card =
      ∑ x ∈ A, (A \ f x).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.card_filter]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [hfib]
  have hterm : ∀ x ∈ A, (A \ f x).card = A.card - k := by
    intro x hx
    rw [Finset.card_sdiff_of_subset (hsub x hx), hcard x hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Core upper and lower bounds for each cycle length `k ∈ [1, n]`. -/
private lemma cycle_count_bounds (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∃ x : Fin n, Function.minimalPeriod σ x = k)).card
    k * c ≤ n.factorial ∧ 2 * k * n.factorial ≤ 2 * k * (k * c) + n.factorial := by
  intro c
  let S (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun x : Fin n => Function.minimalPeriod σ x = k)
  -- First moment: `∑ σ, (S σ).card = n!`.
  have hsum1 : ∑ σ : Equiv.Perm (Fin n), (S σ).card = n.factorial := by
    have hswap : ∑ σ : Equiv.Perm (Fin n), (S σ).card =
        ∑ x : Fin n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          Function.minimalPeriod σ x = k)).card := by
      simp only [S, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ x : Fin n,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod σ x = k)).card =
          (n - 1).factorial := fun x => by
      have h := card_perm_minimalPeriod_eq x hk1 (by rw [Fintype.card_fin]; exact hkn)
      rw [Fintype.card_fin] at h
      convert h
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  -- Second moment: `∑ σ, (S σ).card * ((S σ).card - k) ≤ n!`.
  have hsum2 : ∑ σ : Equiv.Perm (Fin n), (S σ).card * ((S σ).card - k) ≤ n.factorial := by
    let D (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
      (S σ ×ˢ S σ).filter (fun p => p.2 ∉ orbitFinset σ p.1 k)
    have hD_card : ∀ σ : Equiv.Perm (Fin n), (D σ).card = (S σ).card * ((S σ).card - k) := by
      intro σ
      refine card_sdiff_pairs (S σ) (fun x => orbitFinset σ x k) k ?_ ?_
      · intro x hx z hz
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [mem_orbitFinset_iff] at hz; obtain ⟨j, _, rfl⟩ := hz
        rw [minimalPeriod_iterate_perm, hx]
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact orbitFinset_card σ x hx
    simp_rw [← hD_card]
    -- Swap sums over `σ` and pairs `(x, y)` with `x ≠ y`!
    have hD_swap : ∑ σ : Equiv.Perm (Fin n), (D σ).card =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            Function.minimalPeriod σ p.1 = k ∧ Function.minimalPeriod σ p.2 = k ∧
            p.2 ∉ orbitFinset σ p.1 k)).card := by
      have hpad : ∀ σ : Equiv.Perm (Fin n),
          (D σ).card =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
            if Function.minimalPeriod σ p.1 = k ∧ Function.minimalPeriod σ p.2 = k ∧
               p.2 ∉ orbitFinset σ p.1 k then 1 else 0 := by
        intro σ
        dsimp [D]
        rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hx, hy⟩, hnot⟩
          refine ⟨?_, hx, hy, hnot⟩
          rintro rfl
          exact hnot ((mem_orbitFinset_iff σ x k x).mpr ⟨0, by omega, rfl⟩)
        · rintro ⟨_, hx, hy, hnot⟩
          exact ⟨⟨hx, hy⟩, hnot⟩
      simp_rw [hpad]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_filter]
    rw [hD_swap]
    rcases le_or_gt 2 n with hn2 | hn1
    · calc ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
                Function.minimalPeriod σ p.1 = k ∧ Function.minimalPeriod σ p.2 = k ∧
                p.2 ∉ orbitFinset σ p.1 k)).card
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
              (n - 2).factorial :=
            Finset.sum_le_sum (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact card_perm_two_disjoint_k_cycles_le n p.1 p.2 hp hk1 hkn)
        _ = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).card *
              (n - 2).factorial := by rw [Finset.sum_const, smul_eq_mul]
        _ = n.factorial := by
            have hcard_pairs : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).card =
                n * (n - 1) := by
              have hset : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) =
                  Finset.univ.offDiag := by
                ext ⟨x, y⟩; simp [Finset.mem_offDiag]
              rw [hset, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
              exact (Nat.mul_sub_one n n).symm
            rw [hcard_pairs]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
            simp [Nat.factorial_succ, mul_assoc]
    · have hempty : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _; omega
      rw [hempty, Finset.sum_empty]; exact Nat.zero_le _
  -- Pointwise trichotomy: `(S σ).card = 0 ∨ (S σ).card = k ∨ 2 * k ≤ (S σ).card`!
  have htrich : ∀ σ : Equiv.Perm (Fin n),
      (S σ).card = 0 ∨ (S σ).card = k ∨ 2 * k ≤ (S σ).card := by
    intro σ
    by_cases h0 : (S σ).card = 0
    · exact Or.inl h0
    · right
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hx_mp : Function.minimalPeriod σ x = k := (Finset.mem_filter.mp hx).2
      have hsubx : orbitFinset σ x k ⊆ S σ := by
        intro z hz; rw [mem_orbitFinset_iff] at hz; obtain ⟨j, _, rfl⟩ := hz
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [minimalPeriod_iterate_perm, hx_mp]
      by_cases heq : S σ = orbitFinset σ x k
      · left; rw [heq, orbitFinset_card σ x hx_mp]
      · right
        have hss : orbitFinset σ x k ⊂ S σ := ssubset_iff_subset_ne.mpr ⟨hsubx, fun h => heq h.symm⟩
        obtain ⟨y, hyS, hynot⟩ := Finset.exists_of_ssubset hss
        have hy_mp : Function.minimalPeriod σ y = k := (Finset.mem_filter.mp hyS).2
        have hsuby : orbitFinset σ y k ⊆ S σ := by
          intro z hz; rw [mem_orbitFinset_iff] at hz; obtain ⟨j, _, rfl⟩ := hz
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [minimalPeriod_iterate_perm, hy_mp]
        have hdisj := orbitFinset_disjoint_of_not_mem σ x y hx_mp hy_mp hk1 hynot
        have hunion : orbitFinset σ x k ∪ orbitFinset σ y k ⊆ S σ := Finset.union_subset hsubx hsuby
        have hle := Finset.card_le_card hunion
        rw [Finset.card_union_of_disjoint hdisj, orbitFinset_card σ x hx_mp,
          orbitFinset_card σ y hy_mp] at hle
        omega
  -- Express `k * c` as `∑ σ, if 0 < (S σ).card then k else 0`.
  have hkc : k * c = ∑ σ : Equiv.Perm (Fin n), if 0 < (S σ).card then k else 0 := by
    have hiff : ∀ σ : Equiv.Perm (Fin n),
        (∃ x : Fin n, Function.minimalPeriod σ x = k) ↔ 0 < (S σ).card := by
      intro σ; rw [Finset.card_pos]; simp [S, Finset.Nonempty]
    simp only [c, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl (fun σ _ => if_congr (hiff σ) rfl rfl)
  constructor
  · -- Upper bound: `k * c ≤ ∑ σ, (S σ).card = n!`.
    rw [hkc, ← hsum1]
    refine Finset.sum_le_sum (fun σ _ => ?_)
    rcases htrich σ with h0 | hk | h2k <;> split_ifs <;> omega
  · -- Lower bound: `2 * k * n! ≤ 2 * k * (k * c) + n!`.
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        2 * k * (S σ).card ≤
          2 * k * (if 0 < (S σ).card then k else 0) + (S σ).card * ((S σ).card - k) := by
      intro σ
      rcases htrich σ with h0 | hk | h2k
      · rw [h0]; simp
      · rw [hk, if_pos (by omega)]; simp
      · rw [if_pos (by omega)]
        set s := (S σ).card
        have hsub_mul : s * (s - k) + s * k = s * s := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        nlinarith
    calc 2 * k * n.factorial
        = ∑ σ : Equiv.Perm (Fin n), 2 * k * (S σ).card := by rw [← hsum1, Finset.mul_sum]
      _ ≤ ∑ σ : Equiv.Perm (Fin n),
            (2 * k * (if 0 < (S σ).card then k else 0) + (S σ).card * ((S σ).card - k)) :=
          Finset.sum_le_sum (fun σ _ => hpt σ)
      _ = 2 * k * (k * c) + ∑ σ : Equiv.Perm (Fin n), (S σ).card * ((S σ).card - k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hkc]
      _ ≤ 2 * k * (k * c) + n.factorial := Nat.add_le_add_left hsum2 _

/-- Swap the double sum defining `a398726 n`. -/
private lemma a398726_eq_sum_Icc (n : ℕ) :
    a398726 n = ∑ k ∈ Finset.Icc 1 n,
      k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∃ x : Fin n, Function.minimalPeriod σ x = k)).card := by
  dsimp [a398726]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ k ∈ distinctCycleSizes σ, k =
      ∑ k ∈ Finset.Icc 1 n, if ∃ x : Fin n, Function.minimalPeriod σ x = k then k else 0 := by
    intro σ
    have hsub : distinctCycleSizes σ ⊆ Finset.Icc 1 n := by
      intro k hk
      simp only [distinctCycleSizes, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨x, rfl⟩ := hk
      have hb := minimalPeriod_bounds σ x
      simp only [Finset.mem_Icc, Fintype.card_fin] at hb ⊢
      exact hb
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [distinctCycleSizes, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      have hb := minimalPeriod_bounds σ x
      simp only [Fintype.card_fin] at hb
      exact ⟨hb, x, rfl⟩
    · rintro ⟨_, hx⟩; exact hx
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.card_filter, Finset.mul_sum]; exact Finset.sum_congr rfl (fun σ _ => by split_ifs <;> ring)

/-- Elementary bound on the harmonic sum: `∑_{k=1}^n (1/k : ℝ) ≤ m + n / m` for any `1 ≤ m`. -/
private lemma harmonic_le (n m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ (m : ℝ) + (n : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc 1 n =
      (Finset.Icc 1 n).filter (fun k => k ≤ m) ∪ (Finset.Icc 1 n).filter (fun k => m < k) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hk; rcases le_or_gt k m with h | h; exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint ((Finset.Icc 1 n).filter (fun k => k ≤ m))
      ((Finset.Icc 1 n).filter (fun k => m < k)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 : ℝ) / (k : ℝ) ≤ (m : ℝ) := by
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 : ℝ) / (k : ℝ)
        ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 : ℝ) :=
          Finset.sum_le_sum (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
            exact div_le_one_of_le₀ hk1 (by linarith))
      _ = (((Finset.Icc 1 n).filter (fun k => k ≤ m)).card : ℝ) := by simp
      _ ≤ (m : ℝ) := by
          have hsub : (Finset.Icc 1 n).filter (fun k => k ≤ m) ⊆ Finset.Icc 1 m := by
            intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          have hcard : ((Finset.Icc 1 n).filter (fun k => k ≤ m)).card ≤ m := by
            calc ((Finset.Icc 1 n).filter (fun k => k ≤ m)).card
                ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
              _ = m := by simp
          exact_mod_cast hcard
  have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => m < k), (1 : ℝ) / (k : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => m < k), (1 : ℝ) / (k : ℝ)
        ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => m < k), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            have hkm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hk.2)
            exact one_div_le_one_div_of_le hm_pos hkm)
      _ = (((Finset.Icc 1 n).filter (fun k => m < k)).card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : ((Finset.Icc 1 n).filter (fun k => m < k)).card ≤ n := by
            calc ((Finset.Icc 1 n).filter (fun k => m < k)).card
                ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
              _ = n := by simp
          exact_mod_cast hcard
      _ = (n : ℝ) / (m : ℝ) := by ring
  linarith

lemma prove_a398726 :
    Filter.Tendsto
      (fun n : ℕ => (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)))
      Filter.atTop (nhds 1) := by
  -- Sandwich: `1 - (1 / (2 * n)) * H_n ≤ a(n) / (n * n!) ≤ 1` for all `n ≥ 1`!
  have hupper : ∀ n : ℕ, 1 ≤ n →
      (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) ≤ 1 := by
    intro n hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * (n.factorial : ℝ) := by
      have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    rw [div_le_one hden_pos]
    have hnat : a398726 n ≤ n * n.factorial := by
      rw [a398726_eq_sum_Icc]
      calc ∑ k ∈ Finset.Icc 1 n, k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              ∃ x : Fin n, Function.minimalPeriod σ x = k)).card
          ≤ ∑ _k ∈ Finset.Icc 1 n, n.factorial :=
            Finset.sum_le_sum (fun k hk => by
              simp only [Finset.mem_Icc] at hk
              exact (cycle_count_bounds n k hk.1 hk.2).1)
        _ = n * n.factorial := by simp
    exact_mod_cast hnat
  have hlower : ∀ n : ℕ, 1 ≤ n →
      1 - ((Nat.sqrt n + 1 : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (Nat.sqrt n + 1 : ℝ))) ≤
        (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (n.factorial : ℝ) * (1 - (1 : ℝ) / (2 * (k : ℝ))) ≤
          ((k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            ∃ x : Fin n, Function.minimalPeriod σ x = k)).card : ℕ) : ℝ) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hlb := (cycle_count_bounds n k hk.1 hk.2).2
      have hlbR : (2 * (k : ℝ)) * (n.factorial : ℝ) ≤
          (2 * (k : ℝ)) * ((k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            ∃ x : Fin n, Function.minimalPeriod σ x = k)).card : ℕ) : ℝ) + (n.factorial : ℝ) := by
        exact_mod_cast hlb
      have hk_pos : (0 : ℝ) < (2 * (k : ℝ)) := by
        have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (n.factorial : ℝ) * (1 - (1 : ℝ) / (2 * (k : ℝ))) * (2 * (k : ℝ)) =
          (2 * (k : ℝ)) * (n.factorial : ℝ) - (n.factorial : ℝ) := by
        field_simp [hk_ne]
      nlinarith
    have hsum_lb : (n.factorial : ℝ) * ((n : ℝ) - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤
        (a398726 n : ℝ) := by
      rw [a398726_eq_sum_Icc, Nat.cast_sum]
      calc (n.factorial : ℝ) * ((n : ℝ) - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ))
          = ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) * (1 - (1 : ℝ) / (2 * (k : ℝ))) := by
            have h1 : ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by simp
            have h2 : ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) * (1 - (1 : ℝ) / (2 * (k : ℝ))) =
                (n.factorial : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 - (1 : ℝ) / (2 * (k : ℝ))) := by
              rw [Finset.mul_sum]
            have h3 : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ)) =
                (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by ring)
            rw [h2, Finset.sum_sub_distrib, h1, h3]
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ((k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              ∃ x : Fin n, Function.minimalPeriod σ x = k)).card : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
    have hharm := harmonic_le n (Nat.sqrt n + 1) (by omega)
    have hms_pos : (0 : ℝ) < (Nat.sqrt n + 1 : ℝ) := by positivity
    have hdiv : 1 - (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤
        (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hlhs : (1 - 1 / (2 * (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) *
          ((n : ℝ) * (n.factorial : ℝ)) =
          (n.factorial : ℝ) * ((n : ℝ) - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have herr : (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤
        (Nat.sqrt n + 1 : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (Nat.sqrt n + 1 : ℝ)) := by
      have hcast : ((Nat.sqrt n + 1 : ℕ) : ℝ) = (Nat.sqrt n + 1 : ℝ) := by push_cast; rfl
      rw [hcast] at hharm
      have h1 : (1 / (2 * (n : ℝ))) * ((Nat.sqrt n + 1 : ℝ) + (n : ℝ) / (Nat.sqrt n + 1 : ℝ)) =
          (Nat.sqrt n + 1 : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (Nat.sqrt n + 1 : ℝ)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hms_pos]
      have hpos_coeff : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
      calc (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)
          ≤ (1 / (2 * (n : ℝ))) * ((Nat.sqrt n + 1 : ℝ) + (n : ℝ) / (Nat.sqrt n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm hpos_coeff
        _ = (Nat.sqrt n + 1 : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (Nat.sqrt n + 1 : ℝ)) := h1
    linarith
  -- Squeeze theorem via `Metric.tendsto_atTop`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 1 ((K + 1) ^ 2), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnK2 : (K + 1) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hsqrt_ge : K + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hnK2)
  have hsqrt_le : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    exact_mod_cast (by simpa [sq] using this)
  have hup := hupper n hn1
  have hlo := hlower n hn1
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  have hs_ge : (K + 1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hsqrt_ge
  have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by linarith
  have hsq_pos : (0 : ℝ) < (Nat.sqrt n + 1 : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm2 : 1 / (2 * (Nat.sqrt n + 1 : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hK_lt : 2 < ε * (K : ℝ) := by
      have := (div_lt_iff₀ hε).mp hK; linarith
    nlinarith
  have hterm1 : (Nat.sqrt n + 1 : ℝ) / (2 * (n : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hK_lt : 2 < ε * (K : ℝ) := by
      have := (div_lt_iff₀ hε).mp hK; linarith
    -- `(sqrt n + 1) < (ε / 2) * (2 * n) = ε * n`, since `n ≥ (sqrt n)^2 ≥ (K+1) * sqrt n`!
    have hns : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by nlinarith
    have h1 : (Nat.sqrt n + 1 : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by linarith
    have h2 : 2 < ε * (Nat.sqrt n : ℝ) := by nlinarith
    nlinarith
  linarith

end OMA.P_oeis_a398726

theorem OMA.solution : type_of% @OMA.S_oeis_a398726.main :=
  OMA.P_oeis_a398726.prove_a398726
