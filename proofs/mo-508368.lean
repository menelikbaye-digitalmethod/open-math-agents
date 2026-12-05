import OMAStatements.S_mo_508368
import Mathlib

open Function
open scoped BigOperators

namespace OMA

open S_mo_508368

private theorem heightStep {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) (x : Fin n) (hx : x ≠ r) :
    Nat.find (show ∃ j, f^[j] x = r from ⟨k, h x⟩) =
      Nat.find (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩) + 1 := by
  let m := Nat.find (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩)
  apply (Nat.find_eq_iff _).2
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply]
    exact Nat.find_spec (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩)
  · intro j hj hj'
    cases j with
    | zero => exact hx hj'
    | succ j =>
      rw [Function.iterate_succ_apply] at hj'
      have hm : m ≤ j := Nat.find_min' _ hj'
      omega

private theorem zeroHeight {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) (x : Fin n) :
    Nat.find (show ∃ j, f^[j] x = r from ⟨k, h x⟩) = 0 ↔ x = r := by
  constructor
  · intro hd
    have hs := Nat.find_spec (show ∃ j, f^[j] x = r from ⟨k, h x⟩)
    simpa [hd] using hs
  · intro hx
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show f^[0] x = r from hx))

private theorem rootFixed {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) : f r = r := by
  calc
    f r = f (f^[k] r) := congrArg f (h r).symm
    _ = f^[k.succ] r := (Function.iterate_succ_apply' _ _ _).symm
    _ = f^[k] (f r) := Function.iterate_succ_apply _ _ _
    _ = r := h _

private theorem rangeOne {n k : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    (Set.range (f^[k])).encard = 1 ↔ ∃ r, ∀ x, f^[k] x = r := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Set.encard_eq_one.mp h
    refine ⟨r, fun x => ?_⟩
    have hx : f^[k] x ∈ Set.range (f^[k]) := Set.mem_range_self x
    rwa [hr, Set.mem_singleton_iff] at hx
  · rintro ⟨r, hr⟩
    apply Set.encard_eq_one.mpr
    refine ⟨r, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_singleton_iff.mpr (hr x)
    · rintro rfl
      exact ⟨⟨0, hn⟩, hr _⟩

private noncomputable def toParents {n k : ℕ}
    (f : Fin n → Fin n) (r : Fin n) (hr : ∀ x, f^[k] x = r) :
    Σ d : depthProfiles n k, ∀ x : Fin n, parents d.val x := by
  let depth (x : Fin n) : ℕ := Nat.find (show ∃ j, f^[j] x = r from ⟨k, hr x⟩)
  let d (x : Fin n) : Fin (k + 1) := ⟨depth x, Nat.lt_succ_of_le (Nat.find_min' _ (hr x))⟩
  have hd0 (x) : d x = 0 ↔ x = r := by
    rw [← Fin.val_inj]
    exact zeroHeight hr x
  have hd : d ∈ depthProfiles n k := by
    have heq : Finset.univ.filter (fun x => d x = 0) = {r} := by
      ext x
      simp [hd0]
    simp [depthProfiles, heq]
  refine ⟨⟨d, hd⟩, fun x => ⟨f x, ?_⟩⟩
  simp only [parents, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : d x = 0
  · rw [if_pos hx, (hd0 x).mp hx]
    exact rootFixed hr
  · rw [if_neg hx]
    exact (heightStep hr x (fun h => hx ((hd0 x).mpr h))).symm

private theorem uniqueRoot {n k : ℕ} (d : depthProfiles n k) :
    ∃ r, ∀ x, d.val x = 0 ↔ x = r := by
  have h : (Finset.univ.filter (fun x => d.val x = 0)).card = 1 :=
    (Finset.mem_filter.mp d.prop).2
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h
  refine ⟨r, fun x => ?_⟩
  simpa using congrArg (fun s : Finset (Fin n) => x ∈ s) hr

private theorem iterateDepth {n k : ℕ} (d : depthProfiles n k)
    (P : ∀ x : Fin n, parents d.val x) (j : ℕ) (x : Fin n) :
    (d.val (((fun y => (P y).val)^[j]) x) : ℕ) = (d.val x : ℕ) - j := by
  let f (y : Fin n) := (P y).val
  have hstep (y : Fin n) : (d.val (f y) : ℕ) = (d.val y : ℕ) - 1 := by
    have h := (Finset.mem_filter.mp (P y).prop).2
    by_cases hy : d.val y = 0
    · rw [if_pos hy] at h
      simp [f, h, hy]
    · rw [if_neg hy] at h
      change (d.val (f y) : ℕ) + 1 = (d.val y : ℕ) at h
      omega
  change (d.val ((f^[j]) x) : ℕ) = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', hstep, ih]
    omega

private theorem reachesRoot {n k : ℕ} (d : depthProfiles n k)
    (P : ∀ x : Fin n, parents d.val x) {r : Fin n}
    (hr : ∀ x, d.val x = 0 ↔ x = r) :
    ∀ x, (((fun y => (P y).val)^[k]) x) = r := by
  intro x
  apply (hr _).mp
  apply Fin.ext
  rw [iterateDepth]
  exact Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (d.val x).isLt)

private theorem parentTupleExt {n k : ℕ}
    {p q : Σ d : depthProfiles n k, ∀ x : Fin n, parents d.val x}
    (hd : p.1 = q.1) (hpq : ∀ x, (p.2 x).val = (q.2 x).val) : p = q := by
  rcases p with ⟨d, P⟩
  rcases q with ⟨d', Q⟩
  change d = d' at hd
  subst d'
  exact congrArg (Sigma.mk d) (funext fun x => Subtype.ext (hpq x))

private theorem parentsCount {n k : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1} =
      Nat.card (Σ d : depthProfiles n k, ∀ x : Fin n, parents d.val x) := by
  classical
  let L := {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1}
  let R := Σ d : depthProfiles n k, ∀ x : Fin n, parents d.val x
  let encode (f : L) : R :=
    let h := (rangeOne hn f.val).mp f.prop
    toParents f.val h.choose h.choose_spec
  let decode (p : R) : L :=
    let h := uniqueRoot p.1
    ⟨fun x => (p.2 x).val,
      (rangeOne hn _).mpr ⟨h.choose, reachesRoot p.1 p.2 h.choose_spec⟩⟩
  apply Nat.card_congr
  refine ⟨encode, decode, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    rfl
  · intro p
    let f := decode p
    let h := (rangeOne hn f.val).mp f.prop
    have hroot := uniqueRoot p.1
    have hr : h.choose = hroot.choose := (h.choose_spec ⟨0, hn⟩).symm.trans
      (reachesRoot p.1 p.2 hroot.choose_spec ⟨0, hn⟩)
    have heq : (encode f).1 = p.1 := by
      apply Subtype.ext
      funext x
      apply Fin.ext
      change Nat.find (show ∃ j, (f.val^[j]) x = h.choose from ⟨k, h.choose_spec x⟩) = (p.1.val x : ℕ)
      apply (Nat.find_eq_iff _).mpr
      have hiff (j : ℕ) : (f.val^[j]) x = h.choose ↔ (p.1.val x : ℕ) ≤ j := by
        rw [hr, ← hroot.choose_spec]
        rw [← Fin.val_inj, show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl]
        change (p.1.val (((fun y => (p.2 y).val)^[j]) x) : ℕ) = 0 ↔ _
        rw [iterateDepth]
        exact Nat.sub_eq_zero_iff_le
      exact ⟨(hiff _).mpr le_rfl, fun j hj hreach => (not_le_of_gt hj) ((hiff _).mp hreach)⟩
    exact parentTupleExt heq (fun _ => rfl)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_508368.main := by
  intro n k hk hn
  rw [OMA.parentsCount (by omega), Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [← Finset.sum_attach (OMA.S_mo_508368.depthProfiles n k)
    (fun d => ∏ x : Fin n, (OMA.S_mo_508368.parents d x).card)]
  rw [← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun _ _ => Fintype.card_coe _
