import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1
-- Credit: @jjbaloo2023
-- Formalizes the event-pruning observation of @Pixelstorm44 in parent note #111285.
-- Only even cuts avoiding the root and both color vertices can contribute.
-- The restricted sums at n=0 and n=1 equal 1; positivity at n>=2 remains open.
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

namespace OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R1

open Finset
open scoped BigOperators

lemma weight_nonzero_cut {V : Type*} [Fintype V] [DecidableEq V]
    (root partner : V) (D : Finset (Finset V)) (S : Finset V) (hSD : S ∈ D)
    (hr : root ∉ S)
    (hw :
      (let rem := (Finset.univ.erase root).erase partner
       let sig := fun v : V => D.filter (v ∈ ·)
       if sig root ≠ sig partner then 0 else
         ∏ t ∈ rem.image sig,
           if Even (rem.filter (sig · = t)).card then
             Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0) ≠ 0) :
    partner ∉ S ∧ Even S.card := by
  classical
  let rem := (Finset.univ.erase root).erase partner
  let sig := fun v : V => D.filter (v ∈ ·)
  change (if sig root ≠ sig partner then 0 else
    ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
      Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0) ≠ 0 at hw
  have hsig : sig root = sig partner := by
    by_contra h
    exact hw (if_pos h)
  simp only [hsig, ne_eq, not_true_eq_false, ite_false] at hw
  have hp : partner ∉ S := by
    intro hps
    have hh : S ∈ sig partner := Finset.mem_filter.mpr ⟨hSD, hps⟩
    rw [← hsig] at hh
    exact hr (Finset.mem_filter.mp hh).2
  refine ⟨hp, ?_⟩
  have hsub : S ⊆ rem := by
    intro v hv
    simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hp (h ▸ hv), fun h => hr (h ▸ hv)⟩
  have hc (t : Finset (Finset V)) (ht : t ∈ rem.image sig) :
      Even (rem.filter (sig · = t)).card := by
    by_contra he
    have hz := Finset.prod_ne_zero_iff.mp hw t ht
    simp only [he, ite_false, ne_self_iff_false] at hz
  let ts := (rem.image sig).filter (S ∈ ·)
  have hmap : (S : Set V).MapsTo sig ts := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sig (hsub hv),
      Finset.mem_filter.mpr ⟨hSD, hv⟩⟩
  have hfiber (t : Finset (Finset V)) (ht : t ∈ ts) :
      S.filter (sig · = t) = rem.filter (sig · = t) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, he⟩
      exact ⟨hsub hv, he⟩
    · rintro ⟨hv, he⟩
      have hSt : S ∈ t := (Finset.mem_filter.mp ht).2
      rw [← he] at hSt
      exact ⟨(Finset.mem_filter.mp hSt).2, he⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply even_iff_two_dvd.mpr
  apply Finset.dvd_sum
  intro t ht
  rw [hfiber t ht]
  exact even_iff_two_dvd.mp (hc t (Finset.mem_filter.mp ht).1)

lemma prune_ie_sum (m : ℕ)
    (w : Fin m → Finset (Finset (Fin (m + 1))) → ℕ)
    (hw : ∀ c D S, S ∈ D → Fin.last m ∉ S → w c D ≠ 0 →
      c.castSucc ∉ S ∧ Even S.card) :
    let V := Fin (m + 1)
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let good := fun e : Fin m × Fin m × Finset V =>
      Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    (∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card * ∏ c, (w c (cuts T c) : ℤ)) =
      ∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (w c (cuts T c) : ℤ) := by
  classical
  let V := Fin (m + 1)
  let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
    fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
  let good := fun e : Fin m × Fin m × Finset V =>
    Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
  let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
    (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
  change (∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card * ∏ c, (w c (cuts T c) : ℤ)) =
    ∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (w c (cuts T c) : ℤ)
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset good E))
  intro T hTE hTF
  by_contra hnz
  have hprod := (mul_ne_zero_iff.mp hnz).2
  have hc (c : Fin m) : w c (cuts T c) ≠ 0 := by
    have hh : (w c (cuts T c) : ℤ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod c (Finset.mem_univ c)
    exact_mod_cast hh
  have hsub : T ⊆ E.filter good := by
    intro e he
    have heE := (Finset.mem_powerset.mp hTE) he
    have hr : Fin.last m ∉ e.2.2 := (Finset.mem_filter.mp heE).2.2.2
    have hci : e.2.2 ∈ cuts T e.1 :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩, rfl⟩
    have hcj : e.2.2 ∈ cuts T e.2.1 :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩, rfl⟩
    have hi := hw e.1 (cuts T e.1) e.2.2 hci hr (hc e.1)
    have hj := hw e.2.1 (cuts T e.2.1) e.2.2 hcj hr (hc e.2.1)
    exact Finset.mem_filter.mpr ⟨heE, hi.2, hi.1, hj.1⟩
  exact hTF (Finset.mem_powerset.mpr hsub)

lemma actual_prune (m : ℕ) :
    let V := Fin (m + 1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
          Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let good := fun e : Fin m × Fin m × Finset V =>
      Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    (∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ)) =
      (∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ)) := by
  let weight (c : Fin m) (D : Finset (Finset (Fin (m + 1)))) : ℕ :=
    let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
    let sig := fun v : Fin (m + 1) => D.filter (v ∈ ·)
    if sig (Fin.last m) ≠ sig c.castSucc then 0 else
      ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
        Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0
  exact prune_ie_sum m weight (by
    intro c D S hSD hr hw
    exact weight_nonzero_cut (Fin.last m) c.castSucc D S hSD hr hw)

set_option maxRecDepth 4096 in
lemma pruned_small_value (n : ℕ) (hn : n ≤ 1) :
    let m := 2 * n + 1
    let V := Fin (m + 1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
          Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let good := fun e : Fin m × Fin m × Finset V =>
      Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    (∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ)) = 1 := by
  interval_cases n <;> decide +kernel



def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let m := 2 * n + 1
    let V := Fin (m + 1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
          Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let good := fun e : Fin m × Fin m × Finset V =>
      Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    0 < (∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ))

def H2 : Prop :=
  ∀ m : ℕ,
    let V := Fin (m + 1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then
          Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let good := fun e : Fin m × Fin m × Finset V =>
      Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    (∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ)) =
      (∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ))

theorem main : H1 → H2 → OMA.R_wp_perfect_1_factorization_conjecture_R1.H2 := by
  intro h1 h2 n
  have hid := h2 (2 * n + 1)
  by_cases hn : 2 ≤ n
  · exact lt_of_lt_of_eq (h1 n hn) hid.symm
  · have hs := pruned_small_value n (by omega)
    exact lt_of_lt_of_eq (lt_of_lt_of_eq (by decide : (0 : ℤ) < 1) hs.symm) hid.symm

theorem proved_H2 : H2 := by
  intro m
  exact actual_prune m

end OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R1
