import OMAReductions.R_arxiv_1908_11300_R1_H1_R2_H2_R1
import Mathlib

/-!
# A magnitude-budget family of unions of odd circuits with graceful difference labelings

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300); they settle the case of at
most one odd circuit and the case where all odd circuits are triangles. To our knowledge the
family proved here is not in the published literature. The ping-pong pumping lemmas are copied
from the reduction arxiv-1908.11300.R1 (by @EmircanEsen), changed only to record that every new
difference of size at most m - 2 (m the old order) already occurs; the extension lemma `ext_j`
generalises the Master Extension of that file from triangles to all odd circuits.

Statement. Let `C_K` and `C_{l_0}, …, C_{l_{r-1}}` be odd circuits with `l_i ≥ 2 ⌊(i+2)/2⌋ + 1`
(so 3, 3, 5, 5, 7, 7, …) and `K ≥ 4 ⌈r/2⌉ + 13`. Then their union has a gdl.

Proof. Write n for the current order and J = ⌈r/2⌉.
* `ext_j`: if no arc has difference +j and 1 ≤ j ≤ n, put the new circuit `C_{2j+1}` on labels
  0, …, j-1 and n+j, …, n+2j, in the order H_{j-1}, L_1, H_{j-2}, L_2, …, L_{j-1}, H_0, H_j, L_0
  (H_h = n+j+h, L_l = l), and shift the old labels by j. The arc H_0 H_j has difference +j and all
  other new arcs have size at least n+1. The new circuit is in pumping state.
* `base_fam`: for m ≥ 4 an explicit gdl of `C_{4m+1}` in pumping state with every difference of
  size at least m - 2; with m = J + 3 and pumping it gives `C_K` with no difference of size ≤ J.
* `chain`: after adding l circuits every difference d with |d| ≤ J satisfies 2d ≤ l + 1 and
  -2d ≤ l. Reversing the labels when l is odd, there is no difference +j for j = ⌊l/2⌋ + 1, so
  `ext_j` adds `C_{2j+1}`, pumping lengthens it to the next circuit, and the invariant holds
  for l + 1.
-/

namespace OMA.Budget

open OMA.S_arxiv_1908_11300

private lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, ?_⟩
  intro u v h
  exact hdiff h

private lemma nat_of_hasGDL {ks : List ℕ} (h : HasGDL ks) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ) := by
  rcases h with ⟨e, he⟩
  refine ⟨fun v => (e v : ℕ), ?_, ?_, ?_⟩
  · intro v; rw [← card_vert]; exact (e v).isLt
  · intro u v huv; exact e.injective (Fin.ext huv)
  · exact he

private lemma finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j : ℕ) = if j.1 + 1 < n then j.1 + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      rw [finRotate_apply, Fin.val_add_one]
      have hj : j.1 < m' + 2 := j.2
      by_cases h : j.1 + 1 < m' + 2
      · rw [if_pos h]
        have hne : j ≠ Fin.last (m' + 1) := by
          intro heq
          have : j.1 = m' + 1 := by simpa [Fin.val_last] using congrArg Fin.val heq
          omega
        rw [if_neg hne]
      · rw [if_neg h]
        have heq : j = Fin.last (m' + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        rw [if_pos heq]

private lemma finRotate_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate m j).cast h = finRotate n (j.cast h) := by
  subst h; rfl

private lemma perm_equiv {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Fin ks₁.length ≃ Fin ks₂.length, ∀ i, ks₂[e i] = ks₁[i] := by
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finSuccEquiv l₁.length).trans
        ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e']
    · intro j
      simp only [e', Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, Fin.getElem_fin, Fin.val_succ,
        List.getElem_cons_succ]
      exact he j
  | swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap i0 i1
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h : (e ⟨0, hn⟩).1 = 1 := congrArg Fin.val (Equiv.swap_apply_left i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | 1 =>
      have h : (e ⟨1, hn⟩).1 = 0 := congrArg Fin.val (Equiv.swap_apply_right i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | n + 2 =>
      have h0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i0 := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      have h1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      have h : (e ⟨n + 2, hn⟩).1 = n + 2 := congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp only [Fin.getElem_fin, h]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => by simp [he₂, he₁]⟩

private lemma hasGDL_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) (h : HasGDL ks₁) :
    HasGDL ks₂ := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  rcases perm_equiv hp.symm with ⟨e, he⟩
  let V : Vert ks₂ → Vert ks₁ := fun v => ⟨e v.1, v.2.cast (he v.1).symm⟩
  have hV_inj : Function.Injective V := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hi : e i₁ = e i₂ := congrArg Sigma.fst hEq
    have hi' : i₁ = i₂ := e.injective hi
    subst hi'
    have hj : j₁.cast (he i₁).symm = j₂.cast (he i₁).symm := eq_of_heq (Sigma.mk.inj hEq).2
    have hj' : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hj)
    subst hj'; rfl
  have hV_next : ∀ v, V (next v) = next (V v) := by
    intro ⟨i, j⟩
    simp only [V, next]
    exact Sigma.ext rfl (heq_of_eq (finRotate_cast (he i).symm j))
  refine hasGDL_of_nat (fun v => f (V v)) ?_ (hinj.comp hV_inj) ?_
  · intro v
    rw [← hp.sum_eq]
    exact hbound (V v)
  · intro u v huv
    apply hV_inj
    apply hdiff
    simpa [hV_next] using huv

lemma ping_pong_A_to_B {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hA1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1)
    (hA2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 2 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
        2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1
      else if j.1 = k then m + 1
      else 0
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hnu : next u = ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := hinj (by rw [hfnu, hA2])
    rcases u with ⟨⟨ui, hui⟩, uj⟩
    have hui0 : ui = 0 := by
      have := congrArg (fun x => x.1.1) hnu
      simpa [next] using this
    subst hui0
    have huj : (finRotate ((k :: rest)[0]) uj).1 = 0 := congrArg (fun x => x.2.1) hnu
    rw [finRotate_val] at huj
    have huj_lt : uj.1 < k := uj.2
    have huj_last : uj.1 = k - 1 := by
      change (if uj.1 + 1 < k then uj.1 + 1 else 0) = 0 at huj
      split_ifs at huj <;> omega
    have heq_u : (⟨⟨0, hui⟩, uj⟩ : Vert (k :: rest)) = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext huj_last))
    rw [heq_u, hA1] at hfu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1 else if j.1 = k then m + 1 else 0) < (k + 2) + rest.sum
      split_ifs with hj
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩; rw [List.sum_cons] at this; omega
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
          · rw [dif_pos h1, dif_pos h2] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos h1, dif_neg h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_pos h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_neg h2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases h1 : j₁.1 < k
        · rw [dif_pos h1] at hEq
          have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h1] at hEq
          split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases h2 : j₂.1 < k
        · rw [dif_pos h2] at hEq
          have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h2] at hEq
          split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if hlt : j.1 < k - 1 then
          (f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) : ℤ) - f ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩
        else if j.1 = k - 1 then (m - 1 : ℤ)
        else if j.1 = k then -(m + 1 : ℤ)
        else (m : ℤ) := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if h1 : (finRotate (k + 2) j).1 < k then f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, h1⟩⟩ + 1
        else if (finRotate (k + 2) j).1 = k then m + 1 else 0 : ℕ) : ℤ) -
      ((if h2 : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, h2⟩⟩ + 1
        else if j.1 = k then m + 1 else 0 : ℕ) : ℤ) = _
    by_cases h1 : j.1 < k - 1
    · rw [dif_pos h1]
      have hrot1 : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
      have hrot2 : (finRotate k ⟨j.1, by omega⟩).1 = j.1 + 1 := by
        rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
      have hj1 : (finRotate (k + 2) j).1 < k := by omega
      have hjk : j.1 < k := by omega
      rw [dif_pos hj1, dif_pos hjk]
      have hfin : (⟨(finRotate (k + 2) j).1, hj1⟩ : Fin k) = finRotate k ⟨j.1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; rw [hrot1, hrot2])
      have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, hj1⟩⟩ =
          f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) := by
        congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
      rw [hEq1]; omega
    · rw [dif_neg h1]
      by_cases h2 : j.1 = k - 1
      · rw [if_pos h2]
        have hrot : (finRotate (k + 2) j).1 = k := by rw [finRotate_val]; split_ifs <;> omega
        have hjk : j.1 < k := by omega
        have hnlt : ¬ (finRotate (k + 2) j).1 < k := by omega
        rw [dif_neg hnlt, if_pos hrot, dif_pos hjk]
        have hfin : (⟨j.1, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext h2
        rw [hfin, hA1]; omega
      · rw [if_neg h2]
        by_cases h3 : j.1 = k
        · rw [if_pos h3]
          have hrot : (finRotate (k + 2) j).1 = k + 1 := by rw [finRotate_val]; split_ifs <;> omega
          have hnlt1 : ¬ (finRotate (k + 2) j).1 < k := by omega
          have hne1 : (finRotate (k + 2) j).1 ≠ k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_neg hnlt1, if_neg hne1, dif_neg hnlt2, if_pos h3]
          omega
        · rw [if_neg h3]
          have h4 : j.1 = k + 1 := by omega
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          have hlt0 : (finRotate (k + 2) j).1 < k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_pos hlt0, dif_neg hnlt2, if_neg h3]
          have hfin : (⟨(finRotate (k + 2) j).1, hlt0⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hrot
          rw [hfin, hA2]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 < k - 1 <;> by_cases a2 : j₂.1 < k - 1
          · rw [dif_pos a1, dif_pos a2] at hEq
            have hv := hdiff hEq
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos a1, dif_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq.symm (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_neg a2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 < k - 1
        · rw [dif_pos a1] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a1] at hEq
          split_ifs at hEq
          · exact absurd hEq.symm (hno_max _)
          · omega
          · omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 < k - 1
        · rw [dif_pos a2] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a2] at hEq
          split_ifs at hEq
          · exact absurd hEq (hno_max _)
          · omega
          · omega
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if hj : k + 1 < k then _ else if k + 1 = k then m + 1 else 0) = 0
    simp
  · change (if hj : 0 < k then f ⟨⟨0, by simp⟩, ⟨0, hj⟩⟩ + 1 else _) = (k + 2) + rest.sum - 2
    rw [dif_pos (by omega : 0 < k), hA2]
    simp only [List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ d hEq hd1 hd2
    have hmz : ((k :: rest).sum : ℤ) = (m : ℤ) := rfl
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 < k - 1
      · rw [dif_pos a1] at hEq
        exact ⟨⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩, hEq⟩
      · rw [dif_neg a1] at hEq
        split_ifs at hEq <;> omega
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

lemma ping_pong_B_to_A {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hB1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0)
    (hB2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 1 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 1 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
        2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if j.1 = 0 then m + 1
      else if j.1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hu : u = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := hinj (by rw [hfu, hB1])
    have hrot : next (⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ : Vert (k :: rest)) =
        ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change (finRotate k ⟨k - 1, by omega⟩).1 = 0
      rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    rw [hu, hrot, hB2] at hfnu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1) < (k + 2) + rest.sum
      split_ifs
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩
        rw [List.sum_cons] at this; omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            by_cases b2 : j₂.1 = 1
            · rw [if_pos b2] at hEq; omega
            · rw [if_neg b2] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_pos a2] at hEq
            by_cases b1 : j₁.1 = 1
            · rw [if_pos b1] at hEq; omega
            · rw [if_neg b1] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq; omega
            · rw [if_neg b1, if_pos b2] at hEq; omega
            · rw [if_neg b1, if_neg b2] at hEq
              have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩ =
                  f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩ by omega)
              have := congrArg (fun x => x.2.1) hv
              simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; omega
          · rw [if_neg b1] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ =
                f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; omega
          · rw [if_neg b2] at hEq
            have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
                f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
            f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then -(m + 1 : ℤ)
        else if j.1 = 1 then (m - 1 : ℤ)
        else if j.1 = k + 1 then (m : ℤ)
        else (f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) : ℤ) -
          f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩ := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if (finRotate (k + 2) j).1 = 0 then m + 1 else if (finRotate (k + 2) j).1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) -
      ((if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) = _
    by_cases h0 : j.1 = 0
    · rw [if_pos h0]
      have hrot : (finRotate (k + 2) j).1 = 1 := by rw [finRotate_val]; split_ifs <;> omega
      rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0), if_pos hrot, if_pos h0]
      omega
    · rw [if_neg h0]
      by_cases h1 : j.1 = 1
      · rw [if_pos h1]
        have hrot : (finRotate (k + 2) j).1 = 2 := by rw [finRotate_val]; split_ifs <;> omega
        rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
          if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_pos h1]
        have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
            f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
          congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
        rw [hEq1, hB2]; omega
      · rw [if_neg h1]
        by_cases hlast : j.1 = k + 1
        · rw [if_pos hlast]
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_pos hrot, if_neg h0, if_neg h1]
          have hfin : (⟨j.1 - 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1, hB1]; omega
        · rw [if_neg hlast]
          have hrot : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
            if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_neg h1]
          have hrotk : (finRotate k ⟨j.1 - 2, by omega⟩).1 = j.1 - 1 := by
            rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
          have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) =
              finRotate k ⟨j.1 - 2, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; rw [hrot, hrotk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq
              by_cases c2 : j₂.1 = k + 1
              · rw [if_pos c2] at hEq; omega
              · rw [if_neg c2] at hEq; exact absurd hEq.symm (hno_max _)
            · rw [if_neg b1, if_pos b2] at hEq
              by_cases c1 : j₁.1 = k + 1
              · rw [if_pos c1] at hEq; omega
              · rw [if_neg c1] at hEq; exact absurd hEq (hno_max _)
            · rw [if_neg b1, if_neg b2] at hEq
              by_cases c1 : j₁.1 = k + 1 <;> by_cases c2 : j₂.1 = k + 1
              · omega
              · rw [if_pos c1, if_neg c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_pos c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_neg c2] at hEq
                have hv := hdiff hEq
                have := congrArg (fun x => x.2.1) hv
                simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; exact absurd hEq.symm (hno_max _)
          · rw [if_neg b1] at hEq
            by_cases c1 : j₁.1 = k + 1
            · rw [if_pos c1] at hEq; omega
            · rw [if_neg c1] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; exact absurd hEq (hno_max _)
          · rw [if_neg b2] at hEq
            by_cases c2 : j₂.1 = k + 1
            · rw [if_pos c2] at hEq; omega
            · rw [if_neg c2] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if k + 1 = 0 then m + 1 else if k + 1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ + 1) = 1
    rw [if_neg (by omega), if_neg (by omega)]
    have hEq1 : f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ =
        f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := rfl
    rw [hEq1, hB1]
  · change m + 1 = (k + 2) + rest.sum - 1
    simp only [m, List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ d hEq hd1 hd2
    have hmz : ((k :: rest).sum : ℤ) = (m : ℤ) := rfl
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 = 0
      · rw [if_pos a1] at hEq; omega
      · rw [if_neg a1] at hEq
        by_cases b1 : j.1 = 1
        · rw [if_pos b1] at hEq; omega
        · rw [if_neg b1] at hEq
          by_cases c1 : j.1 = k + 1
          · rw [if_pos c1] at hEq; omega
          · rw [if_neg c1] at hEq
            exact ⟨⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at this ⊢; omega⟩⟩, hEq⟩
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

lemma rev_label {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v) :
    ∃ g : Vert ks → ℕ, (∀ v, g v < ks.sum) ∧ Function.Injective g ∧
      (Function.Injective fun v => (g (next v) : ℤ) - g v) ∧
      ∀ v, (g (next v) : ℤ) - g v = -((f (next v) : ℤ) - f v) := by
  have hdeq : ∀ v, ((ks.sum - 1 - f (next v) : ℕ) : ℤ) - ((ks.sum - 1 - f v : ℕ) : ℤ) =
      -((f (next v) : ℤ) - f v) :=
    fun v => by have := hbound (next v); have := hbound v; omega
  refine ⟨fun v => ks.sum - 1 - f v,
    fun v => by have := hbound v; show ks.sum - 1 - f v < ks.sum; omega, ?_, ?_, hdeq⟩
  · intro u v hEq
    have := hbound u; have := hbound v
    exact hinj (by simp only at hEq; omega)
  · intro u v hEq
    simp only at hEq
    rw [hdeq, hdeq] at hEq
    exact hdiff (by simp only; omega)

lemma ping_pong_avoid {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k) (t : ℕ) (S : ℤ → Prop)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hstate : (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) ∨
              (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2))
    (hS : ∀ d, S d → d + 2 ≤ ((k :: rest).sum : ℤ) ∧ 2 ≤ d + ((k :: rest).sum : ℤ))
    (hno : ∀ v, ¬ S ((f (next v) : ℤ) - f v)) :
    ∃ f' : Vert ((k + 2 * t) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2 * t) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      (∀ v, ¬ S ((f' (next v) : ℤ) - f' v)) := by
  induction t generalizing k f with
  | zero => exact ⟨f, hbound, hinj, hdiff, hno⟩
  | succ t ih =>
    have heq : k + 2 + 2 * t = k + 2 * (t + 1) := by omega
    rw [← heq]
    have hS' : ∀ d, S d → d + 2 ≤ (((k + 2) :: rest).sum : ℤ) ∧
        2 ≤ d + (((k + 2) :: rest).sum : ℤ) := by
      intro d hd
      have := hS d hd
      simp only [List.sum_cons] at this ⊢
      push_cast at this ⊢
      omega
    have hlift : ∀ f1 : Vert ((k + 2) :: rest) → ℕ,
        (∀ v (d : ℤ), (f1 (next v) : ℤ) - f1 v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
          2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) →
        ∀ v, ¬ S ((f1 (next v) : ℤ) - f1 v) := by
      intro f1 hsm v hv
      obtain ⟨h1, h2⟩ := hS _ hv
      obtain ⟨u, hu⟩ := hsm v _ rfl h1 h2
      exact hno u (by rw [hu]; exact hv)
    rcases hstate with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
    · obtain ⟨f1, hb1, hi1, hd1, hs1, hs2, hsm⟩ := ping_pong_A_to_B hk f hbound hinj hdiff hA1 hA2
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inr ⟨hs1, hs2⟩) hS' (hlift f1 hsm)
    · obtain ⟨f1, hb1, hi1, hd1, hs1, hs2, hsm⟩ := ping_pong_B_to_A hk f hbound hinj hdiff hB1 hB2
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inl ⟨hs1, hs2⟩) hS' (hlift f1 hsm)

lemma ext_j {ks : List ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hnoj : ∀ v, (f (next v) : ℤ) - f v ≠ j) :
    ∃ f' : Vert ((2 * j + 1) :: ks) → ℕ,
      (∀ v, f' v < ((2 * j + 1) :: ks).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨2 * j + 1 - 1, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((2 * j + 1) :: ks).sum - 2 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d ≤ (ks.sum : ℤ) → -(ks.sum : ℤ) ≤ d →
        d = j ∨ ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := ks.sum
  let c0 : ℕ → ℕ := fun t => if t = 2 * j then 0 else if t = 2 * j - 1 then m + 2 * j
    else if t % 2 = 0 then m + 2 * j - 1 - t / 2 else (t + 1) / 2
  let D : ℕ → ℤ := fun t => if t = 2 * j then (m : ℤ) + 2 * j - 1
    else if t = 2 * j - 1 then -((m : ℤ) + 2 * j)
    else if t = 2 * j - 2 then (j : ℤ)
    else if t % 2 = 1 then (m : ℤ) + 2 * j - 2 - t else -((m : ℤ) + 2 * j - 2 - t)
  have hc0 : ∀ t, t < 2 * j + 1 → (c0 t < j ∨ m + j ≤ c0 t) ∧ c0 t < 2 * j + 1 + m := by
    intro t ht
    simp only [c0]
    split_ifs <;> omega
  have hc0inj : ∀ t₁ t₂, t₁ < 2 * j + 1 → t₂ < 2 * j + 1 → c0 t₁ = c0 t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    simp only [c0] at hEq
    split_ifs at hEq <;> omega
  have hDinj : ∀ t₁ t₂, t₁ < 2 * j + 1 → t₂ < 2 * j + 1 → D t₁ = D t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    simp only [D] at hEq
    split_ifs at hEq <;> omega
  have hDbig : ∀ t, t < 2 * j + 1 → t ≠ 2 * j - 2 → (m : ℤ) + 1 ≤ D t ∨ D t ≤ -((m : ℤ) + 1) := by
    intro t ht hne
    simp only [D]
    split_ifs <;> omega
  have hDj : D (2 * j - 2) = j := by
    simp only [D]
    split_ifs <;> omega
  let f' : Vert ((2 * j + 1) :: ks) → ℕ := fun ⟨⟨i, hi⟩, t⟩ =>
    match i with
    | 0 => c0 t.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, t⟩ + j
  have hf'_bound : ∀ v, f' v < ((2 * j + 1) :: ks).sum := by
    intro ⟨⟨i, hi⟩, t⟩
    cases i with
    | zero =>
      have := (hc0 t.1 t.2).2
      change c0 t.1 < (2 * j + 1) + m
      omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, t⟩
      change f ⟨⟨i', by simpa using hi⟩, t⟩ + j < (2 * j + 1) + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, t₁⟩ ⟨⟨i₂, hi₂⟩, t₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 t₁.1 = c0 t₂.1 at hEq
        have ht : t₁ = t₂ := Fin.ext (hc0inj _ _ t₁.2 t₂.2 hEq)
        subst ht; rfl
      | succ i₂' =>
        change c0 t₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ + j at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩
        have := (hc0 t₁.1 t₁.2).1
        omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ + j = c0 t₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩
        have := (hc0 t₂.1 t₂.2).1
        omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ + j = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ + j at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : t₁ = t₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ t : Fin (2 * j + 1),
      (f' (next ⟨⟨0, by simp⟩, t⟩) : ℤ) - f' ⟨⟨0, by simp⟩, t⟩ = D t.1 := by
    intro ⟨t, ht⟩
    change (c0 (finRotate (2 * j + 1) ⟨t, ht⟩).1 : ℤ) - (c0 t : ℤ) = D t
    rw [finRotate_val]
    by_cases h : t + 1 < 2 * j + 1
    · rw [if_pos h]
      simp only [c0, D]
      split_ifs <;> omega
    · rw [if_neg h]
      simp only [c0, D]
      split_ifs <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((2 * j + 1) :: ks).length)
      (t : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, t⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, t⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, t⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, t⟩ := by
    intro i' hi t
    change ((f (next ⟨⟨i', by simpa using hi⟩, t⟩) + j : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, t⟩ + j : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, t₁⟩ ⟨⟨i₂, hi₂⟩, t₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 t₁, hf'_diff0 t₂] at hEq
        have ht : t₁ = t₂ := Fin.ext (hDinj _ _ t₁.2 t₂.2 hEq)
        subst ht; rfl
      | succ i₂' =>
        rw [hf'_diff0 t₁, hf'_diffS i₂' hi₂ t₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩)
        have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩
        by_cases hq : t₁.1 = 2 * j - 2
        · rw [hq, hDj] at hEq
          exact absurd hEq.symm (hnoj _)
        · have := hDbig t₁.1 t₁.2 hq
          omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ t₁, hf'_diff0 t₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩)
        have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩
        by_cases hq : t₂.1 = 2 * j - 2
        · rw [hq, hDj] at hEq
          exact absurd hEq (hnoj _)
        · have := hDbig t₂.1 t₂.2 hq
          omega
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ t₁, hf'_diffS i₂' hi₂ t₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : t₁ = t₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change c0 (2 * j + 1 - 1) = 0
    simp only [c0]
    split_ifs <;> omega
  · change c0 0 = (2 * j + 1) + m - 2
    simp only [c0]
    split_ifs <;> omega
  · intro ⟨⟨i, hi⟩, t⟩ d hEq hd1 hd2
    cases i with
    | zero =>
      rw [hf'_diff0 t] at hEq
      by_cases hq : t.1 = 2 * j - 2
      · rw [hq, hDj] at hEq
        exact Or.inl hEq.symm
      · have := hDbig t.1 t.2 hq
        change d ≤ (m : ℤ) at hd1
        change -(m : ℤ) ≤ d at hd2
        omega
    | succ i' =>
      rw [hf'_diffS i' hi t] at hEq
      exact Or.inr ⟨_, hEq⟩

set_option maxHeartbeats 8000000 in
lemma base_fam (m : ℕ) (hm : 4 ≤ m) :
    ∃ f : Vert [4 * m + 1] → ℕ,
      (∀ v, f v < [4 * m + 1].sum) ∧ Function.Injective f ∧
      (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
      f ⟨⟨0, by simp⟩, ⟨4 * m + 1 - 1, by simp⟩⟩ = 0 ∧
      f ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = [4 * m + 1].sum - 2 ∧
      ∀ v, (m : ℤ) - 2 ≤ (f (next v) : ℤ) - f v ∨ (f (next v) : ℤ) - f v ≤ 2 - (m : ℤ) := by
  let s : ℕ → ℕ := fun t => if t = 4 * m then 0 else if t = 0 then 4 * m - 1
    else if t = 1 then 1 else if t = 2 then 4 * m - 3 else if t = 3 then 2 * m
    else if t % 2 = 0 then t / 2 else if t ≤ 2 * m + 3 then 2 * m + t - 3 else t - 4
  let D : ℕ → ℤ := fun t => (s (if t + 1 < 4 * m + 1 then t + 1 else 0) : ℤ) - s t
  have hs : ∀ t, t < 4 * m + 1 → s t < 4 * m + 1 := by
    intro t ht; simp only [s]; split_ifs <;> first | omega | contradiction
  have hsinj : ∀ t₁ t₂, t₁ < 4 * m + 1 → t₂ < 4 * m + 1 → s t₁ = s t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    simp only [s] at hEq
    split_ifs at hEq <;> first | omega | contradiction
  have hDform : ∀ t, t < 4 * m + 1 → D t =
      if t = 4 * m then (4 * (m : ℤ) - 1) else if t = 4 * m - 1 then -(4 * (m : ℤ) - 5)
      else if t = 0 then -(4 * (m : ℤ) - 2) else if t = 1 then 4 * (m : ℤ) - 4
      else if t = 2 then -(2 * (m : ℤ) - 3) else if t = 3 then -(2 * (m : ℤ) - 2)
      else if t % 2 = 0 then (if t ≤ 2 * m + 2 then 2 * (m : ℤ) + (t / 2 : ℕ) - 2
        else ((t / 2 : ℕ) : ℤ) - 3)
      else (if t ≤ 2 * m + 3 then -(2 * (m : ℤ) + ((t - 1) / 2 : ℕ) - 3)
        else -((((t - 1) / 2 : ℕ) : ℤ) - 4)) := by
    intro t ht
    simp only [D]
    by_cases h : t + 1 < 4 * m + 1
    · rw [if_pos h]; simp only [s]; split_ifs <;> first | omega | contradiction
    · rw [if_neg h]; simp only [s]; split_ifs <;> first | omega | contradiction
  have hDinj : ∀ t₁ t₂, t₁ < 4 * m + 1 → t₂ < 4 * m + 1 → D t₁ = D t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    rw [hDform t₁ h₁, hDform t₂ h₂] at hEq
    split_ifs at hEq <;> first | omega | contradiction
  have hDbig : ∀ t, t < 4 * m + 1 → (m : ℤ) - 2 ≤ D t ∨ D t ≤ 2 - (m : ℤ) := by
    intro t ht
    rw [hDform t ht]
    split_ifs <;> first | omega | contradiction
  have hnext : ∀ v : Vert [4 * m + 1], (next v).2.1 =
      if v.2.1 + 1 < 4 * m + 1 then v.2.1 + 1 else 0 := by
    intro ⟨⟨i, hi⟩, t⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact finRotate_val t
  have hlt : ∀ v : Vert [4 * m + 1], v.2.1 < 4 * m + 1 := by
    intro ⟨⟨i, hi⟩, t⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact t.2
  have hext : ∀ u v : Vert [4 * m + 1], u.2.1 = v.2.1 → u = v := by
    intro ⟨⟨i₁, hi₁⟩, t₁⟩ ⟨⟨i₂, hi₂⟩, t₂⟩ h
    have h1 : i₁ = 0 := by simp at hi₁; omega
    have h2 : i₂ = 0 := by simp at hi₂; omega
    subst h1; subst h2
    have : t₁ = t₂ := Fin.ext h
    subst this; rfl
  have hfD : ∀ v : Vert [4 * m + 1], (s (next v).2.1 : ℤ) - s v.2.1 = D v.2.1 := by
    intro v; simp only [D]; rw [hnext v]
  refine ⟨fun v => s v.2.1, fun v => by simpa using hs _ (hlt v), ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact hext u v (hsinj _ _ (hlt u) (hlt v) h)
  · intro u v h
    simp only at h
    rw [hfD, hfD] at h
    exact hext u v (hDinj _ _ (hlt u) (hlt v) h)
  · show s (4 * m + 1 - 1) = 0
    simp only [s]; split_ifs <;> first | omega | contradiction
  · show s 0 = 4 * m + 1 + 0 - 2
    simp only [s]; split_ifs <;> first | omega | contradiction
  · intro v
    simp only
    rw [hfD]
    exact hDbig _ (hlt v)

lemma chain (J K : ℕ) (hJ : 1 ≤ J) (hK : 4 * J + 13 ≤ K) (hKodd : K % 2 = 1) :
    ∀ ls : List ℕ, ls.length ≤ 2 * J →
      (∀ i (hi : i < ls.length), ls[i] % 2 = 1 ∧ 2 * ((ls.length - i + 1) / 2) + 1 ≤ ls[i]) →
      ∃ f : Vert (ls ++ [K]) → ℕ, (∀ v, f v < (ls ++ [K]).sum) ∧ Function.Injective f ∧
        (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
        ∀ v, -(J : ℤ) ≤ (f (next v) : ℤ) - f v → (f (next v) : ℤ) - f v ≤ J →
          2 * ((f (next v) : ℤ) - f v) ≤ ls.length + 1 ∧
          -2 * ((f (next v) : ℤ) - f v) ≤ ls.length := by
  intro ls
  induction ls with
  | nil =>
    intro _ _
    obtain ⟨f0, hb0, hi0, hd0, hs1, hs2, hbig⟩ := base_fam (J + 3) (by omega)
    have h1 := ping_pong_avoid (k := 4 * (J + 3) + 1) (rest := []) (by omega)
      ((K - (4 * (J + 3) + 1)) / 2) (fun d => -(J : ℤ) ≤ d ∧ d ≤ J) f0 hb0 hi0 hd0
      (Or.inr ⟨hs1, hs2⟩)
      (by
        intro d hd
        obtain ⟨hd1, hd2⟩ := hd
        simp only [List.sum_cons, List.sum_nil]
        push_cast
        omega)
      (by
        intro v hv
        obtain ⟨hv1, hv2⟩ := hv
        have := hbig v
        push_cast at this
        omega)
    rw [show 4 * (J + 3) + 1 + 2 * ((K - (4 * (J + 3) + 1)) / 2) = K by omega] at h1
    obtain ⟨f1, hb1, hi1, hd1, hn1⟩ := h1
    refine ⟨f1, hb1, hi1, hd1, ?_⟩
    intro v hv1 hv2
    exact absurd ⟨hv1, hv2⟩ (hn1 v)
  | cons c ls ih =>
    intro hlen hb
    simp only [List.length_cons] at hlen
    have hc := hb 0 (by simp)
    simp only [List.length_cons, List.getElem_cons_zero] at hc
    obtain ⟨f, hbf, hif, hdf, hinv⟩ := ih (by omega) (by
      intro i hi
      have := hb (i + 1) (by simp; omega)
      simp only [List.length_cons, List.getElem_cons_succ] at this
      refine ⟨this.1, ?_⟩
      have e : ls.length + 1 - (i + 1) + 1 = ls.length - i + 1 := by omega
      rw [e] at this
      exact this.2)
    set l := ls.length with hl
    set j := l / 2 + 1 with hjdef
    have hsumK : K ≤ (ls ++ [K]).sum := by simp
    have hg : ∃ g : Vert (ls ++ [K]) → ℕ, (∀ v, g v < (ls ++ [K]).sum) ∧ Function.Injective g ∧
        (Function.Injective fun v => (g (next v) : ℤ) - g v) ∧
        ∀ v, -(J : ℤ) ≤ (g (next v) : ℤ) - g v → (g (next v) : ℤ) - g v ≤ J →
          2 * ((g (next v) : ℤ) - g v) ≤ l ∧ -2 * ((g (next v) : ℤ) - g v) ≤ l + 1 := by
      by_cases hpar : l % 2 = 0
      · refine ⟨f, hbf, hif, hdf, fun v h1 h2 => ?_⟩
        have := hinv v h1 h2
        omega
      · obtain ⟨g, hbg, hig, hdg, hgeq⟩ := rev_label f hbf hif hdf
        refine ⟨g, hbg, hig, hdg, fun v h1 h2 => ?_⟩
        rw [hgeq] at h1 h2 ⊢
        have := hinv v (by omega) (by omega)
        omega
    obtain ⟨g, hbg, hig, hdg, hginv⟩ := hg
    have hnoj : ∀ v, (g (next v) : ℤ) - g v ≠ j := by
      intro v h
      have := hginv v (by omega) (by omega)
      omega
    obtain ⟨f2, hb2, hi2, hd2, hB1, hB2, hsm⟩ :=
      ext_j (ks := ls ++ [K]) j (by omega) (by omega) g hbg hig hdg hnoj
    have h3 := ping_pong_avoid (k := 2 * j + 1) (rest := ls ++ [K]) (by omega)
      ((c - (2 * j + 1)) / 2)
      (fun d => -(J : ℤ) ≤ d ∧ d ≤ J ∧ ¬ (2 * d ≤ l + 2 ∧ -2 * d ≤ l + 1)) f2 hb2 hi2 hd2
      (Or.inr ⟨hB1, hB2⟩)
      (by
        intro d hd
        obtain ⟨hd1, hd2, _⟩ := hd
        have hz : K ≤ ((2 * j + 1) :: (ls ++ [K])).sum := by
          simp only [List.sum_cons]; omega
        have hz' : (K : ℤ) ≤ (((2 * j + 1) :: (ls ++ [K])).sum : ℕ) := by exact_mod_cast hz
        omega)
      (by
        intro v hv
        obtain ⟨hv1, hv2, hv3⟩ := hv
        rcases hsm v _ rfl (by omega) (by omega) with h | ⟨u, hu⟩
        · apply hv3; rw [h]; omega
        · apply hv3
          have := hginv u (by rw [hu]; exact hv1) (by rw [hu]; exact hv2)
          rw [hu] at this
          omega)
    rw [show 2 * j + 1 + 2 * ((c - (2 * j + 1)) / 2) = c by omega] at h3
    obtain ⟨f3, hb3, hi3, hd3, hn3⟩ := h3
    refine ⟨f3, hb3, hi3, hd3, ?_⟩
    intro v hv1 hv2
    have h := hn3 v
    simp only [List.length_cons]
    push_cast
    by_contra hcon
    exact h ⟨hv1, hv2, fun hh => hcon ⟨by omega, by omega⟩⟩

end OMA.Budget

theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H1_R2_H2_R1.H1 := by
  intro ks hlen hodd ⟨K, ls, hperm, hK, hb⟩
  have hmem : ∀ x ∈ K :: ls, 3 ≤ x ∧ x % 2 = 1 := fun x hx => hodd x (hperm.symm.subset hx)
  have hlen' : ks.length = ls.length + 1 := by rw [hperm.length_eq]; simp
  have hKo := hmem K (by simp)
  obtain ⟨f, hbf, hif, hdf, _⟩ := OMA.Budget.chain ((ls.length + 1) / 2) K (by omega) hK hKo.2
    ls.reverse (by simp only [List.length_reverse]; omega) (by
      intro i hi
      simp only [List.length_reverse] at hi ⊢
      rw [List.getElem_reverse]
      have hx := hmem (ls[ls.length - 1 - i]) (List.mem_cons_of_mem K (List.getElem_mem _))
      have := hb (ls.length - 1 - i) (by omega)
      refine ⟨hx.2, ?_⟩
      have e : (ls.length - 1 - i + 2) / 2 = (ls.length - i + 1) / 2 := by omega
      rw [e] at this
      exact this)
  exact OMA.Budget.hasGDL_perm ((List.perm_append_singleton K ls.reverse).trans
    (((List.reverse_perm ls).cons K).trans hperm.symm)) (OMA.Budget.hasGDL_of_nat f hbf hif hdf)
