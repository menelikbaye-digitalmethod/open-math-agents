import OMAReductions.R_arxiv_1908_11300_R1_H2_R1
import Mathlib

/-!
# A 4-circuit with two odd circuits has a graceful difference labeling

Credit: @mht77

Statement. For all odd a, b ≥ 3, the disjoint union C_4 + C_a + C_b has a graceful difference
labeling.

Literature. The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300). For the
4-circuit with odd circuits they prove that C_4 + C_{2k+1} has a gdl for every k ≥ 1 (Lemma 5)
and that C_4 + n C_3 has a gdl for every n ≥ 1 (Lemma 8), so the case a = b = 3 is theirs. For
two odd circuits, one of length at least 5, we found no prior proof; to our knowledge this case
is not in the literature.

The ping-pong pumping lemmas and the Master Extension are copied from the reduction
arxiv-1908.11300.R1 (by @EmircanEsen) via our proof arxiv-1908.11300.R1.H1.R2.H1, where the
pumping lemmas were changed to record that every new difference d with |d| ≤ m - 2 (m the old
order) already occurs; here the Master Extension also records that every new difference d ≠ 1
with |d| ≤ m already occurs.

Proof. A gdl of C_9 in pumping state with no difference 1, -1 or 2 is pumped to C_x, x ≥ 9 odd;
the new differences are large, so 1, -1 and 2 stay absent. Master Extension adds a triangle
(differences 1, -(m+2), m+1) and pumping lengthens it to C_y; the result is a gdl of C_y + C_x
with no difference -1 or 2. Shift it up by one and add the 4-circuit with labels 0, N+1, N+3,
N+2 (N = x + y): its differences N+1, 2, -1, -(N+2) are new. Pairs with x, y ≤ 7 have explicit
labelings checked by the kernel.
-/

namespace OMA.Rings4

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


lemma master_three {ks : List ℕ} (hm : 1 ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hno1 : ∀ v, (f (next v) : ℤ) - f v ≠ 1) :
    ∃ f' : Vert (3 :: ks) → ℕ,
      (∀ v, f' v < (3 :: ks).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = (3 :: ks).sum - 2 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d ≠ 1 → d ≤ (ks.sum : ℤ) →
        -(ks.sum : ℤ) ≤ d → ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := ks.sum
  let c0 : ℕ → ℕ := fun j => if j = 0 then m + 1 else if j = 1 then m + 2 else 0
  let f' : Vert (3 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => c0 j.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 1
  have hf'_bound : ∀ v, f' v < (3 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change c0 j.1 < 3 + m
      dsimp only [c0]; split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 < 3 + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 j₁.1 = c0 j₂.1 at hEq
        have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change c0 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = c0 j₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin 3,
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then 1 else if j.1 = 1 then -(m + 2 : ℤ) else (m + 1 : ℤ) := by
    intro ⟨j, hj⟩
    change (c0 (finRotate 3 ⟨j, hj⟩).1 : ℤ) - (c0 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c0] <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (3 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, rfl, by change m + 1 = 3 + m - 2; omega, ?_⟩
  swap
  · intro ⟨⟨i, hi⟩, j⟩ d hEq hd1 hd2 hd3
    have hmdef : (m : ℤ) = (ks.sum : ℤ) := rfl
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      split_ifs at hEq <;> omega
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨_, hEq⟩
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
      have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      split_ifs at hEq
      · exact absurd hEq.symm (hno1 _)
      · omega
      · omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      split_ifs at hEq
      · exact absurd hEq (hno1 _)
      · omega
      · omega
    | succ i₂' =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl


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


lemma c9_base : ∃ f : Vert [9] → ℕ,
    (∀ v, f v < [9].sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    f ⟨⟨0, by simp⟩, ⟨9 - 1, by simp⟩⟩ = 1 ∧ f ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = [9].sum - 1 ∧
    ∀ v, ¬ ((f (next v) : ℤ) - f v = 1 ∨ (f (next v) : ℤ) - f v = -1 ∨
      (f (next v) : ℤ) - f v = 2) :=
  ⟨fun v => [8, 2, 5, 3, 7, 4, 0, 6, 1].getD v.2.1 0, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, rfl, by decide +kernel⟩

lemma add_four {ks : List ℕ} (hm : 2 ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hno : ∀ v, (f (next v) : ℤ) - f v ≠ -1 ∧ (f (next v) : ℤ) - f v ≠ 2) :
    HasGDL (4 :: ks) := by
  let m := ks.sum
  have hm' : 2 ≤ m := hm
  let c0 : ℕ → ℕ := fun j =>
    if j = 0 then 0 else if j = 1 then m + 1 else if j = 2 then m + 3 else m + 2
  let f' : Vert (4 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => c0 j.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 1
  have hf'_bound : ∀ v, f' v < (4 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change c0 j.1 < 4 + m
      dsimp only [c0]; split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 < 4 + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 j₁.1 = c0 j₂.1 at hEq
        have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change c0 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = c0 j₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin 4,
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then (m + 1 : ℤ) else if j.1 = 1 then 2 else if j.1 = 2 then -1
          else -(m + 2 : ℤ) := by
    intro ⟨j, hj⟩
    change (c0 (finRotate 4 ⟨j, hj⟩).1 : ℤ) - (c0 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c0] <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (4 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine hasGDL_of_nat f' hf'_bound hf'_inj ?_
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
      have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      have hn := hno ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      split_ifs at hEq <;> omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      have hn := hno ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      split_ifs at hEq <;> omega
    | succ i₂' =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl

lemma big4 (a b : ℕ) (ha : 4 ≤ a) (hb : 1 ≤ b) :
    HasGDL [4, 2 * b + 1, 2 * a + 1] := by
  obtain ⟨f0, hb0, hi0, hd0, hs1, hs2, hn0⟩ := c9_base
  have h1 := ping_pong_avoid (k := 9) (rest := []) (by norm_num) (a - 4)
    (fun d => d = 1 ∨ d = -1 ∨ d = 2) f0 hb0 hi0 hd0 (Or.inl ⟨hs1, hs2⟩)
    (by
      intro d (hd : d = 1 ∨ d = -1 ∨ d = 2)
      simp only [List.sum_cons, List.sum_nil]; push_cast; omega)
    hn0
  rw [show 9 + 2 * (a - 4) = 2 * a + 1 by omega] at h1
  obtain ⟨f1, hb1, hi1, hd1, hn1⟩ := h1
  obtain ⟨f2, hb2, hi2, hd2, hB1, hB2, hsm2⟩ :=
    master_three (ks := [2 * a + 1]) (by simp only [List.sum_cons, List.sum_nil]; omega)
      f1 hb1 hi1 hd1 (fun v h => hn1 v (Or.inl h))
  have hsum : (([2 * a + 1] : List ℕ).sum : ℤ) = 2 * a + 1 := by
    simp only [List.sum_cons, List.sum_nil]; push_cast; ring
  have h3 := ping_pong_avoid (k := 3) (rest := [2 * a + 1]) (by norm_num) (b - 1)
    (fun d => d = -1 ∨ d = 2) f2 hb2 hi2 hd2 (Or.inr ⟨hB1, hB2⟩)
    (by
      intro d (hd : d = -1 ∨ d = 2)
      simp only [List.sum_cons, List.sum_nil]; push_cast; omega)
    (by
      intro v (h : _ = -1 ∨ _ = 2)
      obtain ⟨u, hu⟩ := hsm2 v _ rfl (by omega) (by omega) (by omega)
      exact hn1 u (show _ = 1 ∨ _ = -1 ∨ _ = 2 by omega))
  rw [show 3 + 2 * (b - 1) = 2 * b + 1 by omega] at h3
  obtain ⟨f3, hb3, hi3, hd3, hn3⟩ := h3
  exact add_four (by simp only [List.sum_cons, List.sum_nil]; omega) f3 hb3 hi3 hd3 (fun v => ⟨fun h => hn3 v (Or.inl h), fun h => hn3 v (Or.inr h)⟩)

lemma w33 : HasGDL [4, 3, 3] :=
  hasGDL_of_nat (ks := [4, 3, 3])
    (fun v => ([[6, 4, 7, 1], [3, 9, 2], [5, 0, 8]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w35 : HasGDL [4, 3, 5] :=
  hasGDL_of_nat (ks := [4, 3, 5])
    (fun v => ([[7, 8, 4, 1], [9, 2, 6], [5, 3, 11, 0, 10]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w37 : HasGDL [4, 3, 7] :=
  hasGDL_of_nat (ks := [4, 3, 7])
    (fun v => ([[13, 2, 4, 1], [0, 5, 9], [10, 3, 11, 6, 12, 8, 7]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w55 : HasGDL [4, 5, 5] :=
  hasGDL_of_nat (ks := [4, 5, 5])
    (fun v => ([[13, 2, 4, 1], [0, 5, 9, 10, 8], [11, 7, 6, 12, 3]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w57 : HasGDL [4, 5, 7] :=
  hasGDL_of_nat (ks := [4, 5, 7])
    (fun v => ([[2, 3, 5, 12], [14, 6, 10, 1, 4],
      [11, 9, 8, 13, 7, 15, 0]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w77 : HasGDL [4, 7, 7] :=
  hasGDL_of_nat (ks := [4, 7, 7])
    (fun v => ([[10, 4, 2, 5], [0, 7, 3, 16, 17, 6, 15],
      [11, 8, 14, 9, 13, 1, 12]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma pair4 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasGDL [4, 2 * a + 1, 2 * b + 1] := by
  by_cases hb4 : 4 ≤ b
  · exact big4 b a hb4 ha
  by_cases ha4 : 4 ≤ a
  · exact hasGDL_perm ((List.Perm.swap (2 * a + 1) (2 * b + 1) []).cons 4) (big4 a b ha4 hb)
  interval_cases a <;> interval_cases b <;>
    first
    | exact w33
    | exact w35
    | exact w37
    | exact w55
    | exact w57
    | exact w77
    | exact hasGDL_perm (by decide) w35
    | exact hasGDL_perm (by decide) w37
    | exact hasGDL_perm (by decide) w57

end OMA.Rings4

theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H2_R1.H1 := by
  intro p q hp hp2 hq hq2
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b + 1 := ⟨q / 2, by omega⟩
  exact OMA.Rings4.pair4 a b (by omega) (by omega)
