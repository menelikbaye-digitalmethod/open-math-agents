import OMAStatements.S_oeis_a381616

-- Reduction oeis-a381616.R1 of OEIS A381616
-- Credit: @perturbedmuffin

/-!
Use divisor closure and the greedy coprimality window to reduce exact prime
runs to release times of as-yet unused composites.
-/

namespace OMA.R_oeis_a381616_R1

open OMA.S_oeis_a381616

private lemma candidateNonempty (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ∀ i < min m l.length, Nat.Coprime m (l.getD i 0)}.Nonempty := by
  obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (l.sum+1)
  have hlt (a : ℕ) (ha : a ∈ l) : a < p := by
    have h := List.le_sum_of_mem ha
    omega
  refine ⟨p, hp.pos, fun hm => (Nat.lt_irrefl _) (hlt p hm), ?_⟩
  intro i hi
  have hi' := hi.trans_le (min_le_right p l.length)
  rw [List.getD_eq_getElem _ _ hi']
  have hm := List.getElem_mem hi'
  exact hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hlt _ hm)) (Nat.le_of_dvd (hl _ hm) hd))

private lemma buildInvariants (k : ℕ) :
    (∀ a ∈ build k, 0 < a) ∧ ∀ d a : ℕ, a ∈ build k → d ∣ a → d ∈ build k := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)}
    let m := sInf S
    have hm : m ∈ S := Nat.sInf_mem (candidateNonempty _ ih.1)
    have hbuild : build (k+1) = m :: build k := rfl
    rw [hbuild]
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hm.1
      · exact ih.1 a ha
    · intro d a ha hd
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases he : d = m
        · exact List.mem_cons.mpr (.inl he)
        by_cases hu : d ∈ build k
        · exact List.mem_cons.mpr (.inr hu)
        have hlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm.1 hd) he
        exfalso
        have hdS : d ∈ S := by
          refine ⟨Nat.pos_of_dvd_of_pos hd hm.1, hu, ?_⟩
          intro i hi
          exact (hm.2.2 i (hi.trans_le (min_le_min_right _ hlt.le))).of_dvd_left hd
        exact (not_le_of_gt hlt) (Nat.sInf_le hdS)
      · exact List.mem_cons.mpr (.inr (ih.2 d a ha hd))

private lemma unusedPrimeCandidate (k p : ℕ) (hp : p.Prime) (hpu : p ∉ build k) :
    p ∈ {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)} := by
  refine ⟨hp.pos,hpu,?_⟩
  intro i hi
  have hi' := hi.trans_le (min_le_right p (build k).length)
  rw [List.getD_eq_getElem _ _ hi']
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hpu ((buildInvariants k).2 p _ (List.getElem_mem hi') hd))

private lemma nextGreedyMem (k : ℕ) :
    A (k+1) ∈ {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)} :=
  Nat.sInf_mem (candidateNonempty _ (buildInvariants k).1)

private lemma buildCons (k : ℕ) : build (k+1) = A (k+1) :: build k := rfl

private lemma buildLtUnusedPrime (k p : ℕ) (hp : p.Prime) (hpu : p ∉ build k) :
    ∀ m ∈ build k, m < p := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [buildCons] at hpu ⊢
    have hpu' : p ∉ build k := fun hh => hpu (List.mem_cons.mpr (.inr hh))
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hle : A (k+1) ≤ p := Nat.sInf_le (unusedPrimeCandidate k p hp hpu')
      exact lt_of_le_of_ne hle (fun h => hpu (List.mem_cons.mpr (.inl h.symm)))
    · exact ih hpu' m hm

private lemma linkIffPrimePair (k : ℕ) : Link (k+1) ↔ (A (k+1)).Prime ∧ (A (k+2)).Prime := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩, ?_⟩
  rintro ⟨hp,hr⟩
  have hpu := (nextGreedyMem k).2.1
  have hru := (nextGreedyMem (k+1)).2.1
  have hpmem : A (k+1) ∈ build (k+1) := by rw [buildCons]; simp
  refine ⟨hp,hr,buildLtUnusedPrime (k+1) _ hr hru _ hpmem,?_⟩
  intro q hpq hqr hq
  have hqu : q ∉ build (k+1) := by
    rw [buildCons]
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact (lt_irrefl _) hpq
    · exact (not_lt_of_ge hpq.le) (buildLtUnusedPrime k _ hp hpu _ h)
  exact (not_le_of_gt hqr) (Nat.sInf_le (unusedPrimeCandidate (k+1) q hq hqu))

private lemma buildLength (k : ℕ) : (build k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [buildCons,List.length_cons,ih]

private lemma compositeStepLe (k : ℕ) (ha : 1 < A (k+1)) (hnp : ¬ (A (k+1)).Prime) :
    A (k+1) ≤ k := by
  by_contra! hk
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd ha.ne'
  have hpne : p ≠ A (k+1) := fun he => hnp (he ▸ hp)
  have hm : A (k+1) ∈ build (k+1) := by rw [buildCons]; simp
  have hpMem := (buildInvariants (k+1)).2 p _ hm hpd
  rw [buildCons] at hpMem
  have hpOld := (List.mem_cons.mp hpMem).resolve_left hpne
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hpOld
  have hik : i < min (A (k+1)) (build k).length := lt_min
    (hi.trans_le (by rw [buildLength]; exact hk.le)) hi
  have hcop := (nextGreedyMem k).2.2 i hik
  rw [List.getD_eq_getElem _ _ hi,he] at hcop
  exact hp.coprime_iff_not_dvd.mp hcop.symm hpd

private lemma buildDrop (t r : ℕ) : (build (t+r)).drop r = build t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (build (t+r+1)).drop (r+1) = build t
    rw [buildCons, List.drop_succ_cons]
    exact ih

private lemma buildGetOld (t r i : ℕ) :
    (build (t+r)).getD (r+i) 0 = (build t).getD i 0 := by
  induction r with
  | zero => rw [Nat.add_zero, Nat.zero_add]
  | succ r ih =>
    change (build (t+r+1)).getD (r+1+i) 0 = _
    rw [show r+1+i=r+i+1 by omega, buildCons, List.getD_cons_succ]
    exact ih

private lemma buildGetNew (t r i : ℕ) (hi : i < r) :
    (build (t+r)).getD i 0 = A (t+r-i) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero =>
      rw [Nat.sub_zero]
      change (build (t+r+1)).getD 0 0 = A (t+r+1)
      rw [buildCons, List.getD_cons_zero]
    | succ i =>
      change (build (t+r+1)).getD (i+1) 0 = A (t+r+1-(i+1))
      rw [buildCons, List.getD_cons_succ, show t+r+1-(i+1)=t+r-i by omega]
      exact ih i (by omega)

private lemma one_mem_build (t : ℕ) (ht : 1 ≤ t) : 1 ∈ build t := by
  have hmin : A 1 ≤ 1 := Nat.sInf_le (show (1:ℕ) ∈ {m : ℕ | 0 < m ∧ m ∉ build 0 ∧
      ∀ i < min m (build 0).length, Nat.Coprime m ((build 0).getD i 0)} by simp [build])
  have hp : 0 < A 1 := (nextGreedyMem 0).1
  have ha : A 1 = 1 := by omega
  have hmem : 1 ∈ build 1 := by rw [show (1:ℕ)=0+1 by rfl, buildCons, ha]; simp
  have hsum : t = 1+(t-1) := by omega
  have hh : 1 ∈ (build (1+(t-1))).drop (t-1) := by simpa only [buildDrop] using hmem
  rw [← hsum] at hh
  exact List.mem_of_mem_drop hh

private lemma oldMem {t r d : ℕ} (hd : d ∈ build t) : d ∈ build (t + r) := by
  apply List.mem_of_mem_drop (i := r)
  rw [buildDrop]
  exact hd

/-- The finite witnesses include each length tabulated in A381616. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 43 → ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j

/-- After t, every unused composite eligible by size is blocked by an old
entry at the first n offsets. At the next offset the old portion permits a
composite m smaller than every unused prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 43 < n →
    ∃ t m : ℕ, 1 ≤ t ∧ ¬ (A t).Prime ∧ 1 < m ∧ ¬ m.Prime ∧ m ∉ build t ∧
      (∀ p ≤ m, p.Prime → p ∈ build t) ∧
      (∀ r < n, ∀ d ≤ t + r, 1 < d → ¬ d.Prime → d ∉ build t →
        ∃ i < min (d - r) t, ¬ Nat.Coprime d ((build t).getD i 0)) ∧
      (∀ i < min (m - n) t, Nat.Coprime m ((build t).getD i 0))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381616.main := by
  intro hfinite hclocks n hn
  by_cases hs : n ≤ 43
  · exact hfinite n hn hs
  obtain ⟨t, m, ht, htcomp, hm, hmcomp, hm_old, hsmall, hblock, hrelease⟩ :=
    hclocks n (lt_of_not_ge hs)
  have hprime (r : ℕ) (hr : r < n) : (A (t + r + 1)).Prime := by
    by_contra hcomp
    let d := A (t + r + 1)
    have hchosen := nextGreedyMem (t + r)
    have hdo : d ∉ build t := fun h => hchosen.2.1 (oldMem h)
    have hd : 1 < d := by
      have hp : 0 < d := hchosen.1
      have hne : d ≠ 1 := fun h => hdo (h.symm ▸ one_mem_build t ht)
      omega
    have hdle : d ≤ t + r := compositeStepLe (t + r) hd hcomp
    obtain ⟨i, hi, hconflict⟩ := hblock r hr d hdle hd hcomp hdo
    have hil := hi.trans_le (min_le_left _ _)
    have hir := hi.trans_le (min_le_right _ _)
    have hwin : r + i < min d (build (t + r)).length := by
      rw [buildLength]
      exact lt_min (by omega) (by omega)
    exact hconflict (by simpa only [buildGetOld] using hchosen.2.2 (r + i) hwin)
  have hag (r : ℕ) (hp : (A (t + r + 1)).Prime) : m < A (t + r + 1) := by
    by_contra! hle
    exact (nextGreedyMem (t + r)).2.1 (oldMem (hsmall _ hle hp))
  have hm_new : m ∉ build (t + n) := by
    intro hmem
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
    have hd : (build (t + n)).getD i 0 = m := (List.getD_eq_getElem _ _ hi).trans he
    by_cases hi_new : i < n
    · have hp := hprime (n - i - 1) (by omega)
      rw [buildGetNew t n i hi_new, show t + n - i = t + (n - i - 1) + 1 by omega] at hd
      exact hmcomp (hd ▸ hp)
    · have hi_old : i - n < (build t).length := by rw [buildLength] at hi ⊢; omega
      rw [show i = n + (i - n) by omega, buildGetOld, List.getD_eq_getElem _ _ hi_old] at hd
      exact hm_old (hd ▸ List.getElem_mem hi_old)
  have hfinal : A (t + n + 1) ≤ m := by
    apply Nat.sInf_le
    refine ⟨by omega, hm_new, ?_⟩
    intro i hi
    by_cases hi_new : i < n
    · have hp := hprime (n - i - 1) (by omega)
      have hgt := hag (n - i - 1) hp
      rw [buildGetNew t n i hi_new, show t + n - i = t + (n - i - 1) + 1 by omega]
      exact (hp.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt hgt) (Nat.le_of_dvd (by omega) hd))).symm
    · have hil := hi.trans_le (min_le_left _ _)
      have hir := hi.trans_le (min_le_right _ _)
      rw [buildLength] at hir
      have hi_old : i - n < min (m - n) t := lt_min (by omega) (by omega)
      rw [show i = n + (i - n) by omega, buildGetOld]
      exact hrelease _ hi_old
  refine ⟨t + 1, by omega, hprime 0 (by omega), ?_, ?_, ?_⟩
  · intro _
    rw [show t + 1 - 1 = t by omega]
    exact fun h => htcomp h.1
  · intro i hi
    rw [show t + 1 + i = t + i + 1 by omega]
    apply (linkIffPrimePair (t + i)).mpr
    exact ⟨hprime i (by omega), by simpa only [← Nat.add_assoc] using hprime (i + 1) hi⟩
  · rw [show t + 1 + n - 1 = t + n by omega]
    intro h
    exact (not_le_of_gt (hag n h.2.1)) hfinal

end OMA.R_oeis_a381616_R1
