import OMAReductions.R_oeis_a251360_R1

-- Reduction oeis-a251360.R1.H1.R1 of step oeis-a251360.R1.H1
-- Credit: @wesleyfei1

open OMA.S_oeis_a251360

namespace A251360Multiplicity

theorem place_gt (p : ℕ) : p < (10 ^ (Nat.digits 10 p).length) := by
  exact Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)

theorem concat_repeated (l : List ℕ) (p e : ℕ) :
    catList (l ++ List.replicate e p) =
      catList l * (10 ^ (Nat.digits 10 p).length) ^ e + p * ∑ i ∈ Finset.range e, (10 ^ (Nat.digits 10 p).length) ^ i := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have hstep (xs : List ℕ) :
        catList (xs ++ [p]) = catList xs * (10 ^ (Nat.digits 10 p).length) + p := by
      simp [catList, List.foldl_append]
    rw [hstep, ih, pow_succ, geom_sum_succ]
    ring

theorem primeCounting_add_le (x t : ℕ) :
    Nat.primeCounting (x + t) ≤ Nat.primeCounting x + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h (a : ℕ) : Nat.primeCounting (a + 1) ≤ Nat.primeCounting a + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
      split <;> omega
    exact (h (x + t)).trans (Nat.add_le_add_right ih 1)

theorem pow_derivative_le (x t e : ℕ) :
    x ^ (e + 1) + ((e + 1) * x ^ e) * t ≤ (x + t) ^ (e + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hmul := Nat.mul_le_mul_right (x + t) ih
    calc
      x ^ (e + 1 + 1) + ((e + 1 + 1) * x ^ (e + 1)) * t
          = (x ^ (e + 1) + ((e + 1) * x ^ e) * t) * x
              + x ^ (e + 1) * t := by
                simp only [pow_succ]
                ring
      _ ≤ (x ^ (e + 1) + ((e + 1) * x ^ e) * t) * (x + t) := by
            rw [Nat.mul_add]
            gcongr
            exact Nat.le_add_right _ _
      _ ≤ (x + t) ^ (e + 1 + 1) := by simpa only [pow_succ _ (e + 1)] using hmul

theorem too_many_required_after {A R M e x y : ℕ}
    (he : 0 < e) (hxy : x < y) (hg : R < M * e * x ^ (e - 1))
    (hx : Nat.primeCounting (A + R * x) = M * x ^ e) :
    Nat.primeCounting (A + R * y) < M * y ^ e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy.le
  have ht : 0 < t := by omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hg hx ⊢
  have hstrict := Nat.mul_lt_mul_of_pos_right hg ht
  have hpow := Nat.mul_le_mul_left M (pow_derivative_le x t e)
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at hpow
  have hcount := primeCounting_add_le (A + R * x) (R * t)
  rw [Nat.add_assoc A, ← Nat.mul_add, hx] at hcount
  omega

end A251360Multiplicity

namespace OMA.R_oeis_a251360_R1_H1_R1

open A251360Multiplicity

/-- Where the required count grows faster than the interval length, test only
the maximal admissible last factor in each decimal block. -/
def H1 : Prop :=
  ∀ (l : List ℕ) (e d : ℕ), l.Pairwise (· ≤ ·) →
    (∀ p ∈ l, p.Prime) → 0 < e → (¬ l.Nodup ∨ 2 ≤ e) →
    let B := 10 ^ d
    let A := catList l * B ^ e
    let R := ∑ i ∈ Finset.range e, B ^ i
    let q := ((Finset.range B).filter (fun t =>
      R < l.prod * e * t ^ (e - 1) ∧ l.prod * t ^ e ≤ Nat.primeCounting (A + R * t))).sup id
    q.Prime → (Nat.digits 10 q).length = d → (∀ p ∈ l, p < q) →
    Nat.primeCounting (A + R * q) ≠ l.prod * q ^ e

/-- Where that growth comparison is unavailable, the largest prime repeats
and the prime count must avoid the stated polynomial value. -/
def H2 : Prop :=
  ∀ (l : List ℕ) (q e : ℕ), l.Pairwise (· ≤ ·) →
    (∀ p ∈ l, p.Prime ∧ p < q) → q.Prime → 2 ≤ e →
    let B := 10 ^ (Nat.digits 10 q).length
    let R := ∑ i ∈ Finset.range e, B ^ i
    l.prod * e * q ^ (e - 1) ≤ R →
    Nat.primeCounting (catList l * B ^ e + R * q) ≠ l.prod * q ^ e

theorem sorted_last_block (xs : List ℕ) (hxs : xs.Pairwise (· ≤ ·)) (hn : xs ≠ []) :
    ∃ (l : List ℕ) (p e : ℕ), 0 < e ∧ xs = l ++ List.replicate e p ∧ ∀ q ∈ l, q < p := by
  induction xs using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton xs q ih =>
    obtain ⟨hs, _, hle⟩ := List.pairwise_append.mp hxs
    by_cases hnil : xs = []
    · subst xs
      exact ⟨[], q, 1, by decide, rfl, by simp⟩
    obtain ⟨l, p, e, he, rfl, hlt⟩ := ih hs hnil
    have hp : p ∈ l ++ List.replicate e p :=
      List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨he.ne', rfl⟩))
    have hpq : p ≤ q := hle p hp q (by simp)
    rcases hpq.eq_or_lt with rfl | hltq
    · exact ⟨l, p, e + 1, by omega, by rw [List.replicate_succ', List.append_assoc], hlt⟩
    · refine ⟨l ++ List.replicate e p, q, 1, by decide, rfl, ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with hmem | hmem
      · exact (hlt t hmem).trans hltq
      · exact (List.mem_replicate.mp hmem).2 ▸ hltq

theorem candidate_eq_maximum {A B R M p e : ℕ}
    (he : 0 < e) (hB : p < B) (hg : R < M * e * p ^ (e - 1))
    (hp : Nat.primeCounting (A + R * p) = M * p ^ e) :
    p = ((Finset.range B).filter (fun t =>
      R < M * e * t ^ (e - 1) ∧ M * t ^ e ≤ Nat.primeCounting (A + R * t))).sup id := by
  let s := (Finset.range B).filter (fun t =>
    R < M * e * t ^ (e - 1) ∧ M * t ^ e ≤ Nat.primeCounting (A + R * t))
  have hm : p ∈ s := by simp [s, hB, hg, hp]
  change p = s.sup id
  apply le_antisymm (Finset.le_sup (f := id) hm)
  apply Finset.sup_le
  intro t ht
  by_contra! hpt
  have hstrict := too_many_required_after he hpt hg hp
  exact hstrict.not_ge (Finset.mem_filter.mp ht).2.2

theorem main : H1 → H2 → OMA.R_oeis_a251360_R1.H1 := by
  intro hlarge hsmall k hk hfix
  by_contra hnonsq
  have hne : k.primeCounting.primeFactorsList ≠ [] := by
    intro hnil
    simp [withMult, catList, hnil] at hfix
    omega
  have hn : k.primeCounting ≠ 0 := by
    intro hz
    exact hne (by simp [hz])
  obtain ⟨l, p, e, he, hlist, hlt⟩ :=
    sorted_last_block k.primeCounting.primeFactorsList (Nat.primeFactorsList_sorted _).pairwise hne
  have hlprime : ∀ q ∈ l, q.Prime := by
    intro q hq
    apply Nat.prime_of_mem_primeFactorsList
    rw [hlist]
    exact List.mem_append.mpr (Or.inl hq)
  have hp : p.Prime := by
    apply Nat.prime_of_mem_primeFactorsList
    rw [hlist]
    exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨he.ne', rfl⟩))
  have hsorted : l.Pairwise (· ≤ ·) := by
    have hs := (Nat.primeFactorsList_sorted k.primeCounting).pairwise
    rw [hlist] at hs
    exact (List.pairwise_append.mp hs).1
  have hprod : k.primeCounting = l.prod * p ^ e := by
    rw [← Nat.prod_primeFactorsList hn, hlist, List.prod_append, List.prod_replicate]
  have hbad : ¬ l.Nodup ∨ 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    apply hnonsq
    apply (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr
    rw [hlist, he1]
    apply h.1.append (by simp)
    intro q hq hp'
    have hqp : q = p := by simpa using hp'
    exact (hlt q hq).ne hqp
  let d := (Nat.digits 10 p).length
  let B := 10 ^ d
  let A := catList l * B ^ e
  let R := ∑ i ∈ Finset.range e, B ^ i
  have hconcat : k = A + R * p := by
    rw [withMult, hlist, concat_repeated, Nat.mul_comm p] at hfix
    exact hfix
  have hcheck : Nat.primeCounting (A + R * p) = l.prod * p ^ e := hconcat ▸ hprod
  by_cases hg : R < l.prod * e * p ^ (e - 1)
  · have hpmax := candidate_eq_maximum he (show p < B from place_gt p) hg hcheck
    have hexclude := hlarge l e d hsorted hlprime he hbad
    change let q := ((Finset.range B).filter (fun t =>
      R < l.prod * e * t ^ (e - 1) ∧ l.prod * t ^ e ≤ Nat.primeCounting (A + R * t))).sup id
      q.Prime → (Nat.digits 10 q).length = d → (∀ p ∈ l, p < q) →
      Nat.primeCounting (A + R*q) ≠ l.prod * q ^ e at hexclude
    rw [← hpmax] at hexclude
    exact hexclude hp rfl hlt hcheck
  · have hge : 2 ≤ e := by
      by_contra! hbelow
      have he1 : e = 1 := by omega
      have hnot : ¬ l.Nodup := hbad.resolve_right (by omega)
      have hm : 1 < l.prod := by
        cases l with
        | nil => exact (hnot (by simp)).elim
        | cons a l =>
          have ha := hlprime a (by simp)
          have ht : 0 < l.prod :=
            List.prod_pos (fun q hq => (hlprime q (by simp [hq])).pos)
          exact ha.one_lt.trans_le (Nat.le_mul_of_pos_right a ht)
      apply hg
      simpa [R, he1] using hm
    exact hsmall l p e hsorted (fun q hq => ⟨hlprime q hq, hlt q hq⟩) hp hge
      (Nat.le_of_not_gt hg) hcheck

end OMA.R_oeis_a251360_R1_H1_R1
