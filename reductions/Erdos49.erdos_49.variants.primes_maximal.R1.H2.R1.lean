import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1
import Mathlib.NumberTheory.Bertrand

/-! Reduce the composite-tail bound to singleton prime gaps and minimal overlapping chains. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1

/-- Every eligible odd singleton has a prime strictly above its totient and at most the singleton. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ n.Prime → 3 ≤ n.totient → n.totient.primeCounting < n.primeCounting

/-- In a minimal failure with more than one term, the prime count falls short by exactly
one and the prime intervals of the composite terms overlap across every cut. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (a b : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → (∀ n ∈ A, ¬ n.Prime) → 3 ≤ a.totient →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

lemma primeCounting_lt_of_even (n : ℕ) (hn : Even n) (hφ : 3 ≤ n.totient) :
    n.totient.primeCounting < n.primeCounting := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hφ
  have hφm : (2 * m).totient ≤ m := by
    calc
      (2 * m).totient ≤ (Finset.range m).card := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_le_card_of_injOn (fun x => x / 2) ?_ ?_
        · intro x hx
          have hxm := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
          exact Finset.mem_range.mpr (show x / 2 < m by omega)
        · intro x hx y hy hxy
          have hodd {k : ℕ}
              (hk : k ∈ (Finset.range (2 * m)).filter ((2 * m).Coprime)) : ¬ 2 ∣ k :=
            Nat.prime_two.coprime_iff_not_dvd.mp
              ((Finset.mem_filter.mp hk).2.of_dvd_left (dvd_mul_right 2 m))
          have hx' := hodd hx
          have hy' := hodd hy
          change x / 2 = y / 2 at hxy
          omega
      _ = m := Finset.card_range m
  obtain ⟨q, hq, hmq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
  simp only [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.totient_le _), hprime⟩
  · intro heq
    have hmem : q ∈ (2 * m).primesLE := Nat.mem_primesLE.mpr ⟨hqn, hq⟩
    rw [← heq] at hmem
    exact (hφm.trans_lt hmq).not_ge (Nat.le_of_mem_primesLE hmem)

lemma chain_bound (h₁ : H1) (h₂ : H2) (A : Finset ℕ) :
    ∀ a b : ℕ, a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
      (∀ n ∈ A, ¬ n.Prime) → 3 ≤ a.totient →
      StrictMonoOn Nat.totient (A : Set ℕ) →
      a.totient.primeCounting + A.card ≤ b.primeCounting := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro a b ha hb hab hnp hpa hm
    have hab_le := (hab b hb).1
    rcases hab_le.eq_or_lt with h | hab_lt
    · subst b
      have hA : A = {a} := by
        ext n
        simpa using ⟨fun hn => le_antisymm (hab n hn).2 (hab n hn).1,
          fun h => h ▸ ha⟩
      have h : a.totient.primeCounting < a.primeCounting := by
        rcases Nat.even_or_odd a with he | ho
        · exact primeCounting_lt_of_even a he hpa
        · exact h₁ a ho (hnp a ha) hpa
      rw [hA, Finset.card_singleton]
      omega
    by_contra! hbad
    have hcut (t : ℕ) (hat : a ≤ t) (htb : t < b) :
        ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧
          a.totient.primeCounting + (A.filter (· ≤ t)).card ≤ x.primeCounting ∧
          y.totient.primeCounting + (A.filter (t < ·)).card ≤ b.primeCounting := by
      let L := A.filter (· ≤ t)
      let R := A.filter (t < ·)
      have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, hat⟩
      have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hb, htb⟩
      have hLss : L ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
        have h : b ∈ L := he.symm ▸ hb
        exact htb.not_ge (Finset.mem_filter.mp h).2
      have hRss : R ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
        have h : a ∈ R := he.symm ▸ ha
        exact hat.not_gt (Finset.mem_filter.mp h).2
      let x := L.max' ⟨a, haL⟩
      let y := R.min' ⟨b, hbR⟩
      obtain ⟨hx, hxt⟩ : x ∈ A ∧ x ≤ t := Finset.mem_filter.mp (L.max'_mem _)
      obtain ⟨hy, hty⟩ : y ∈ A ∧ t < y := Finset.mem_filter.mp (R.min'_mem _)
      have hφay := hm ha hy (hat.trans_lt hty)
      refine ⟨x, hx, y, hy, hxt, hty, ?_, ?_⟩
      · refine ih L hLss a x haL (L.max'_mem _) ?_
          (fun n hn => hnp n (hLss.le hn)) hpa (hm.mono hLss.le)
        exact fun n hn => ⟨(hab n (hLss.le hn)).1, L.le_max' n hn⟩
      · refine ih R hRss y b (R.min'_mem _) hbR ?_
          (fun n hn => hnp n (hRss.le hn)) (by omega) (hm.mono hRss.le)
        exact fun n hn => ⟨R.min'_le n hn, (hab n (hRss.le hn)).2⟩
    have hparts (t : ℕ) : (A.filter (· ≤ t)).card + (A.filter (t < ·)).card = A.card := by
      simpa only [not_le] using A.card_filter_add_card_filter_not (fun n => n ≤ t)
    obtain ⟨x, hx, y, hy, hxa, hay, hleft, hright⟩ := hcut a le_rfl hab_lt
    have hsmall : A.filter (· ≤ a) = {a} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hn, hle⟩ => le_antisymm hle (hab n hn).1, ?_⟩
      rintro rfl
      exact ⟨ha, le_rfl⟩
    have hφle := Nat.monotone_primeCounting (hm ha hy hay).le
    have hAcard := hparts a
    rw [hsmall, Finset.card_singleton] at hAcard
    have hcard : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab_lt.ne⟩
    refine h₂ A a b ha hb hab hcard hnp hpa hm (by omega) ?_
    intro t hat htb
    obtain ⟨x, hx, y, hy, hxt, hty, hl, hr⟩ := hcut t hat htb
    have hc := hparts t
    exact ⟨x, hx, y, hy, hxt, hty, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H2 := by
  intro h₁ h₂ p N hp hprime hpN A hAN hnp hm
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    let b := A.max' hA
    have ha : a ∈ A := A.min'_mem hA
    have hb : b ∈ A := A.max'_mem hA
    have hbound := chain_bound h₁ h₂ A a b ha hb
      (fun n hn => ⟨A.min'_le n hn, A.le_max' n hn⟩)
      (fun n hn => (hnp n hn).1) ((hp.trans_le (hnp a ha).2) : 3 ≤ a.totient) hm
    have hp' := Nat.monotone_primeCounting (hnp a ha).2
    have hN := Nat.monotone_primeCounting (Finset.mem_Ioc.mp (hAN hb)).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.add_zero]
    exact Nat.monotone_primeCounting hpN

lemma normalized_bound_of_target
    (h : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H2) (A : Finset ℕ)
    (a b : ℕ) (ha : a ∈ A) (hab : ∀ n ∈ A, a ≤ n ∧ n ≤ b)
    (hnp : ∀ n ∈ A, ¬ n.Prime) (hφ : 3 ≤ a.totient)
    (hm : StrictMonoOn Nat.totient (A : Set ℕ)) :
    a.totient.primeCounting + A.card ≤ b.primeCounting := by
  have h3 : 3 ∈ a.totient.primesLE := Nat.mem_primesLE.mpr ⟨hφ, Nat.prime_three⟩
  let p := a.totient.primesLE.max' ⟨3, h3⟩
  have hp : p ∈ a.totient.primesLE := Finset.max'_mem _ _
  have hp3 : 3 ≤ p := Finset.le_max' _ _ h3
  have hpa : p < a :=
    (Nat.le_of_mem_primesLE hp).trans_lt (Nat.totient_lt _ (by have := Nat.totient_le a; omega))
  have hprimes : p.primesLE = a.totient.primesLE := by
    ext q
    constructor
    · intro hq
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hq).trans (Nat.le_of_mem_primesLE hp),
        Nat.prime_of_mem_primesLE hq⟩
    · intro hq
      exact Nat.mem_primesLE.mpr ⟨Finset.le_max' _ _ hq, Nat.prime_of_mem_primesLE hq⟩
  have hpc : p.primeCounting = a.totient.primeCounting := by
    simp only [← Nat.primesLE_card_eq_primeCounting, hprimes]
  rw [← hpc]
  refine h p b hp3 (Nat.prime_of_mem_primesLE hp) (hpa.le.trans (hab a ha).2) A ?_ ?_ hm
  · exact fun n hn => Finset.mem_Ioc.mpr ⟨hpa.trans_le (hab n hn).1, (hab n hn).2⟩
  · intro n hn
    exact ⟨hnp n hn, (Nat.le_of_mem_primesLE hp).trans (hm.monotoneOn ha hn (hab n hn).1)⟩

theorem iff_hypotheses : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  · intro n ho hn hφ
    have hsingle := normalized_bound_of_target h {n} n n (by simp)
      (by simp) (by simpa) hφ (by simp [StrictMonoOn])
    simp only [Finset.card_singleton] at hsingle
    omega
  · intro A a b ha hb hab hcard hnp hφ hm hshort hoverlap
    have hbound := normalized_bound_of_target h A a b ha hab hnp hφ hm
    omega

theorem prime_in_oppermann_interval_of_prime (h : H1) {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    ∃ r : ℕ, r.Prime ∧ q * (q - 1) < r ∧ r < q ^ 2 := by
  have hn : ¬ (q ^ 2).Prime := Nat.Prime.not_prime_pow le_rfl
  have htot : (q ^ 2).totient = q * (q - 1) := by
    simpa using Nat.totient_prime_pow_succ hq 1
  have hle : q ≤ (q ^ 2).totient := by
    rw [htot]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hcount := h (q ^ 2) hodd.pow hn (hq3.trans hle)
  simp only [← Nat.primesLE_card_eq_primeCounting] at hcount
  obtain ⟨r, hr, hnmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
  obtain ⟨hrle, hrp⟩ := Nat.mem_primesLE.mp hr
  have hrlt : r < q ^ 2 := lt_of_le_of_ne hrle (fun he => hn (he ▸ hrp))
  have hltr : (q ^ 2).totient < r :=
    lt_of_not_ge (fun hrle => hnmem (Nat.mem_primesLE.mpr ⟨hrle, hrp⟩))
  exact ⟨r, hrp, htot ▸ hltr, hrlt⟩

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1
