import OMAStatements.S_oeis_a375563

namespace A375563

open OMA.S_oeis_a375563

private def nextSet (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ Compatible (a n) m}

private lemma not_seen_above_sup (a : ℕ → ℕ) {N m : ℕ}
    (hm : (Finset.range N).sup a < m) (i : ℕ) (hi : i < N) : a i ≠ m :=
  ne_of_lt ((Finset.le_sup (f := a) (Finset.mem_range.mpr hi)).trans_lt hm)

private theorem nextSet_nonempty (a : ℕ → ℕ) (n : ℕ) (hp : 0 < a n) :
    (nextSet a n).Nonempty := by
  let K := (Finset.range (n + 1)).sup a + 1
  have hK : K ≤ a n * K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ a n by omega)
  have hsmall : (Finset.range (n+1)).sup a < a n * K := by
    exact (Nat.lt_succ_self _).trans_le hK
  by_cases hn : (a n).Prime
  · refine ⟨a n * K, (Nat.zero_le _).trans_lt hsmall, ?_, ?_⟩
    · intro i hi
      exact not_seen_above_sup a hsmall i (by omega)
    · simp [Compatible, hn, hn.coprime_iff_not_dvd]
  · have hgt : (Finset.range (n+1)).sup a < a n * K + 1 := by omega
    refine ⟨a n * K+1, (Nat.zero_le _).trans_lt hgt, ?_, ?_⟩
    · intro i hi
      exact not_seen_above_sup a hgt i (by omega)
    · rw [Compatible, if_neg hn, Nat.add_comm, Nat.coprime_add_mul_left_right]
      simp

private noncomputable def canonical : ℕ → ℕ
  | 0 => 1
  | n+1 => sInf {m : ℕ | 0 < m ∧
      (∀ i : Fin (n+1), canonical i.val ≠ m) ∧ Compatible (canonical n) m}
termination_by n => n
decreasing_by all_goals first | exact Nat.lt_succ_self _ | exact i.isLt

private theorem canonical_least (n : ℕ) (hpos : 0 < canonical n) :
    IsLeast (nextSet canonical n) (canonical (n+1)) := by
  have he :
      {m : ℕ | 0 < m ∧ (∀ i : Fin (n+1), canonical i.val ≠ m) ∧ Compatible (canonical n) m} =
        nextSet canonical n := by
    ext m
    constructor
    · rintro ⟨h0, hf, hc⟩
      exact ⟨h0, fun i hi => hf ⟨i, by omega⟩, hc⟩
    · rintro ⟨h0, hf, hc⟩
      exact ⟨h0, fun i => hf i.val (by have := i.isLt; omega), hc⟩
  rw [canonical, he]
  exact ⟨Nat.sInf_mem (nextSet_nonempty canonical n hpos), fun _ h => Nat.sInf_le h⟩

private theorem canonical_spec : IsA375563 canonical := by
  refine ⟨by rw [canonical], ?_⟩
  change ∀ n, IsLeast (nextSet canonical n) (canonical (n+1))
  intro n
  induction n with
  | zero => exact canonical_least 0 (by rw [canonical]; decide)
  | succ n ih => exact canonical_least (n+1) ih.1.1

private lemma value_pos {a : ℕ → ℕ} (ha : IsA375563 a) (n : ℕ) : 0 < a n := by
  cases n with
  | zero => rw [ha.1]; decide
  | succ n => exact (ha.2 n).1.1

private lemma value_ne_of_lt {a : ℕ → ℕ} (ha : IsA375563 a) {i j : ℕ} (h : i < j) :
    a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j => exact (ha.2 j).1.2.1 i (by omega)

private lemma sequence_injective {a : ℕ → ℕ} (ha : IsA375563 a) : Function.Injective a := by
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => value_ne_of_lt ha h he.symm))
    (le_of_not_gt (fun h => value_ne_of_lt ha h he))

private lemma first_prime {a : ℕ → ℕ} (ha : IsA375563 a) : a 1 = 2 := by
  have hu : a 1 ≤ 2 := by
    apply (ha.2 0).2
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [ha.1]
    · simp [Compatible, ha.1, Nat.not_prime_one]
  have hn : a 0 ≠ a 1 := value_ne_of_lt ha (by decide)
  have hp := value_pos ha 1
  rw [ha.1] at hn
  omega

private lemma minimum_multiple {p m : ℕ} (hm : 0 < m) (hne : m ≠ p) (hd : p ∣ m) :
    2*p ≤ m := by
  obtain ⟨r, hr⟩ := hd
  have h2 : 2 ≤ r := by
    by_contra! ht
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    · simp at hr
      omega
    · exact hne (by simpa using hr)
  rw [hr]
  simpa only [Nat.mul_comm 2 p] using Nat.mul_le_mul_left p h2

private lemma next_after_two {a : ℕ → ℕ} (ha : IsA375563 a) : a 2 = 4 := by
  have hf := first_prime ha
  have hd : 2 ∣ a 2 := by
    have h := (ha.2 1).1.2.2
    rw [Compatible, hf, if_pos Nat.prime_two, Nat.prime_two.coprime_iff_not_dvd] at h
    exact not_not.mp h
  have hn : a 2 ≠ 2 := by
    intro he
    exact (value_ne_of_lt ha (by decide : 1 < 2)) (hf.trans he.symm)
  have hl : 4 ≤ a 2 := minimum_multiple (value_pos ha 2) hn hd
  have hu : a 2 ≤ 4 := by
    apply (ha.2 1).2
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp [ha.1]
      · simp [hf]
    · rw [Compatible, hf, if_pos Nat.prime_two]
      decide
  exact le_antisymm hu hl

private lemma prime_successor {a : ℕ → ℕ} (ha : IsA375563 a) (n : ℕ)
    (hp : (a n).Prime) : a (n+1) = 2*a n := by
  by_cases htwo : a n = 2
  · have he : n = 1 := sequence_injective ha (htwo.trans (first_prime ha).symm)
    subst n
    simp [first_prime ha, next_after_two ha]
  · have fresh : ∀ i ≤ n, a i ≠ 2 * a n := by
      intro i hi hi_eq
      cases i with
      | zero =>
        have h := hp.two_le
        rw [ha.1] at hi_eq
        omega
      | succ i =>
        by_cases hq : (a i).Prime
        · have hd : a i ∣ 2 * a n := by
            have h := (ha.2 i).1.2.2
            rw [show a (i+1) = 2*a n from hi_eq, Compatible, if_pos hq,
              hq.coprime_iff_not_dvd] at h
            exact not_not.mp h
          rcases hq.dvd_mul.mp hd with hd2 | hdp
          · rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h | h
            · exact hq.ne_one h
            · have hi1 : i = 1 := sequence_injective ha (h.trans (first_prime ha).symm)
              subst i
              rw [show a 2 = 4 from next_after_two ha] at hi_eq
              exact htwo (by omega)
          · rcases (Nat.dvd_prime hp).mp hdp with h | h
            · exact hq.ne_one h
            · exact value_ne_of_lt ha (by omega : i < n) h
        · have hc : Nat.Coprime (a i) (2 * a n) := by
            simpa [Compatible, hq, hi_eq] using (ha.2 i).1.2.2
          have hp_coprime : Nat.Coprime (a i) (a n) := (Nat.coprime_mul_iff_right.mp hc).2
          have hu : a (i+1) ≤ a n := by
            apply (ha.2 i).2
            exact ⟨hp.pos, fun j hj => value_ne_of_lt ha
              (show j < n by omega), by simpa only [Compatible, if_neg hq] using hp_coprime⟩
          have hh := hp.two_le
          omega
    have hu : a (n+1) ≤ 2*a n := by
      apply (ha.2 n).2
      refine ⟨by have := hp.pos; omega, fresh, ?_⟩
      rw [Compatible, if_pos hp, hp.coprime_iff_not_dvd]
      simp
    have hd : a n ∣ a (n+1) := by
      simpa [Compatible, hp, hp.coprime_iff_not_dvd] using (ha.2 n).1.2.2
    exact le_antisymm hu (minimum_multiple (value_pos ha (n+1))
      (value_ne_of_lt ha (show n<n+1 by omega)).symm hd)

private lemma eventually_large {a : ℕ → ℕ} (ha : IsA375563 a) (B : ℕ) :
    ∃ N, ∀ n ≥ N, B < a n := by
  have hf : (a ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage (sequence_injective ha).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N+1, fun n hn => lt_of_not_ge fun he => ?_⟩
  have h := hN (show n ∈ a ⁻¹' Set.Iic B from he)
  omega

private lemma incompatible_with_missing {a : ℕ → ℕ} (ha : IsA375563 a) {m n : ℕ}
    (hm : 0 < m) (hg : ∀ i, a i ≠ m) (hn : ¬ (a n).Prime) (hlt : m < a (n+1)) :
    ¬ Nat.Coprime (a n) m := by
  intro hc
  have he : a (n+1) ≤ m :=
    (ha.2 n).2 ⟨hm, fun i _ => hg i, by simpa only [Compatible, if_neg hn] using hc⟩
  exact (not_le_of_gt hlt) he

private theorem prime_occurs {a : ℕ → ℕ} (ha : IsA375563 a) {p : ℕ} (hp : p.Prime) :
    ∃ n, a n = p := by
  by_contra! hh
  have hp2 : p ≠ 2 := fun h => hh 1 ((first_prime ha).trans h.symm)
  obtain ⟨N,hN⟩ := eventually_large ha p
  have hd (j : ℕ) (hj : N ≤ j) (hn : ¬ (a j).Prime) : p ∣ a j := by
    by_contra habs
    apply incompatible_with_missing ha hp.pos hh hn (hN (j+1) (by omega))
    exact (hp.coprime_iff_not_dvd.mpr habs).symm
  have hn (j : ℕ) (hj : N ≤ j) : ¬ (a j).Prime := by
    intro hq
    have he := prime_successor ha j hq
    have hc : ¬ (a (j+1)).Prime := by
      rw [he]
      exact Nat.not_prime_mul (by decide) hq.ne_one
    have hdp := hd (j+1) (by omega) hc
    rw [he] at hdp
    rcases hp.dvd_mul.mp hdp with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
      · exact hp.ne_one h
      · exact hp2 h
    · rcases (Nat.dvd_prime hq).mp h with h | h
      · exact hp.ne_one h
      · exact hh j h.symm
  have hcop := (ha.2 N).1.2.2
  rw [Compatible, if_neg (hn N le_rfl)] at hcop
  have hh1 := Nat.dvd_gcd (hd N le_rfl (hn N le_rfl))
    (hd (N+1) (by omega) (hn (N+1) (by omega)))
  change (a N).gcd (a (N+1)) = 1 at hcop
  rw [hcop] at hh1
  exact hp.ne_one (Nat.dvd_one.mp hh1)

private lemma large_prime (a : ℕ → ℕ) (N M : ℕ) :
    ∃ p, p.Prime ∧ max M ((Finset.range N).sup a) < p := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max M ((Finset.range N).sup a) + 1)
  exact ⟨p,hq,by omega⟩

private lemma late_index {a : ℕ → ℕ} {N j : ℕ}
    (h : (Finset.range N).sup a < a j) : N ≤ j := by
  exact le_of_not_gt (fun hj => not_seen_above_sup a h j hj rfl)

private lemma prime_coprime_of_lt {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p) :
    Nat.Coprime p m := by
  apply hp.coprime_iff_not_dvd.mpr
  exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hm h)

private theorem odd_occurs {a : ℕ → ℕ} (ha : IsA375563 a) {m : ℕ} (hm : 0 < m)
    (hodd : Odd m) : ∃ n, a n = m := by
  by_contra! hh
  obtain ⟨N,hN⟩ := eventually_large ha m
  obtain ⟨p,hp,hgt⟩ := large_prime a N m
  obtain ⟨j,hj⟩ := prime_occurs ha hp
  have hlate : N ≤ j := late_index (hj ▸ (lt_of_le_of_lt (le_max_right _ _) hgt))
  have hmul : a (j+1) = 2*p := by rw [prime_successor ha j (hj.symm ▸ hp), hj]
  have hcomp : ¬ (a (j+1)).Prime := by
    rw [hmul]
    exact Nat.not_prime_mul (by decide) hp.ne_one
  have hcop : Nat.Coprime (a (j+1)) m := by
    rw [hmul, Nat.coprime_mul_iff_left]
    exact ⟨Nat.coprime_two_left.mpr hodd, prime_coprime_of_lt hp hm
      (lt_of_le_of_lt (le_max_left _ _) hgt)⟩
  exact (incompatible_with_missing ha hm hh hcomp (hN (j+2) (by omega))) hcop

private theorem all_occurs {a : ℕ → ℕ} (ha : IsA375563 a) {m : ℕ} (hm : 0 < m) :
    ∃ n, a n = m := by
  by_contra! hh
  obtain ⟨N,hN⟩ := eventually_large ha m
  obtain ⟨p,hp,hgt⟩ := large_prime a N (max 2 m)
  have hp2 : 2 < p := by omega
  have hpm : m < p := by omega
  have hpow : p ≤ p^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left p (show 1 ≤ p by omega)
  have hodd : Odd p := hp.odd_of_ne_two (ne_of_gt hp2)
  have hsq : 0 < p^2 := Nat.pow_pos_iff.mpr (Or.inl hp.pos)
  obtain ⟨j,hj⟩ := odd_occurs ha hsq hodd.pow
  have hlate : N ≤ j := by
    apply late_index (a := a)
    rw [hj]
    omega
  have hnp : ¬ (a j).Prime := by rw [hj, pow_two]; exact Nat.not_prime_mul hp.ne_one hp.ne_one
  have hcop : Nat.Coprime (a j) m := by
    rw [hj]
    exact (prime_coprime_of_lt hp hm hpm).pow_left 2
  exact (incompatible_with_missing ha hm hh hnp (hN (j+1) (by omega))) hcop

theorem result : (∃ a, IsA375563 a) ∧
    ∀ a, IsA375563 a → Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  refine ⟨⟨canonical, canonical_spec⟩, fun a ha => ⟨sequence_injective ha, ?_⟩⟩
  ext m
  exact ⟨fun ⟨n, hn⟩ => hn ▸ value_pos ha n, fun hm => all_occurs ha hm⟩

end A375563

theorem OMA.solution : type_of% @OMA.S_oeis_a375563.main := A375563.result
