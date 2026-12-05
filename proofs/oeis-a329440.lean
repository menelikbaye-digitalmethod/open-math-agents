import OMAStatements.S_oeis_a329440

namespace OMA.S_oeis_a329440

def eligible (n m : ℕ) : Prop :=
  0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧
    ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m)

lemma zero_prefix (b r : ℕ) (t : List ℕ) :
    Nat.ofDigits b (List.replicate r 0 ++ t) = b ^ r * Nat.ofDigits b t := by
  simp [Nat.ofDigits_append]

lemma exists_eligible (n : ℕ) (hn : 0 < n) :
    {m | eligible n m}.Nonempty := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let f (k : ℕ) (x : ZMod n) := Nat.ofDigits x (List.replicate k 1)
  obtain ⟨u, v, huv, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i, j, hij, h⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne huv with huv | hvu
    · exact ⟨u, v, huv, heq⟩
    · exact ⟨v, u, hvu, heq.symm⟩
  let k := j - i
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hj : j = i + k := by dsimp [k]; omega
  let l := List.replicate i 0 ++ List.replicate k 1
  have hsmall : ∀ d ∈ l, d ≤ 1 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · simp [(List.mem_replicate.mp hd).2]
    · simp [(List.mem_replicate.mp hd).2]
  have hne : List.replicate k 1 ≠ ([] : List ℕ) := by simpa using hk
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits _ (by decide) _ (fun d hd => lt_of_le_of_lt (hsmall d hd) (by decide))
    intro _
    dsimp [l]
    rw [List.getLast_append_of_right_ne_nil _ _ hne, List.getLast_replicate]
    decide
  refine ⟨Nat.ofDigits 10 l, ?_, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.digits_zero] at hdigits
    exact hne (List.append_eq_nil_iff.mp hdigits.symm).2
  · rwa [hdigits]
  · intro b _
    rw [hdigits, zero_prefix]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hc := congrFun h (b : ZMod n)
    change Nat.ofDigits (b : ZMod n) _ = Nat.ofDigits (b : ZMod n) _ at hc
    rw [← Nat.coe_ofDigits, ← Nat.coe_ofDigits, hj, List.replicate_add,
      Nat.ofDigits_append, List.length_replicate, Nat.cast_add] at hc
    exact (add_eq_left.mp hc.symm)

lemma split_digits (l : List ℕ) (hsmall : ∀ d ∈ l, d ≤ 1)
    (hpos : 0 < Nat.ofDigits 10 l) :
    ∃ t, l = List.replicate (l.idxOf 1) 0 ++ 1 :: t := by
  induction l with
  | nil => simp at hpos
  | cons d l ih =>
    have hd := hsmall d List.mem_cons_self
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · obtain ⟨t, ht⟩ := ih (fun a ha => hsmall a (List.mem_cons_of_mem _ ha))
        (by simpa [Nat.ofDigits_cons] using hpos)
      refine ⟨t, ?_⟩
      rw [List.idxOf_cons_ne _ (by decide), List.replicate_succ, List.cons_append]
      exact congrArg (List.cons 0) ht
    · have : d = 1 := by omega
      subst d
      exact ⟨l, by simp⟩

lemma bound_from_bases {n r : ℕ} {t : List ℕ}
    (hall : ∀ b : ℕ, 2 ≤ b → n ∣ b ^ r * (1 + b * Nat.ofDigits b t)) :
    maxExp n ≤ r := by
  apply Finset.sup_le
  intro p hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  by_contra! hlt
  have hdiv := (Nat.pow_dvd_pow p (show r + 1 ≤ n.factorization p by omega)).trans
    ((Nat.ordProj_dvd n p).trans (hall p hp.two_le))
  rw [pow_succ] at hdiv
  have hunit := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos r)).mp hdiv
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_right p _)).mpr hunit)

lemma remove_zero {n b r v : ℕ} (hn : n ≠ 0) (hr : maxExp n ≤ r)
    (h : n ∣ b ^ (r + 1) * v) : n ∣ b ^ r * v := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hb : p ∣ b
  · by_cases hk : k = 0
    · simp [hk]
    have hpn := (dvd_pow_self p hk).trans hpk
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    have hle : n.factorization p ≤ maxExp n := Finset.le_sup hmem
    have hkr := ((hp.pow_dvd_iff_le_factorization hn).mp hpk).trans (hle.trans hr)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd hb k).trans (pow_dvd_pow b hkr)) _
  · apply ((hp.coprime_iff_not_dvd.mpr hb).pow_left k).dvd_of_dvd_mul_left
    simpa [pow_succ', mul_assoc] using hpk.trans h

end OMA.S_oeis_a329440

open OMA.S_oeis_a329440

theorem OMA.solution : type_of% @OMA.S_oeis_a329440.main := by
  intro n hn
  have hm : eligible n (a n) := Nat.sInf_mem (exists_eligible n hn)
  obtain ⟨hpos, hsmall, hall⟩ := hm
  obtain ⟨t, ht⟩ := split_digits _ hsmall (by rwa [Nat.ofDigits_digits])
  let r := lowestOne (a n)
  change Nat.digits 10 (a n) = List.replicate r 0 ++ 1 :: t at ht
  have hbase (b : ℕ) (hb : 2 ≤ b) : n ∣ b ^ r * (1 + b * Nat.ofDigits b t) := by
    simpa only [ht, zero_prefix, Nat.ofDigits_cons] using hall b hb
  change r = maxExp n
  apply le_antisymm _ (bound_from_bases hbase)
  by_contra! hgt
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hshort : Nat.digits 10 (a n / 10) = List.replicate s 0 ++ 1 :: t := by
    rw [hs, List.replicate_succ, List.cons_append] at ht
    exact (List.cons.inj ((Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne').symm.trans ht)).2
  have hcandidate : eligible n (a n / 10) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.ofDigits_digits 10 (a n / 10), hshort, zero_prefix, Nat.ofDigits_cons]
      positivity
    · intro d hd
      rw [hshort] at hd
      apply hsmall d
      rw [ht, hs, List.replicate_succ, List.cons_append]
      exact List.mem_cons_of_mem _ hd
    · intro b hb
      rw [hshort, zero_prefix, Nat.ofDigits_cons]
      apply remove_zero (by omega : n ≠ 0) (by omega : maxExp n ≤ s)
      simpa only [hs] using hbase b hb
  have hmin : a n ≤ a n / 10 := Nat.sInf_le (s := {m | eligible n m}) hcandidate
  exact (Nat.div_lt_self hpos (by decide : 1 < 10)).not_ge hmin
