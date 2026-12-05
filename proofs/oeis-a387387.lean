import OMAStatements.S_oeis_a387387

open OMA.S_oeis_a387387

namespace OMA.X_oeis_a387387

private theorem omitLarge (S : Finset ℕ) (p : ℕ) (hp : S.card < p) :
    ∃ r : ℕ, r < p ∧ ∀ s ∈ S, s % p ≠ r := by
  have hc : (S.image (· % p)).card < (Finset.range p).card :=
    Finset.card_image_le.trans_lt (by simpa using hp)
  obtain ⟨r, hr, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨r, Finset.mem_range.mp hr, fun s hs he => hmiss (Finset.mem_image.mpr ⟨s, hs, he⟩)⟩

private theorem infinitelyAdmissible :
    {k : ℕ | Admissible (shifts k)}.Infinite := by
  let f (j : ℕ) := 2 ^ (2 * j + 1)
  have hf : StrictMono f := fun a b hab => Nat.pow_lt_pow_right (by decide) (by omega)
  refine (Set.infinite_range_of_injective hf.injective).mono ?_
  rintro _ ⟨j, rfl⟩
  have hs : shifts (f j) = {0, 2 * j + 2} := by
    simp [f, shifts, Nat.size_pow, add_assoc, Finset.pair_comm]
  change Admissible (shifts (f j))
  rw [hs]
  intro p hp
  by_cases h : p = 2
  · subst p
    exact ⟨1, by decide, by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · decide
      · have he := Finset.mem_singleton.mp hs
        omega⟩
  exact omitLarge _ p (Finset.card_le_two.trans_lt (by have := hp.two_le; omega))

private theorem consecutive (H : QualitativePrimeTuples) (D : ℕ) (S : Finset ℕ)
    (hD : S ⊆ Finset.range (D + 1)) (hzero : 0 ∈ S) (hS : Admissible S) :
    ∃ n : ℕ, n.Prime ∧ ∀ d ≤ D, (n + d).Prime ↔ d ∈ S := by
  classical
  let q (d : ℕ) := Nat.nth Nat.Prime (D + 1 + d)
  have hmono : StrictMono q :=
    fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hqp (d) : (q d).Prime := Nat.prime_nth_prime _
  have hqgt (d) : D < q d := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_apply (x := D + 1 + d)
    change D + 1 + d ≤ q d at h
    omega
  let J := ((Finset.range (D + 1)) ×ˢ Finset.range (q D)).filter
    fun i : ℕ × ℕ => i.1 ∉ S ∧ i.2 < q i.1 ∧ i.2 ≠ i.1
  let M := S.card + J.card + q D
  let P := (Finset.range (M + 1)).filter Nat.Prime
  have memP (p : ℕ) : p ∈ P ↔ p ≤ M ∧ p.Prime := by simp [P]
  have hpq (d : ℕ) (hd : d ≤ D) : q d ∈ P :=
    (memP _).mpr ⟨(hmono.monotone hd).trans (by dsimp [M]; omega), hqp d⟩
  have hnonzero : ∀ p ∈ P, p ≠ 0 := fun p hp => ((memP p).mp hp).2.ne_zero
  have hcop : Set.Pairwise (↑P : Set ℕ) (fun p r => Nat.Coprime p r) := by
    intro p hp r hr hne
    exact (Nat.coprime_primes ((memP p).mp hp).2 ((memP r).mp hr).2).mpr hne
  let fill (i : ℕ × ℕ) :=
    Nat.chineseRemainderOfFinset (fun p => if p = q i.1 then i.2 else 0) id P hnonzero hcop
  let T := S ∪ J.image (fun i => (fill i).val)
  have hcard : T.card ≤ S.card + J.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hmod (p : ℕ) (hp : p ∈ P) (i : ℕ × ℕ) :
      (fill i).val ≡ (if p = q i.1 then i.2 else 0) [MOD p] :=
    (fill i).property p hp
  have hT : Admissible T := by
    intro p hp
    by_cases hpM : p ≤ M
    · have hpP := (memP p).mpr ⟨hpM, hp⟩
      by_cases hex : ∃ d ≤ D, d ∉ S ∧ q d = p
      · obtain ⟨d, hd, hds, hq⟩ := hex
        have hdp : d < p := hd.trans_lt (hq ▸ hqgt d)
        have hd0 : d ≠ 0 := fun h => hds (h ▸ hzero)
        refine ⟨d, hdp, fun s hs => ?_⟩
        rcases Finset.mem_union.mp hs with hs | hs
        · have hsp : s < p := by
            have hbound := Finset.mem_range.mp (hD hs)
            have hqD : D < p := hq ▸ hqgt d
            omega
          rw [Nat.mod_eq_of_lt hsp]
          exact fun h => hds (h ▸ hs)
        · obtain ⟨⟨e, a⟩, hei, rfl⟩ := Finset.mem_image.mp hs
          have hconditions := (Finset.mem_filter.mp hei).2
          dsimp at hconditions
          have h := hmod p hpP (e, a)
          by_cases he : p = q e
          · have heq : e = d := hmono.injective (he.symm.trans hq.symm)
            subst e
            have hap : a < p := he ▸ hconditions.2.1
            have h' : (fill (d, a)).val % p = a := by
              simpa only [Nat.ModEq, Prod.fst, Prod.snd, if_pos he, Nat.mod_eq_of_lt hap] using h
            exact h'.trans_ne hconditions.2.2
          · have h' : (fill (e, a)).val % p = 0 := by simpa [Nat.ModEq, he] using h
            exact h'.trans_ne (Ne.symm hd0)
      · obtain ⟨r, hr, homit⟩ := hS p hp
        have hr0 : r ≠ 0 := fun he => homit 0 hzero (by simp [he])
        refine ⟨r, hr, fun s hs => ?_⟩
        rcases Finset.mem_union.mp hs with hs | hs
        · exact homit s hs
        · obtain ⟨⟨e, a⟩, hei, rfl⟩ := Finset.mem_image.mp hs
          have ⟨hemem, heS, _⟩ := Finset.mem_filter.mp hei
          have heD : e ≤ D := by
            simpa [Nat.lt_succ_iff] using (Finset.mem_product.mp hemem).1
          have he : p ≠ q e := fun he => hex ⟨e, heD, heS, he.symm⟩
          have h : (fill (e, a)).val % p = 0 := by
            simpa [Nat.ModEq, he] using hmod p hpP (e, a)
          exact h.trans_ne hr0.symm
    · exact omitLarge T p (hcard.trans_lt (by dsimp [M] at hpM; omega))
  let Tℤ := T.image (fun s : ℕ => (s : ℤ))
  have hTℤ : ∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ Tℤ, ¬ (p : ℤ) ∣ a + h := by
    intro p hp
    obtain ⟨r, hr, homit⟩ := hT p hp
    refine ⟨-(r : ℤ), fun s hs hdvd => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have he : r ≡ t [MOD p] := Int.natCast_modEq_iff.mp
      (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg, add_comm] using hdvd))
    change r % p = t % p at he
    exact homit t ht (he.symm.trans (Nat.mod_eq_of_lt hr))
  obtain ⟨n, hn, hbig⟩ := (H Tℤ hTℤ).exists_gt (q D)
  have hin (d : ℕ) (hd : d ∈ T) : (n + d).Prime := by
    have h := hn (d : ℤ) (Finset.mem_image_of_mem (fun s : ℕ => (s : ℤ)) hd)
    have hx : Prime ((n + d : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact h
    simpa only [Int.natAbs_natCast] using Int.prime_iff_natAbs_prime.mp hx
  have hSpos (d) (hd : d ∈ S) : (n + d).Prime := hin d (Finset.mem_union_left _ hd)
  refine ⟨n, by simpa using hSpos 0 hzero, fun d hd => ⟨?_, hSpos d⟩⟩
  intro hnd
  by_contra hds
  have hqn : q d < n := (hmono.monotone hd).trans_lt hbig
  have hd0 : d < q d := hd.trans_lt (hqgt d)
  have hnDvd : ¬ q d ∣ n + d := by
    intro hdiv
    have := (Nat.dvd_prime_two_le hnd (hqp d).two_le).mp hdiv
    omega
  let a := (q d - n % q d) % q d
  have ha : a < q d := Nat.mod_lt _ (hqp d).pos
  have hna : (n + a) % q d = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
    dsimp [a]
    by_cases h : n % q d = 0
    · simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : q d - n % q d < q d),
        show n % q d + (q d - n % q d) = q d by
          have := Nat.mod_lt n (hqp d).pos
          omega, Nat.mod_self]
  have had : a ≠ d := fun he => hnDvd (Nat.dvd_of_mod_eq_zero (he ▸ hna))
  have haj : (d, a) ∈ J := by
    simp only [J, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, ha.trans_le (hmono.monotone hd)⟩, hds, ha, had⟩
  let b := (fill (d, a)).val
  have hb : b ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, haj, rfl⟩)
  have hbmod : b ≡ a [MOD q d] := by
    simpa using hmod (q d) (hpq d hd) (d, a)
  have hdiv : q d ∣ n + b := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((Nat.ModEq.refl n).add hbmod).trans (by simpa [Nat.ModEq] using hna)
  have := (Nat.dvd_prime_two_le (hin b hb) (hqp d).two_le).mp hdiv
  omega

end OMA.X_oeis_a387387

open OMA.X_oeis_a387387

theorem OMA.solution : type_of% @OMA.S_oeis_a387387.main := by
  classical
  intro H n _
  let k := compositionCode n
  have hk : Admissible (shifts k) := Nat.nth_mem_of_infinite infinitelyAdmissible _
  have hb : shifts k ⊆ Finset.range (k.size + 1) := by
    intro d hd
    simp only [shifts, Finset.mem_insert, Finset.mem_image] at hd
    rcases hd with rfl | rfl | ⟨j, _, rfl⟩ <;> simp
  obtain ⟨p, hp, h⟩ := consecutive H k.size (shifts k) hb (by simp [shifts]) hk
  have hex : ∃ p, ConsecutiveTranslate (compositionCode n) p := ⟨p, hp, h⟩
  rw [a, dif_pos hex]
  exact (Nat.find_spec hex).1.ne_zero
