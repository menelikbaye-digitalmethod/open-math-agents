import OMAStatements.S_mo_495340

namespace OMA.P_mo_495340


theorem quotients (p : ℕ) [hp : Fact p.Prime] : ∀ (n : ℕ) (P : Type) [Group P] [Finite P],
    Nat.card P = p ^ n → ∀ k ≤ n, ∃ N : Subgroup P, N.Normal ∧ Nat.card (P ⧸ N) = p ^ k := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hP k hk
    refine ⟨⊤, inferInstance, ?_⟩
    have : k = 0 := by omega
    subst this
    rw [pow_zero]
    show (⊤ : Subgroup P).index = 1
    exact Subgroup.index_top
  | succ n ih =>
    intro P _ _ hP k hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · -- quotient by a central subgroup of order `p`
      have hpg : IsPGroup p P := IsPGroup.of_card hP
      haveI : Nontrivial P := by
        rw [← Finite.one_lt_card_iff_nontrivial, hP]
        exact Nat.one_lt_pow (by omega) hp.out.one_lt
      haveI : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
      have hZp : IsPGroup p (Subgroup.center P) := hpg.to_subgroup _
      obtain ⟨m, hm⟩ := hZp.exists_card_eq
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hm
        have := Finite.one_lt_card_iff_nontrivial.2 (inferInstance : Nontrivial (Subgroup.center P))
        omega
      have hdvd : p ∣ Nat.card (Subgroup.center P) := by
        rw [hm]; exact dvd_pow_self p hm0
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p hdvd
      set N0 : Subgroup P := Subgroup.zpowers (z : P) with hN0
      have hzc : ∀ g : P, g * (z : P) = (z : P) * g := fun g =>
        ((Subgroup.mem_center_iff.1 z.2) g)
      haveI hN0n : N0.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hc : Commute g ((z : P) ^ j) := (Commute.zpow_right (hzc g) j)
        rw [hc.eq, mul_inv_cancel_right]
        exact Subgroup.zpow_mem_zpowers _ _
      have hcardN0 : Nat.card N0 = p := by
        rw [hN0, Nat.card_zpowers, Subgroup.orderOf_coe, hz]
      have hcardQ : Nat.card (P ⧸ N0) = p ^ n := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N0
        rw [hP, hcardN0, pow_succ] at h
        exact (Nat.eq_of_mul_eq_mul_right hp.out.pos h).symm
      obtain ⟨N', hN'n, hN'⟩ := ih (P ⧸ N0) hcardQ k (by omega)
      set N : Subgroup P := N'.comap (QuotientGroup.mk' N0) with hNdef
      have hNn : N.Normal := Subgroup.Normal.comap hN'n _
      have hle : N0 ≤ N := by
        intro x hx
        rw [hNdef, Subgroup.mem_comap, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff x).2 hx]
        exact N'.one_mem
      refine ⟨N, hNn, ?_⟩
      have hmap : N.map (QuotientGroup.mk' N0) = N' :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N0) N'
      have e := QuotientGroup.quotientQuotientEquivQuotient N0 N hle
      rw [← Nat.card_congr e.toEquiv, ← hN']
      congr 2
    · have : k = n + 1 := by omega
      subst this
      refine ⟨⊥, inferInstance, ?_⟩
      rw [← hP]
      exact Nat.card_congr (QuotientGroup.quotientBot).toEquiv

end OMA.P_mo_495340

open OMA.P_mo_495340

theorem OMA.solution : type_of% @OMA.S_mo_495340.main := by
  intro p n hp P _ _ hP hexp hgen k hk2 hkn
  obtain ⟨N, hNn, hN⟩ := quotients p n P hP k hkn
  refine ⟨N, hNn, hN, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_pow, hexp x, map_one]
  · obtain ⟨a, b, hab⟩ := hgen
    refine ⟨QuotientGroup.mk' N a, QuotientGroup.mk' N b, ?_⟩
    have := MonoidHom.map_closure (QuotientGroup.mk' N) ({a, b} : Set P)
    rw [hab, Set.image_pair, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
      at this
    exact this.symm
  · intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P ⧸ N)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
    have h1 : (QuotientGroup.mk' N x) ^ p = 1 := by rw [← map_pow, hexp x, map_one]
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg, hN] at h2
    have h3 := Nat.le_of_dvd hp.out.pos h2
    have h4 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk2
    have h5 : p < p ^ 2 := by
      have := hp.out.one_lt
      nlinarith
    omega

