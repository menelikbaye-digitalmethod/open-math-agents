import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1
import Mathlib

open Finset

namespace OMA.Step1052Lost

/-- Each element of `S` is large compared with the size of `S` (from the abundancy window). -/
theorem cap_bound {S : Finset ℕ} (size : ∀z∈S, 128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097) :
    ∀ z ∈ S, 6299+2101*S.card≤4*z := by
  have each (z : ℕ) (m : z∈S) : 1≤((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) := by
    have h : (S.card:ℚ)+3≤z := by exact_mod_cast (size z m).2
    rw [le_div_iff₀ (by linarith)]; linarith [Nat.cast_nonneg (α:=ℚ) S.card]
  intro z m
  have h : (S.card:ℚ)+3≤z := by exact_mod_cast (size z m).2
  have l:=Finset.prod_le_prod_of_subset_of_one_le (f:=fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))
    (Finset.singleton_subset_iff.mpr m) (fun w mw => (by norm_num : (0:ℚ)≤1).trans
      (each w (by simpa using (show w=z from Finset.mem_singleton.mp mw) ▸ m)))
    (fun w mw _ => each w mw)
  rw [Finset.prod_singleton] at l
  have hi:=l.trans adm
  rw [div_le_iff₀ (by linarith)] at hi
  exact_mod_cast (show (6299:ℚ)+2101*(S.card:ℚ)≤4*z by linarith)

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (dy : padicValNat 2 n%128=64) (anc : 274177∈S ∨ 137089∈S)
    (a : ℕ) (ha : a = padicValNat 2 n)
    (G : Finset ℕ) (hG : G = a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1))
    (M : ℕ) (hM : M = ∏p∈a.primeFactors \ G,p^a.factorization p)
    (D : Finset ℕ) (hD : D = (a.primeFactors \ G).filter (fun q=>q∣2^a+1 ∧ ¬q∣2^M+1)) :
    M/Nat.gcd M (2^M+1) = (a/Nat.gcd a (2^a+1)) * ∏q∈D,q^a.factorization q ∧
    D.card≤516 ∧ ∀q∈D,q∈S ∧ q%3=1 ∧ 2556673≤q ∧
      ∃p∈G, p∈S ∧ 3329≤p ∧ 768*p∣q-1 := by
  have da : a % 128 = 64 := ha ▸ dy
  have apos : 0 < a := by omega
  have aeq : a = 2^6 * (2*(a/128)+1) := by omega
  have hodd : Odd (2^a+1) := (even_two.pow_of_ne_zero apos.ne').add_odd odd_one
  have podd : ∀ p, p ∣ 2^a+1 → Odd p := fun p hp => hodd.of_dvd_nat hp
  have pne2 : ∀ p, p ∣ 2^a+1 → p ≠ 2 := by
    intro p hp h
    subst h
    exact (Nat.not_even_iff_odd.mpr (podd 2 hp)) even_two
  have memG : ∀ p, p ∈ G ↔ p ∈ a.primeFactors ∧ (p%3=2 ∧ p∣2^a+1) := fun p => by
    rw [hG, mem_filter]
  have memD : ∀ q, q ∈ D ↔ (q ∈ a.primeFactors ∧ q ∉ G) ∧ (q∣2^a+1 ∧ ¬q∣2^M+1) := fun q => by
    rw [hD, mem_filter, mem_sdiff]
  -- the binary seed divides 2 n
  have seed : 2^a+1 ∣ 2*n := by
    have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hpos : 1 ≤ padicValNat 2 n := by omega
    have two : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, dvd_of_one_le_padicValNat hpos, hn.2.ne'⟩
    have hf : n.factorization 2 = a := by rw [ha, Nat.factorization_def n Nat.prime_two]
    rw [← h]
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two
    simp only [hf] at this
    rwa [add_comm] at this
  -- shared primes are squared in n
  have inS : ∀ p, p.Prime → p ∣ a → p ∣ 2^a+1 → p ∈ S := by
    intro p pp pa pd
    have sq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.square_in_seed
      apos pp (podd p pd) pa pd
    refine (hs p).mpr ⟨pp, pne2 p pd, ?_⟩
    have cop : Nat.Coprime (p^2) 2 := Nat.Coprime.pow_left 2 ((Nat.coprime_primes pp Nat.prime_two).mpr (pne2 p pd))
    exact cop.dvd_of_dvd_mul_left (sq.trans seed)
  -- the deleted product
  obtain ⟨g, hg⟩ : ∃ g, g = ∏ p ∈ G, p ^ a.factorization p := ⟨_, rfl⟩
  have hsub : G ⊆ a.primeFactors := by rw [hG]; exact filter_subset _ _
  have hMg : M * g = a := by
    rw [hM, hg]
    exact (prod_sdiff hsub).trans (Nat.prod_primeFactors_pow_factorization apos.ne').symm
  have godd : Odd g := by
    rw [hg]
    exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun r hr => (podd r ((memG r).mp hr).2.2).pow)
  have g2 : ¬ 2 ∣ g := by
    rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := godd
    omega
  have Mpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, zero_mul] at hMg; omega
    · exact h
  have gpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, mul_zero] at hMg; omega
    · exact h
  -- a prime dividing g lies in G
  have dvd_g : ∀ r, r.Prime → r ∣ g → r ∈ G := by
    intro r hr hrg
    rw [hg] at hrg
    obtain ⟨p, hpG, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p => p^a.factorization p)).mp hrg
    have pp := Nat.prime_of_mem_primeFactors ((memG p).mp hpG).1
    have heq := (Nat.prime_dvd_prime_iff_eq hr pp).mp (hr.dvd_of_dvd_pow hdiv)
    exact heq ▸ hpG
  have F1 : 2^M+1 ∣ 2^a+1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.odd_mult (c := M) godd
    rwa [hMg] at h
  have F5 : ∀ p, p.Prime → p ∣ 2^a+1 → 256 ∣ p - 1 := by
    intro p pp pd
    have h := seed_prime_dvd_sub_one (p:=p) (t:=6) (u:=2*(a/128)+1) pp (pne2 p pd) (by norm_num)
      (by rw [← aeq]; exact pd)
    norm_num at h
    exact h
  have F6 : ∀ p ∈ G, 3329 ≤ p := by
    intro p hp
    obtain ⟨pa, p3, pd⟩ := (memG p).mp hp
    have pp := Nat.prime_of_mem_primeFactors pa
    have h256 := F5 p pp pd
    by_contra hlt
    push_neg at hlt
    have hp1 := pp.two_le
    have hcases : p = 257 ∨ p = 1025 ∨ p = 1793 ∨ p = 2561 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have h16 : a = 16 * (a / 16) := by omega
      have hm : (2^a + 1) % 257 = 2 := by
        rw [h16, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      omega
    · norm_num at pp
    · norm_num at pp
    · norm_num at pp
  have F7 : ∀ q ∈ D, q % 3 = 1 := by
    intro q hq
    obtain ⟨⟨qa, qG⟩, qd, _⟩ := (memD q).mp hq
    have h2 : q % 3 ≠ 2 := fun h => qG ((memG q).mpr ⟨qa, h, qd⟩)
    have h0 : q % 3 ≠ 0 := by
      intro h
      have q3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      have h3 : 3 ∣ 2^a+1 := q3.trans qd
      have hev : (2^a+1) % 3 = 2 := by
        have h2a : a = 2 * (a/2) := by omega
        rw [h2a, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      omega
    omega
  have F4 : ∀ q ∈ D, ∃ p ∈ G, p ∣ q - 1 := by
    intro q hq
    obtain ⟨⟨qa, _⟩, qd, qM⟩ := (memD q).mp hq
    have qp := Nat.prime_of_mem_primeFactors qa
    by_contra hno
    push_neg at hno
    have hc : g.Coprime (q-1) := by
      by_contra bad
      obtain ⟨r, hr, hrg, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      exact hno r (dvd_g r hr hrg) hrq
    have qd' : q ∣ 2^(M*g)+1 := by rw [hMg]; exact qd
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.descend_seed
      (u := M) qp (pne2 q qd) godd hc qd'
    exact qM h
  have F8 : ∀ q ∈ D, q∈S ∧ q%3=1 ∧ 2556673≤q ∧ ∃p∈G, p∈S ∧ 3329≤p ∧ 768*p∣q-1 := by
    intro q hq
    obtain ⟨⟨qa, _⟩, qd, _⟩ := (memD q).mp hq
    have qp := Nat.prime_of_mem_primeFactors qa
    have qS := inS q qp (Nat.dvd_of_mem_primeFactors qa) qd
    have q3 := F7 q hq
    obtain ⟨p, hpG, hpq⟩ := F4 q hq
    obtain ⟨pa, _, pd⟩ := (memG p).mp hpG
    have pp := Nat.prime_of_mem_primeFactors pa
    have pS := inS p pp (Nat.dvd_of_mem_primeFactors pa) pd
    have pbig := F6 p hpG
    have h256 := F5 q qp qd
    have h3 : 3 ∣ q - 1 := by omega
    have h768 : 768 ∣ q - 1 := by
      have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 256 3) h256 h3
      simpa using this
    have hcop2 : Nat.Coprime 768 p := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd pp]
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have hdiv : 768 * p ∣ q - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 h768 hpq
    have qge : 2556673 ≤ q := by
      have hpos : 0 < q - 1 := by have := qp.two_le; omega
      have := Nat.le_of_dvd hpos hdiv
      omega
    exact ⟨qS, q3, qge, p, hpG, pS, pbig, hdiv⟩
  -- the cardinality bound
  have Dsub : D ⊆ S := fun q hq => (F8 q hq).1
  have cap := cap_bound size adm
  have F9 : D.card ≤ 516 := by
    rcases anc with m | m
    · have hs518 := cap _ m
      by_cases hDe : D = ∅
      · simp [hDe]
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
        obtain ⟨_, _, _, p, hpG, pS, _, _⟩ := F8 q hq
        have M64 : M = 64 * (2*(M/128)+1) := by
          have h64 : 64 ∣ M := by
            have hc : Nat.Coprime 64 g := by
              have h2g : Nat.Coprime 2 g := (Nat.prime_two.coprime_iff_not_dvd).mpr g2
              simpa using h2g.pow_left 6
            exact hc.dvd_of_dvd_mul_right (by rw [hMg]; omega)
          have h128 : ¬ 128 ∣ M := by
            intro h
            have h' := Dvd.dvd.mul_right h g
            rw [hMg] at h'
            omega
          omega
        have h274 : 274177 ∉ D := by
          intro h
          obtain ⟨_, _, hM'⟩ := (memD 274177).mp h
          apply hM'
          have h1 : 274177 ∣ 2^64+1 := by norm_num
          have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.odd_mult (c := 64)
            (m := 2*(M/128)+1) ⟨M/128, rfl⟩
          rw [← M64] at h2
          exact h1.trans h2
        have hpD : p ∉ D := fun h => ((memD p).mp h).1.2 hpG
        have hp274 : p ≠ 274177 := by
          intro h
          have h3 := ((memG p).mp hpG).2.1
          rw [h] at h3
          norm_num at h3
        have hsub2 : D ⊆ (S.erase 274177).erase p := by
          intro x hx
          rw [mem_erase, mem_erase]
          refine ⟨?_, ?_, Dsub hx⟩
          · intro h; exact hpD (h ▸ hx)
          · intro h; exact h274 (h ▸ hx)
        have hpmem : p ∈ S.erase 274177 := mem_erase.mpr ⟨hp274, pS⟩
        have c1 := card_le_card hsub2
        rw [card_erase_of_mem hpmem, card_erase_of_mem m] at c1
        omega
    · have hs258 := cap _ m
      have := card_le_card Dsub
      omega
  -- the cancellation identity
  have hT : ∀ p, p ∈ a.primeFactors \ G → ¬ p ∣ g := by
    intro p hp hpg
    obtain ⟨pa, pG⟩ := mem_sdiff.mp hp
    exact pG (dvd_g p (Nat.prime_of_mem_primeFactors pa) hpg)
  obtain ⟨PE, hPE⟩ : ∃ x, x = ∏ p ∈ (a.primeFactors \ G).filter (fun p => p ∣ 2^M+1),
      p ^ a.factorization p := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ x, x = ∏ p ∈ (a.primeFactors \ G).filter (fun p => ¬ p ∣ 2^M+1),
      p ^ a.factorization p := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ x, x = ∏ p ∈ a.primeFactors \ a.primeFactors.filter (fun p => p ∣ 2^a+1),
      p ^ a.factorization p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ x, x = ∏ q ∈ D, q ^ a.factorization q := ⟨_, rfl⟩
  have hK : PK = a / Nat.gcd a (2^a+1) := by
    rw [hPK]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.unmarked_quotient apos
  have split1 : PE * PN = M := by
    rw [hPE, hPN, prod_filter_mul_prod_filter_not, hM]
  have setK : ((a.primeFactors \ G).filter (fun p => ¬ p ∣ 2^M+1)).filter (fun p => ¬ p ∣ 2^a+1) =
      a.primeFactors \ a.primeFactors.filter (fun p => p ∣ 2^a+1) := by
    ext p
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨pa, _⟩, _⟩, pd⟩
      exact ⟨pa, fun h => pd h.2⟩
    · rintro ⟨pa, pn⟩
      have pd : ¬ p ∣ 2^a+1 := fun h => pn ⟨pa, h⟩
      exact ⟨⟨⟨pa, fun hpG => pd ((memG p).mp hpG).2.2⟩, fun h => pd (h.trans F1)⟩, pd⟩
  have setD : ((a.primeFactors \ G).filter (fun p => ¬ p ∣ 2^M+1)).filter (fun p => p ∣ 2^a+1) = D := by
    ext p
    rw [memD]
    simp only [mem_filter, mem_sdiff]
    tauto
  have split2 : PD * PK = PN := by
    rw [hPD, hPK, hPN, ← setK, ← setD, prod_filter_mul_prod_filter_not]
  have hcop : PN.Coprime (2^M+1) := by
    rw [hPN]
    by_contra bad
    obtain ⟨r, hr, hrK, hrN⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨s, hsT, hd⟩ := (hr.prime.dvd_finsetProd_iff (fun p => p ^ a.factorization p)).mp hrK
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hsT
    have hsp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hs1).1
    have heq := (Nat.prime_dvd_prime_iff_eq hr hsp).mp (hr.dvd_of_dvd_pow hd)
    exact hs2 (heq ▸ hrN)
  have hEdvd : PE ∣ 2^M+1 := by
    have hN : 2^M+1 ≠ 0 := by positivity
    have hsubE : (a.primeFactors \ G).filter (fun p => p ∣ 2^M+1) ⊆ (2^M+1).primeFactors :=
      fun p h => (Nat.mem_primeFactors_of_ne_zero hN).mpr
        ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    rw [hPE]
    calc
      (∏ p ∈ (a.primeFactors \ G).filter (fun p => p ∣ 2^M+1), p ^ a.factorization p) ∣
          ∏ p ∈ (a.primeFactors \ G).filter (fun p => p ∣ 2^M+1), p ^ (2^M+1).factorization p := by
        apply prod_dvd_prod_of_dvd
        intro p h
        obtain ⟨hpT, hpd⟩ := mem_filter.mp h
        have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hpT).1
        have ho : Odd p := ((even_two.pow_of_ne_zero Mpos.ne').add_odd odd_one).of_dvd_nat hpd
        have hlt := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.lift_full_power
          hp ho hpd
        have hfac : a.factorization p = M.factorization p := by
          rw [← hMg, Nat.factorization_mul Mpos.ne' gpos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (hT p hpT), add_zero]
        exact pow_dvd_pow p (by rw [hfac]; exact hlt.le)
      _ ∣ ∏ p ∈ (2^M+1).primeFactors, p ^ (2^M+1).factorization p :=
        prod_dvd_prod_of_subset _ _ _ hsubE
      _ = 2^M+1 := (Nat.prod_primeFactors_pow_factorization hN).symm
  have hEpos : 0 < PE := by
    rw [hPE]
    exact prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hp).1).1).pos _
  have hgcd : Nat.gcd M (2^M+1) = PE := by
    calc Nat.gcd M (2^M+1) = Nat.gcd (PE * PN) (2^M+1) := by rw [split1]
      _ = Nat.gcd (PN * PE) (2^M+1) := by rw [Nat.mul_comm PE PN]
      _ = Nat.gcd PE (2^M+1) := hcop.gcd_mul_left_cancel PE
      _ = PE := Nat.gcd_eq_left hEdvd
  have F0 : M/Nat.gcd M (2^M+1) = (a/Nat.gcd a (2^a+1)) * ∏q∈D,q^a.factorization q := by
    calc M/Nat.gcd M (2^M+1) = M / PE := by rw [hgcd]
      _ = (PE * PN) / PE := by rw [split1]
      _ = PN := Nat.mul_div_cancel_left PN hEpos
      _ = PD * PK := split2.symm
      _ = PK * PD := Nat.mul_comm PD PK
      _ = (a/Nat.gcd a (2^a+1)) * ∏q∈D,q^a.factorization q := by rw [hK, hPD]
  exact ⟨F0, F9, F8⟩

end OMA.Step1052Lost

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro n hn S hs size adm dy anc
  exact OMA.Step1052Lost.core n hn S hs size adm dy anc _ rfl _ rfl _ rfl _ rfl
