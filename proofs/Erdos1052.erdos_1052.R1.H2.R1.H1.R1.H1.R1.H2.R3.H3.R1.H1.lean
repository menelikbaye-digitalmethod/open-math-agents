import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 R1.H2.R1.H1.R1.H1.R1.H2.R3.H3.R1, step H1: if 3^19 is the only square in the odd part of a
unitary perfect n, then n has at least seventeen odd primes besides 3.

Proof idea.
* kernel_balance_one (ancestor R1.H2.R1.H1.R1) gives (2^a+1)(1+3^19) prod (p+1) = 2^(a+1) 3^19 prod p
  over the odd primes p != 3 of n.
* A prime outside 2, 3 dividing the left side lies in the set: 2851 and 101917 divide 3^19+1, then
  23, 31 | 2852, 131, 389 | 101918, 11 | 132, 5, 13 | 390, 7 | 14. Removing them leaves
  (2^a+1) * 2^23 * prod (q+1) = 2^(a+1) * 3^14 * prod q, so a >= 22, and none of the ten divides a further q+1.
* prod (q+1)/q lies in [U 2^22/(2^22+1), U), U = 4782969/4194304. The branch and bound chk (sound by
  induction on fuel, run by decide +kernel, about 3000 nodes) rules out every rest of at most six primes.
-/

namespace E15Core319

/-- Primes of the forced block for the core 3^13 (each is already used once). -/
def FP : List ℕ := [5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917]

/-- Small primes used to discard composite candidates. -/
def SM : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap necessary condition for a residual prime. -/
def coarse (q : ℕ) : Bool :=
  decide (5 ≤ q) && (q % 2 == 1) && (q % 3 != 0) &&
    FP.all (fun r => (q != r) && ((q + 1) % r != 0)) &&
    SM.all (fun r => (q % r != 0) || (q == r))

theorem coarse_five {q : ℕ} (h : coarse q = true) : 5 ≤ q := by
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- Lower end of the window: 4782969 * 2^22 / (4194304 * (2^22 + 1)). -/
def Ln : ℕ := 4782969 * 2^22
def Ld : ℕ := 4194304 * (2^22 + 1)

/-- At a leaf: no a >= 22 solves 2^a * (9565938*D - 8388608*N) = 8388608*N. -/
def leafOk (N D : ℕ) : Bool :=
  !(decide (0 < 9565938 * D - 8388608 * N) && (8388608 * N % (9565938 * D - 8388608 * N) == 0) &&
    (8388608 * N / (9565938 * D - 8388608 * N) == 2 ^ (Nat.log 2 (8388608 * N / (9565938 * D - 8388608 * N)))) &&
    decide (22 ≤ Nat.log 2 (8388608 * N / (9565938 * D - 8388608 * N))))

/-- Branch and bound over the smallest remaining element m. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, k, N, D =>
    if 4782969 * D ≤ 4194304 * N then true else
    match k with
    | 0 => if Ln * D ≤ Ld * N then leafOk N D else true
    | k + 1 =>
      let m' := if k = 0 then max m (4194304 * N / (4782969 * D - 4194304 * N) + 1) else m
      if N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1) then true
      else (if coarse m' then chk fuel (m' + 1) k (N * (m' + 1)) (D * m') else true) &&
        chk fuel (m' + 1) (k + 1) N D

/-- The exact balance for the stripped residual. -/
def Bal (a N D : ℕ) : Prop := 22 ≤ a ∧ (2^a + 1) * 8388608 * N = 2^(a+1) * 4782969 * D

theorem bal_upper {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : 4194304 * N < 4782969 * D := by
  obtain ⟨_, E⟩ := h
  by_contra hc
  have hc' : 9565938 * D ≤ 8388608 * N := by omega
  have h1 : 2^a * (9565938 * D) ≤ 2^a * (8388608 * N) := Nat.mul_le_mul_left _ hc'
  have h2 : (2^a + 1) * 8388608 * N = 2^a * (8388608 * N) + 8388608 * N := by ring
  have h3 : 2^(a+1) * 4782969 * D = 2^a * (9565938 * D) := by rw [pow_succ]; ring
  omega

theorem bal_lower {a N D : ℕ} (h : Bal a N D) : Ln * D ≤ Ld * N := by
  obtain ⟨ha, E⟩ := h
  have hY : 2^22 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  have hx : 0 < 2^a := by positivity
  rw [pow_succ] at E
  -- 4782969 * 2^a * D = 4194304 * (2^a + 1) * N
  have E2 : 4782969 * 2^a * D = 4194304 * (2^a + 1) * N := by nlinarith
  unfold Ln Ld
  have key : (4782969 * 2^22 * D) * 2^a ≤ (4194304 * (2^22 + 1) * N) * 2^a := by
    calc (4782969 * 2^22 * D) * 2^a = 2^22 * (4782969 * 2^a * D) := by ring
      _ = 2^22 * (4194304 * (2^a + 1) * N) := by rw [E2]
      _ = 4194304 * N * (2^22 * 2^a + 2^22) := by ring
      _ ≤ 4194304 * N * (2^22 * 2^a + 2^a) := by
          apply Nat.mul_le_mul_left; omega
      _ = (4194304 * (2^22 + 1) * N) * 2^a := by ring
  exact Nat.le_of_mul_le_mul_right key hx

theorem leaf_false {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : leafOk N D = false := by
  obtain ⟨ha, E⟩ := h
  rw [pow_succ] at E
  have h1 : 2^a * (9565938 * D) = 2^a * (8388608 * N) + 8388608 * N := by nlinarith
  have key : 2^a * (9565938 * D - 8388608 * N) = 8388608 * N := by
    rw [Nat.mul_sub, h1, Nat.add_sub_cancel_left]
  have hd : 0 < 9565938 * D - 8388608 * N := by
    rcases Nat.eq_zero_or_pos (9565938 * D - 8388608 * N) with h0 | h0
    · rw [h0, mul_zero] at key; omega
    · exact h0
  have hmod : 8388608 * N % (9565938 * D - 8388608 * N) = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ key)
  have hdiv : 8388608 * N / (9565938 * D - 8388608 * N) = 2^a :=
    Nat.div_eq_of_eq_mul_left hd key.symm
  have hlog : Nat.log 2 (2^a) = a := Nat.log_pow (by norm_num) a
  simp only [leafOk, hdiv, hlog, hmod, hd, ha, decide_true, beq_self_eq_true, Bool.and_self,
    Bool.not_true]

theorem prod_succ_ge (P : Finset ℕ) : ∏ q ∈ P, q ≤ ∏ q ∈ P, (q + 1) :=
  Finset.prod_le_prod' (fun q _ => Nat.le_succ q)

theorem prod_crude (P : Finset ℕ) (m : ℕ) (hm : ∀ q ∈ P, m ≤ q) :
    (∏ q ∈ P, (q + 1)) * m ^ P.card ≤ (m + 1) ^ P.card * ∏ q ∈ P, q := by
  have h : ∏ q ∈ P, ((q + 1) * m) ≤ ∏ q ∈ P, ((m + 1) * q) := by
    apply Finset.prod_le_prod'
    intro q hq
    have := hm q hq
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h
  exact h

theorem chk_sound : ∀ fuel m k N D, chk fuel m k N D = true → 0 < N →
    ∀ P : Finset ℕ, P.card = k → (∀ q ∈ P, coarse q = true ∧ m ≤ q) →
    ∀ a, Bal a (N * ∏ q ∈ P, (q + 1)) (D * ∏ q ∈ P, q) → False := by
  intro fuel
  induction fuel with
  | zero => intro m k N D h; simp [chk] at h
  | succ fuel ih =>
    intro m k N D h hN P hk hP a hb
    have hPpos : 0 < ∏ q ∈ P, q :=
      Finset.prod_pos (fun q hq => by have := coarse_five (hP q hq).1; omega)
    have hNP : 0 < N * ∏ q ∈ P, (q + 1) :=
      Nat.mul_pos hN (Finset.prod_pos (fun q _ => Nat.succ_pos q))
    have hup := bal_upper hb hNP
    have hlo := bal_lower hb
    have hge := prod_succ_ge P
    by_cases hU : 4782969 * D ≤ 4194304 * N
    · -- the product is already too large
      have : 4782969 * (D * ∏ q ∈ P, q) ≤ 4194304 * (N * ∏ q ∈ P, (q + 1)) := by
        calc 4782969 * (D * ∏ q ∈ P, q) = (4782969 * D) * ∏ q ∈ P, q := by ring
          _ ≤ (4194304 * N) * ∏ q ∈ P, q := Nat.mul_le_mul_right _ hU
          _ ≤ (4194304 * N) * ∏ q ∈ P, (q + 1) := Nat.mul_le_mul_left _ hge
          _ = 4194304 * (N * ∏ q ∈ P, (q + 1)) := by ring
      omega
    simp only [chk, hU, if_false] at h
    rcases k with _ | k
    · -- leaf
      rw [Finset.card_eq_zero] at hk
      subst hk
      simp only [Finset.prod_empty, mul_one] at hb hlo
      simp only [hlo, if_true] at h
      have hN' : 0 < N := hN
      rw [leaf_false hb hN'] at h
      exact Bool.false_ne_true h
    · -- the jump for a single remaining element
      set m' := (if k = 0 then max m (4194304 * N / (4782969 * D - 4194304 * N) + 1) else m) with hm'
      have hPm' : ∀ q ∈ P, m' ≤ q := by
        intro q hq
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk
          have hxq : q = x := Finset.mem_singleton.mp hq
          subst hxq
          simp only [Finset.prod_singleton] at hup
          simp only [hm', if_pos rfl]
          refine max_le (hP q hq).2 ?_
          have hlt : 4194304 * N < q * (4782969 * D - 4194304 * N) := by
            have h1 : 4194304 * N * q + 4194304 * N < 4782969 * D * q := by
              have e : 4194304 * (N * (q + 1)) = 4194304 * N * q + 4194304 * N := by ring
              have e' : 4782969 * (D * q) = 4782969 * D * q := by ring
              omega
            rw [Nat.mul_sub]
            have e1 : q * (4782969 * D) = 4782969 * D * q := by ring
            have e2 : q * (4194304 * N) = 4194304 * N * q := by ring
            omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4782969 * D - 4194304 * N)).mpr hlt
          omega
        · simp only [hm', hk0, if_false]
          exact (hP q hq).2
      by_cases hC : N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1)
      · have hcr := prod_crude P m' hPm'
        rw [hk] at hcr
        have h1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) ≤
            Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) := Nat.mul_le_mul_right _ hlo
        have h2 : Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) ≤
            Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := by
          calc Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1)
              = Ld * N * ((∏ q ∈ P, (q + 1)) * m' ^ (k + 1)) := by ring
            _ ≤ Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := Nat.mul_le_mul_left _ hcr
        have h3 : (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q <
            (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := Nat.mul_lt_mul_of_pos_right hC hPpos
        have e1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) = (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := by ring
        have e2 : Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) =
            (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q := by ring
        omega
      simp only [← hm', hC, if_false, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      by_cases hmem : m' ∈ P
      · have hc : coarse m' = true := (hP m' hmem).1
        simp only [hc, if_true] at hA
        refine ih (m' + 1) k (N * (m' + 1)) (D * m') hA (by positivity) (P.erase m')
          (by rw [Finset.card_erase_of_mem hmem, hk]; rfl) ?_ a ?_
        · intro q hq
          obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
          exact ⟨(hP q hqP).1, by have := hPm' q hqP; omega⟩
        · have e1 := Finset.mul_prod_erase P (fun q => q + 1) hmem
          have e2 := Finset.mul_prod_erase P (fun q => q) hmem
          have r1 : N * (m' + 1) * ∏ q ∈ P.erase m', (q + 1) = N * ∏ q ∈ P, (q + 1) := by
            rw [← e1]; ring
          have r2 : D * m' * ∏ q ∈ P.erase m', q = D * ∏ q ∈ P, q := by
            rw [← e2]; ring
          rw [r1, r2]; exact hb
      · exact ih (m' + 1) (k + 1) N D hB hN P hk
          (fun q hq => ⟨(hP q hq).1, by
            have := hPm' q hq
            have : q ≠ m' := fun e => hmem (e ▸ hq)
            omega⟩) a hb

theorem chk_all : ∀ k ≤ 6, chk 20000 1 k 1 1 = true := by
  decide +kernel

end E15Core319

namespace E15Core319

theorem coarse_of {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (hF : ∀ r ∈ FP, q ≠ r ∧ ¬ r ∣ q + 1) : coarse q = true := by
  have hsm : ∀ r ∈ SM, ((q % r != 0) || (q == r)) = true := by
    intro r hr
    have hr1 : r ≠ 1 := by
      simp only [SM, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    by_cases h : q % r = 0
    · have := (hq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h)).resolve_left hr1
      simp [this]
    · simp [h]
  have hfp : ∀ r ∈ FP, ((q != r) && ((q + 1) % r != 0)) = true := by
    intro r hr
    obtain ⟨hne, hnd⟩ := hF r hr
    have : (q + 1) % r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hne, this]
  have h5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hc
    interval_cases q
    · exact h2 rfl
    · exact h3 rfl
    · norm_num at hq
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
      exact absurd this.symm h2
    · exact h
  have h3' : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h3 this.symm
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨h5, ?_⟩, ?_⟩, fun r hr => (Bool.and_eq_true _ _).mp (hfp r hr)⟩, hsm⟩
  · simp [hodd]
  · simp [h3']

end E15Core319

open E15Core319 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R1.H1 := by
  intro n perfect kernel seven hcard
  have nn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2 ≤ n.factorization r := fun g =>
      r3 ((kernel r).mp ⟨p, r2, (p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (p := 3) (n := n) (by omega), nn⟩
  obtain ⟨hps, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect h3
    (by decide) simple
  rw [seven] at E
  set S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hSdef
  set a := n.factorization 2 with ha_def
  have hout : ∀ p ∈ S, p ≠ 3 := by
    intro p hp h
    have := (Finset.mem_filter.mp hp).2
    exact this (by simp [h])
  have mem_of : ∀ r : ℕ, r.Prime → r ∣ (2^a+1)*(1+3^19)*(∏ p ∈ S, (p+1)) →
      ¬ r ∣ 2^(a+1)*3^19 → r ∈ S := by
    intro r hr hr2 hcop
    have hd : r ∣ 2^(a+1)*3^19*(∏ p ∈ S,p) := by
      rw [← E]
      exact hr2
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd hd with h | h
    · exact absurd h hcop
    · obtain ⟨p, hpS, hdp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hps p hpS).1).mp hdp]
  have cop : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ∣ 2^(a+1)*3^19 := by
    intro r hr hr2 hr3 h
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))
  have force_S : ∀ r p : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ S → r ∣ p+1 → r ∈ S :=
    fun r p hr h2 h3 hpS hd => mem_of r hr
      (Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hpS)) _)
      (cop r hr h2 h3)
  have m2851 : 2851 ∈ S := mem_of 2851 (by norm_num)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _) (cop 2851 (by norm_num) (by norm_num) (by norm_num))
  have m101917 : 101917 ∈ S := mem_of 101917 (by norm_num)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _) (cop 101917 (by norm_num) (by norm_num) (by norm_num))
  have m23 : 23 ∈ S := force_S 23 2851 (by norm_num) (by norm_num) (by norm_num) m2851 (by norm_num)
  have m31 : 31 ∈ S := force_S 31 2851 (by norm_num) (by norm_num) (by norm_num) m2851 (by norm_num)
  have m131 : 131 ∈ S := force_S 131 101917 (by norm_num) (by norm_num) (by norm_num) m101917 (by norm_num)
  have m389 : 389 ∈ S := force_S 389 101917 (by norm_num) (by norm_num) (by norm_num) m101917 (by norm_num)
  have m11 : 11 ∈ S := force_S 11 131 (by norm_num) (by norm_num) (by norm_num) m131 (by norm_num)
  have m5 : 5 ∈ S := force_S 5 389 (by norm_num) (by norm_num) (by norm_num) m389 (by norm_num)
  have m13 : 13 ∈ S := force_S 13 389 (by norm_num) (by norm_num) (by norm_num) m389 (by norm_num)
  have m7 : 7 ∈ S := force_S 7 13 (by norm_num) (by norm_num) (by norm_num) m13 (by norm_num)
  have hF : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption
  set P := S \ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) with hPdef
  have hFc : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ).card = 10 := by decide
  have hPc : P.card ≤ 6 := by
    rw [hPdef, Finset.card_sdiff_of_subset hF, hFc]; omega
  have hnat : (2^a+1)*8388608*(∏ q ∈ P,(q+1)) = 2^(a+1)*4782969*(∏ q ∈ P,q) := by
    rw [← Finset.prod_sdiff hF (f := fun p => p+1), ← Finset.prod_sdiff hF (f := fun p => p)] at E
    rw [show (∏ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), (p+1)) = 92672459919914434560 by decide,
      show (∏ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p) = 52839458385951682445 by decide] at E
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12839988387786258834135)
    calc 12839988387786258834135 * ((2^a+1)*8388608*(∏ q ∈ P,(q+1)))
        = (2^a+1)*(1+3^19)*((∏ q ∈ P, (q+1))*92672459919914434560) := by ring
      _ = 2^(a+1)*3^19*((∏ q ∈ P, q)*52839458385951682445) := E
      _ = 12839988387786258834135 * (2^(a+1)*4782969*(∏ q ∈ P,q)) := by ring
  have hPp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q hq
    have hqS := (Finset.mem_sdiff.mp hq).1
    exact ⟨(hps q hqS).1, (hps q hqS).2, hout q hqS⟩
  have ha : 22 ≤ a := by
    have h1 : 2^23 ∣ 2^(a+1)*(4782969*(∏ q ∈ P,q)) := by
      rw [← mul_assoc, ← hnat]
      exact Dvd.intro_left ((2^a+1)*(∏ q ∈ P,(q+1))) (by ring)
    have hcop : Nat.Coprime (2^23) (4782969 * ∏ q ∈ P, q) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right (by norm_num)
      apply Nat.coprime_prod_right_iff.mpr
      intro p hpP
      exact (Nat.coprime_primes Nat.prime_two (hPp p hpP).1).mpr (Ne.symm (hPp p hpP).2.1)
    have h4 := hcop.dvd_of_dvd_mul_right h1
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h4
    omega
  have hnot : ∀ r ∈ FP, ∀ q ∈ P, q ≠ r ∧ ¬ r ∣ q + 1 := by
    intro r hr q hq
    have hrF : r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    have hrP : r ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hrF
    have hrpr : r.Prime := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    have hr2 : r ≠ 2 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hrc : ¬ r ∣ 4782969 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    refine ⟨fun h => hrP (h ▸ hq), fun hd => ?_⟩
    have hd1 : r ∣ (2^a+1)*8388608*(∏ q ∈ P,(q+1)) :=
      Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hq)) _
    rw [hnat] at hd1
    rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd hd1 with h | h
    · rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrpr Nat.prime_two).mp (hrpr.dvd_of_dvd_pow h))
      · exact hrc h
    · obtain ⟨p, hpP, hdp⟩ := ((Nat.prime_iff.mp hrpr).dvd_finsetProd_iff _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hrpr (hPp p hpP).1).mp hdp
      exact hrP (this ▸ hpP)
  have hco : ∀ q ∈ P, coarse q = true ∧ 1 ≤ q := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hPp q hq
    exact ⟨coarse_of hq1 hq2 hq3 (fun r hr => hnot r hr q hq), hq1.one_lt.le⟩
  have hbal : Bal a (1 * ∏ q ∈ P, (q + 1)) (1 * ∏ q ∈ P, q) := by
    refine ⟨ha, ?_⟩
    rw [one_mul, one_mul]
    exact hnat
  exact chk_sound 20000 1 P.card 1 1 (chk_all P.card hPc) one_pos P rfl hco a hbal

