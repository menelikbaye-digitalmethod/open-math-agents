import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-!
Expand an odd prime p into the prime factors of p+1, retaining p as a
label. Each child is smaller than p. Encode all visited labels in an
integer T(n), with a factor of 2 for each terminal two. Its 2-adic
valuation measures the expansion, and its odd valuations count visits.

For a prime Fermat number the first expansion can be performed explicitly.
The remaining input is 2^(2^k-1)+1. For a composite Fermat number the
whole forest is used. Pairwise coprimality of the Fermat numbers allows
us to discard the finitely many sharing a prime with B, leaving only
squarefree composite candidates. Both finiteness questions have fixed integer
budgets A and B, with at most one visit to each odd prime outside B.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1

def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
      let y := 2^(2^k-1 : ℕ)+1
      Nat.Prime x ∧ 2^(T y).factorization 2 ≤ A * x ∧
        ∀ r, Nat.Prime r → r ≠ 2 →
          (T y).factorization r ≤ 1 + B.factorization r}.Finite

def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
      ¬ Nat.Prime x ∧ Squarefree x ∧ 2^(T x).factorization 2 ≤ A * x ∧
        ∀ r, Nat.Prime r → r ≠ 2 →
          (T x).factorization r ≤ 1 + B.factorization r}.Finite

theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1+p)/2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t,ha]
      by_cases hb : b = 0
      · simp [t,hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T,htwo,?_,?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t,hn]
  · intro p hp h
    have hh : (1+p)/2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1+p)/2))
    simp only [t,if_neg hh]
    exact Nat.mul_assoc p 2 _

theorem valuation_test (T : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → T n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (T n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (T n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g,ha]
    by_cases hb : b = 0
    · simp [g,hb]
    simp [g,ha,hb,mul_ne_zero ha hb, Nat.factorization_mul (hnz _ ha) (hnz _ hb),pow_add]
  · intro n hn
    exact if_neg hn

theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1+p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1+n)/2) (by omega)
      omega
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d*(n/d) := he.symm
           _ ≤ f d * f (n/d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

theorem input_dvd (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hs : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) (n : ℕ) :
    n ≠ 0 → n ∣ T n := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro _
    rcases hp.two_le.eq_or_lt with h | h
    · subst p; simp [h2]
    · rw [hs p hp h]; exact dvd_mul_right _ _
  | mul a b ia ib =>
    intro h
    rw [map_mul]
    exact mul_dvd_mul (ia (left_ne_zero_of_mul h)) (ib (right_ne_zero_of_mul h))

theorem exceptional_finite (B : ℕ) (hB : B ≠ 0) :
    {k : ℕ | ¬ (Nat.fermatNumber k).Coprime B}.Finite := by
  have singleton (r : ℕ) (hr : Nat.Prime r) :
      {k : ℕ | r ∣ Nat.fermatNumber k}.Subsingleton := by
    intro k hk l hl
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hk,hl⟩)
      (Nat.coprime_fermatNumber_fermatNumber h)
  apply (B.primeFactors.finite_toSet.biUnion (fun r hr =>
    (singleton r (Nat.mem_primeFactors.mp hr).1).finite)).subset
  intro k hk
  obtain ⟨r,hr,hx,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hk
  exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hB⟩,hx⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H1 := by
  intro hprime hcomp c hc _
  obtain ⟨T, h2, hnz, hstep⟩ := forest_exists
  obtain ⟨f,hf⟩ := valuation_test T hnz 2
  have hf2 : f 2 = 2 := by simp [hf, h2,Nat.prime_two.factorization_self]
  have hfac (p r : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) :
      (T p).factorization r = p.factorization r + (T (1+p)).factorization r := by
    rw [hstep p hp h,Nat.factorization_mul hp.ne_zero (hnz _ (by omega)), Finsupp.add_apply]
  have hfs (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : f p = f (1+p) := by
    rw [hf _ hp.ne_zero,hf _ (by omega),hfac p 2 hp h]
    simp [hp.factorization, show p ≠ 2 by omega]
  let A := 2 * f c
  apply ((exceptional_finite (T c) (hnz c hc.pos.ne')).union ((hprime T h2 hstep A (T c)).union (hcomp T h2 hstep A (T c)))).subset
  intro k hk
  let x : ℕ := 2^(2^k : ℕ)+1
  by_cases hcop : ¬ x.Coprime (T c)
  · exact Or.inl hcop
  apply Or.inr
  have hcop' := not_not.mp hcop
  have hx : x ≠ 0 := by dsimp [x]; positivity
  obtain ⟨ht,hm⟩ := hk
  have ht' : 2^(T x).factorization 2 ≤ A*x := by
    rw [← hf x hx]
    exact ht f hf2 (dominates f hf2 hfs) (fun p hp h => (hfs p hp h).le)
  have hm' (r : ℕ) (hr : Nat.Prime r) (hr2 : r ≠ 2) :
      (T x).factorization r ≤ 1 + (T c).factorization r := by
    obtain ⟨g,hg⟩ := valuation_test T hnz r
    have hg2 : g 2 = 1 := by
      simp [hg,h2,Nat.prime_two.factorization,Ne.symm hr2]
    have hgs (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) :
        g p ≤ (if p = r then 2 else 1) * g (1+p) := by
      rw [hg _ hp.ne_zero,hg _ (by omega),hfac p r hp h,pow_add]
      by_cases he : p = r
      · subst r; simp [hp.factorization_self]
      · simp [hp.factorization,he]
    have hb := hm r g hg2 (fun n h => by rw [hg _ h.ne']; positivity) hgs
    change g x ≤ 2 * g c at hb
    rw [hg x hx,hg c hc.pos.ne', ← pow_succ'] at hb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Nat.add_comm] using hb)
  by_cases hp : Nat.Prime x
  · left
    let y := 2^(2^k-1 : ℕ)+1
    have hy : y ≠ 0 := by dsimp [y]; positivity
    have he : 1+x = 2*y := by
      have he' : 2^k = (2^k-1)+1 := by have := Nat.two_pow_pos k; omega
      change 1+(2^(2^k : ℕ)+1) = 2*(2^(2^k-1 : ℕ)+1)
      conv_lhs => rw [he',pow_succ]
      omega
    have hx3 : 3 ≤ x := by
      have := Nat.two_pow_pos k
      have hh : (2:ℕ)^1 ≤ 2^(2^k : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [x]; omega
    have hd : T y ∣ T x := by
      rw [hstep x hp hx3,he,map_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hv := (Nat.factorization_le_iff_dvd (hnz _ hy) (hnz _ hx)).mpr hd
    exact ⟨hp,(Nat.pow_le_pow_right (by decide) (hv 2)).trans ht',
      fun r hr hr2 => (hv r).trans (hm' r hr hr2)⟩
  · right
    refine ⟨hp, (Nat.squarefree_iff_factorization_le_one hx).mpr ?_, ht', hm'⟩
    intro r
    by_cases hd : r ∣ x
    · by_cases hr : Nat.Prime r
      · have hr2 : r ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hd)
        have hd' : ¬ r ∣ T c := fun h =>
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hd,h⟩ hcop'
        have hv := (Nat.factorization_le_iff_dvd hx (hnz x hx)).mpr (input_dvd T h2 hstep x hx)
        simpa [Nat.factorization_eq_zero_of_not_dvd hd'] using (hv r).trans (hm' r hr hr2)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1
