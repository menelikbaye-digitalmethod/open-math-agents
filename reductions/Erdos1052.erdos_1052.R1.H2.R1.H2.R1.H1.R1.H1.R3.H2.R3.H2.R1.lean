import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

/-! For a fixed odd prime p, consider the successive quotients of
   (2^64)^(p^i) + 1. Distinct quotients below the given exponent have
   disjoint prime support, by lifting the exponent and the absence of p.
   At most 518 quotients can therefore meet the repeated odd primes.
   For all other quotients every prime divisor occurs simply in n and
   is one modulo three. Count the prime and composite quotients separately. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3
  (odd_add_dvd quotient_valuation shared_factors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

/-- Bound the number of prime quotients that occur simply in n. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    ¬ p ∣ 2 ^ padicValNat 2 n + 1 →
    let F := fun i : ℕ => (2 ^ 64 : ℕ) ^ (p ^ i) + 1
    ∀ T : Finset ℕ, (∀ i ∈ T, p ^ (i + 1) ∣ padicValNat 2 n / 64 ∧
      let Q := F (i + 1) / F i
      Q.Prime ∧ Q % 3 = 1 ∧ n.factorization Q = 1) → T.card ≤ D

/-- Bound the number of squarefree composite quotients supported on simple
    prime divisors of n congruent to one modulo three. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    ¬ p ∣ 2 ^ padicValNat 2 n + 1 →
    let F := fun i : ℕ => (2 ^ 64 : ℕ) ^ (p ^ i) + 1
    ∀ T : Finset ℕ, (∀ i ∈ T, p ^ (i + 1) ∣ padicValNat 2 n / 64 ∧
      let Q := F (i + 1) / F i
      1 < Q ∧ ¬ Q.Prime ∧ Squarefree Q ∧
        ∀ r ∈ Q.primeFactors, r % 3 = 1 ∧ n.factorization r = 1) → T.card ≤ D

lemma tower_dvd {p i j : ℕ} (ho : Odd p) (hij : i ≤ j) :
    (2^64 : ℕ)^(p^i)+1 ∣ (2^64 : ℕ)^(p^j)+1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, pow_mul]
  exact odd_add_dvd ho.pow

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3.H2 := by
  classical
  intro primeBound compositeBound p
  by_cases hpo : p.Prime ∧ Odd p
  · obtain ⟨A,hA⟩ := primeBound p hpo.1 hpo.2
    obtain ⟨B,hB⟩ := compositeBound p hpo.1 hpo.2
    refine ⟨A+B+518, ?_⟩
    intro n hn ns S mem size budget h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid anchor pm absent
    let a := padicValNat 2 n
    let t := a / 64
    let k := t.factorization p
    let F := fun i : ℕ => (2^64 : ℕ)^(p^i)+1
    let Q := fun i : ℕ => F (i+1) / F i
    change k ≤ A+B+518
    have oa : Odd t := ⟨a/128, by dsimp [a,t]; omega⟩
    have eqA : a = 64*t := by dsimp [a,t]; omega
    have dp : p^k ∣ t := (hpo.1.pow_dvd_iff_le_factorization oa.pos.ne').mpr le_rfl
    have full : F k ∣ 2^a+1 := by
      obtain ⟨u,hu⟩ := dp
      have oddU := Odd.of_dvd_nat oa (show u ∣ t from hu ▸ dvd_mul_left _ _)
      rw [eqA, hu, ← mul_assoc, pow_mul, pow_mul]
      exact odd_add_dvd oddU
    have step (i : ℕ) : F i * Q i = F (i+1) := by
      exact Nat.mul_div_cancel' (tower_dvd hpo.2 (Nat.le_succ i))
    have qdvd (i : ℕ) : Q i ∣ F (i+1) := ⟨F i, (step i).symm.trans (Nat.mul_comm ..)⟩
    have seed (i : ℕ) (hi : i < k) : Q i ∣ 2^a+1 :=
      (qdvd i).trans ((tower_dvd hpo.2 hi).trans full)
    have qgt (i : ℕ) : 1 < Q i := by
      have grow : F i < F (i+1) := Nat.add_lt_add_right
        (pow_lt_pow_right₀ (by decide : 1 < (2^64 : ℕ))
          (pow_lt_pow_right₀ hpo.1.one_lt (Nat.lt_succ_self i))) 1
      by_contra! small
      exact grow.not_ge ((step i) ▸ (by simpa using Nat.mul_le_mul_left (F i) small) :
        F (i+1) ≤ F i)
    have posA : 0 < a := by
      change a % 128 = 64 at mid
      clear * - mid
      omega
    have two : 2 ∣ n := dvd_of_one_le_padicValNat posA
    obtain ⟨_,big,K,K',P,hP,hK,_,bal,simple⟩ := core_setup hn mem size budget two
    obtain ⟨_,binary,uniqueP,_,nosq,_⟩ := facts hP hK bal
    have five := (simple 5).mpr ⟨by decide, by decide, h5, big_notMem big (by decide)⟩
    have oddSeed : Odd (2^a+1) :=
      (even_two.pow_of_ne_zero posA.ne').add_one
    have distinct {i j r : ℕ} (hi : i < j) (hj : j < k) (pr : r.Prime)
        (left : r ∣ Q i) (right : r ∣ Q j) : False := by
      have old : r ∣ F j := left.trans ((qdvd i).trans (tower_dvd hpo.2 hi))
      have ro := Odd.of_dvd_nat oddSeed (right.trans (seed j hj))
      let x := (2^64 : ℕ)^(p^j)
      have eqn : (x+1)*Q j=x^p+1 := by simpa only [F,x,pow_succ p j,pow_mul] using step j
      have v := quotient_valuation pr ro hpo.2 old eqn
      have : Fact r.Prime := ⟨pr⟩
      have pos := one_le_padicValNat_of_dvd ((Nat.zero_lt_one.trans (qgt j)).ne') right
      have dr : r ∣ p := dvd_of_one_le_padicValNat (v ▸ pos)
      exact absent (((Nat.prime_dvd_prime_iff_eq pr hpo.1).mp dr) ▸ right.trans (seed j hj))
    let hit := fun i : ℕ => ∃ r ∈ S, r ∣ Q i
    let bad := (Finset.range k).filter hit
    let good := (Finset.range k).filter fun i => ¬ hit i
    have cap := (shared_factors hn mem size budget h5 mid anchor).1
    have few : bad.card ≤ 518 := by
      have witness (i : ↥bad) : ∃ r ∈ S, r ∣ Q i := (Finset.mem_filter.mp i.property).2
      choose f inside divides using witness
      let g : ↥bad → ↥S := fun i => ⟨f i,inside i⟩
      have inj : Function.Injective g := by
        intro i j eq
        have same : f i = f j := congrArg Subtype.val eq
        have below (u : ↥bad) : u.val < k := Finset.mem_range.mp (Finset.mem_filter.mp u.property).1
        rcases lt_trichotomy i.val j.val with lt | e | gt
        · exact False.elim (distinct lt (below j) ((mem _).mp (inside i)).1
            (divides i) (same ▸ divides j))
        · exact Subtype.ext e
        · exact False.elim (distinct gt (below i) ((mem _).mp (inside j)).1
            (divides j) (same ▸ divides i))
      exact (show bad.card ≤ S.card by simpa using Fintype.card_le_of_injective g inj).trans cap
    have clean (i : ℕ) (hi : i ∈ good) (r : ℕ) (pr : r.Prime) (rd : r ∣ Q i) :
        r % 3 = 1 ∧ n.factorization r = 1 ∧ ¬ r*r ∣ Q i := by
      obtain ⟨lt,miss⟩ := Finset.mem_filter.mp hi
      have hd := rd.trans (seed i (Finset.mem_range.mp lt))
      have ne2 : r ≠ 2 := Nat.ne_of_gt (pr.odd_iff.mp (Odd.of_dvd_nat oddSeed hd))
      have outside : r ∉ S := fun hr => miss ⟨r,hr,rd⟩
      have rp := binary r pr ne2 outside hd
      have rn := ((simple r).mp rp).2.2.1
      have mod1 : r % 3 = 1 := by
        have m3 : 2^a % 3 = 1 := by rw [eqA, pow_mul, Nat.pow_mod]; norm_num
        have m5 : 2^a % 5 = 1 := by rw [eqA, pow_mul, Nat.pow_mod]; norm_num
        by_contra hm
        rcases (show r % 3 = 0 ∨ r % 3 = 2 by clear * - hm; omega) with h | h
        · have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
          have d : 3 ∣ 2^a+1 := e ▸ hd
          clear * - d m3
          omega
        · have e := uniqueP 3 Nat.prime_three (by decide) (big_notMem big (by decide))
            r rp 5 five (by clear * - h; omega) (by decide)
          have d : 5 ∣ 2^a+1 := e ▸ hd
          clear * - d m5
          omega
      have val := pr.factorization_pos_of_dvd hn.2.ne' rn
      have small : ¬ 2 ≤ n.factorization r := fun le => outside ((mem r).mpr
        ⟨pr,ne2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr le⟩)
      exact ⟨mod1,le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge small)) val,fun d => nosq r pr ne2 outside (d.trans (seed i (Finset.mem_range.mp lt)))⟩
    have power (i : ℕ) (hi : i ∈ good) : p^(i+1) ∣ t :=
      (pow_dvd_pow p (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).trans dp
    let single := fun i => (Q i).Prime
    have ca := hA n hn ns S mem size budget h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid anchor
      absent (good.filter single) (by
        intro i hi
        obtain ⟨inside,prime⟩ := Finset.mem_filter.mp hi
        have h := clean i inside (Q i) prime dvd_rfl
        exact ⟨power i inside,prime,h.1,h.2.1⟩)
    have cb := hB n hn ns S mem size budget h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid anchor
      absent (good.filter fun i => ¬ single i) (by
        intro i hi
        obtain ⟨inside,np⟩ := Finset.mem_filter.mp hi
        refine ⟨power i inside,qgt i,np,Nat.squarefree_iff_prime_squarefree.mpr ?_,?_⟩
        · intro r pr d
          exact (clean i inside r pr ((dvd_mul_right r r).trans d)).2.2 d
        · intro r hr
          have h := clean i inside r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
          exact ⟨h.1,h.2.1⟩)
    have split := Finset.card_filter_add_card_filter_not (s:=good) single
    have all : bad.card + good.card = k := by
      simpa only [Finset.card_range] using Finset.card_filter_add_card_filter_not (s:=Finset.range k) hit
    clear * - ca cb split all few
    omega
  · refine ⟨0,?_⟩
    intro n _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid _ pm _
    have oddIndex : Odd (padicValNat 2 n / 64) := ⟨padicValNat 2 n / 128,by omega⟩
    exact False.elim (hpo ⟨Nat.prime_of_mem_primeFactors pm,
      Odd.of_dvd_nat oddIndex (Nat.dvd_of_mem_primeFactors pm)⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1
