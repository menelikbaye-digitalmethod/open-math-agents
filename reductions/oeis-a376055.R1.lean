import OMAStatements.S_oeis_a376055
import Mathlib

/-!
# Odd factors in the greedy reciprocal sums of A376055

Credit: @NOELOO6. The upstream statement is by Sudharsan Rajendiran.
Source: https://oeis.org/A376055

If the residual is 1/D and c is the next odd coefficient, set u = c - (D mod c).
The next residual is u/(D(D+u)). The odd factors of u already divide D, and the
new denominator is divisible by every odd number up to c. Only the power of two
in u can obstruct the next unit reciprocal. Composite coefficients with at least
two different prime divisors already divide D outright.
-/

namespace OMA.R_oeis_a376055_R1
open OMA.S_oeis_a376055 (S)

/-- The power-of-two condition at odd prime coefficients. -/
def H1 : Prop :=
  let D : ℕ → ℕ := Nat.rec 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 fun n d =>
    d + d^2 / ((2*n+33) - d % (2*n+33))
  ∀ n : ℕ, (2*n+33).Prime → ∀ k : ℕ,
    2^k ∣ (2*n+33) - D n % (2*n+33) → 2^k ∣ (D n)^2

/-- The power-of-two condition at proper odd prime powers. -/
def H2 : Prop :=
  let D : ℕ → ℕ := Nat.rec 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 fun n d =>
    d + d^2 / ((2*n+33) - d % (2*n+33))
  ∀ n p e : ℕ, p.Prime → 2 ≤ e → 2*n+33 = p^e → ∀ k : ℕ,
    2^k ∣ (2*n+33) - D n % (2*n+33) → 2^k ∣ (D n)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376055.main := by
  intro primes powers
  classical
  /- The least positive multiplier that keeps the next partial sum strictly below one. -/
  let leastMultiplier (s : ℚ) (c : ℕ) : ℕ :=
    sInf {m : ℕ | 0 < m ∧ s + 1 / ((c : ℚ) * m) < 1}

  /- With remaining distance a/D, the greedy multiplier is one more than floor(D/(ca)). -/
  have multiplier_eq (s : ℚ) (c a D : ℕ) (hc : 0 < c) (ha : 0 < a)
      (hD : 0 < D) (hs : 1 - s = (a : ℚ) / D) :
      leastMultiplier s c = D / (c*a) + 1 := by
    have adm (m : ℕ) (hm : 0 < m) :
        s + 1 / ((c : ℚ) * m) < 1 ↔ D < c*a*m := by
      have hcm : 0 < (c : ℚ) * m := by positivity
      have hqD : 0 < (D : ℚ) := by exact_mod_cast hD
      calc
        s + 1 / ((c : ℚ) * m) < 1 ↔ 1 / ((c : ℚ)*m) < 1-s := by constructor <;> intro h <;> linarith
        _ ↔ (1 : ℚ) * D < a * ((c : ℚ)*m) := by rw [hs, div_lt_div_iff₀ hcm hqD]
        _ ↔ D < c*a*m := by push_cast; simp only [one_mul]; rw [mul_left_comm, ← mul_assoc]; exact_mod_cast Iff.rfl
    have hca : 0 < c*a := Nat.mul_pos hc ha
    have hdiv (m : ℕ) : D / (c*a) < m ↔ D < c*a*m := by
      rw [Nat.div_lt_iff_lt_mul hca, Nat.mul_comm m]
    let m := D / (c*a) + 1
    have hm : 0 < m := Nat.succ_pos _
    have good : m ∈ {j : ℕ | 0 < j ∧ s + 1 / ((c : ℚ) * j) < 1} :=
      ⟨hm, (adm m hm).2 ((hdiv m).1 (Nat.lt_succ_self _))⟩
    dsimp only [leastMultiplier]
    apply le_antisymm (Nat.sInf_le good)
    have least := Nat.sInf_mem (Set.nonempty_of_mem good)
    exact Nat.succ_le_of_lt ((hdiv _).2 ((adm _ least.1).1 least.2))

  /- The amount by which the chosen multiple of c exceeds D. -/
  let gap (c D : ℕ) : ℕ := c - D % c

  have gap_pos (c D : ℕ) (hc : 0 < c) : 0 < gap c D := by
    dsimp only [gap]
    have := Nat.mod_lt D hc
    omega

  have chosen_multiple (c D : ℕ) (hc : 0 < c) :
      c * (D/c+1) = D + gap c D := by
    have hd := Nat.mod_add_div D c
    have hm := Nat.mod_lt D hc
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [gap]
    omega

  /- A unit reciprocal residual 1/D becomes u/(D(D+u)), with u the positive gap. -/
  have residual_step (s : ℚ) (c D : ℕ) (hc : 0 < c) (hD : 0 < D)
      (hs : 1 - s = 1 / (D : ℚ)) :
      1 - (s + 1 / ((c : ℚ) * leastMultiplier s c)) =
        (gap c D : ℚ) / ((D : ℚ) * (D + gap c D)) := by
    have h := multiplier_eq s c 1 D hc (by decide) hD (by simpa using hs)
    simp only [Nat.mul_one] at h
    rw [h, ← Nat.cast_mul, chosen_multiple c D hc, Nat.cast_add]
    have hpos : 0 < (D : ℚ) + gap c D := by positivity
    calc
      1 - (s + 1 / ((D : ℚ) + gap c D)) =
          1 / (D : ℚ) - 1 / ((D : ℚ) + gap c D) := by linarith
      _ = _ := by field_simp; ring

  /- The new residual is a unit reciprocal exactly when the gap divides D squared. -/
  have unit_iff (D u : ℕ) (hD : 0 < D) (hu : 0 < u) :
      (∃ e : ℕ, 0 < e ∧ (u : ℚ) / ((D : ℚ) * (D + u)) = 1 / (e : ℚ)) ↔ u ∣ D^2 := by
    have hprod : 0 < (D : ℚ) * (D+u) := by positivity
    constructor
    · rintro ⟨e, he, h⟩
      have he' : 0 < (e : ℚ) := by exact_mod_cast he
      have hh := (div_eq_div_iff hprod.ne' he'.ne').1 h
      have heq : u*e = D*(D+u) := by exact_mod_cast (by simpa only [one_mul] using hh :
        (u : ℚ) * e = D*(D+u))
      have hd : u ∣ D*D + D*u := by rw [← Nat.mul_add, ← heq]; exact dvd_mul_right _ _
      simpa [pow_two] using (Nat.dvd_add_iff_left (dvd_mul_left u D)).2 hd
    · rintro ⟨k, hk⟩
      refine ⟨D+k, by omega, (div_eq_div_iff hprod.ne' (by positivity)).2 ?_⟩
      have hcast : (D : ℚ)^2 = (u : ℚ)*k := by exact_mod_cast hk
      push_cast
      nlinarith only [hcast]

  have S_step (n : ℕ) :
      S (n+1) = S n + 1 / (((2*(n+1)+1 : ℕ) : ℚ) * leastMultiplier (S n) (2*(n+1)+1)) := by
    simp only [S, leastMultiplier, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]

  have computed_step (n a D : ℕ) (ha : 0 < a) (hD : 0 < D)
      (h : 1 - S n = (a : ℚ) / D) :
      1 - S (n+1) = (a : ℚ) / D -
        1 / (((2*(n+1)+1 : ℕ) : ℚ) * ((D / ((2*(n+1)+1)*a) + 1 : ℕ) : ℚ)) := by
    rw [S_step, multiplier_eq (S n) _ a D (by omega) ha hD h]
    linarith

  have residual_0 : 1 - S 0 = (1 : ℚ) / 1 := by
    norm_num [S]

  have residual_1 : 1 - S 1 = (2 : ℚ) / 3 := by
    rw [show 1 = 0+1 by decide, computed_step 0 1 1 (by decide) (by decide) residual_0]
    norm_num

  have residual_2 : 1 - S 2 = (7 : ℚ) / 15 := by
    rw [show 2 = 1+1 by decide, computed_step 1 2 3 (by decide) (by decide) residual_1]
    norm_num

  have residual_3 : 1 - S 3 = (34 : ℚ) / 105 := by
    rw [show 3 = 2+1 by decide, computed_step 2 7 15 (by decide) (by decide) residual_2]
    norm_num

  have residual_4 : 1 - S 4 = (67 : ℚ) / 315 := by
    rw [show 4 = 3+1 by decide, computed_step 3 34 105 (by decide) (by decide) residual_3]
    norm_num

  have residual_5 : 1 - S 5 = (422 : ℚ) / 3465 := by
    rw [show 5 = 4+1 by decide, computed_step 4 67 315 (by decide) (by decide) residual_4]
    norm_num

  have residual_6 : 1 - S 6 = (2021 : ℚ) / 45045 := by
    rw [show 6 = 5+1 by decide, computed_step 5 422 3465 (by decide) (by decide) residual_5]
    norm_num

  have residual_7 : 1 - S 7 = (1039 : ℚ) / 90090 := by
    rw [show 7 = 6+1 by decide, computed_step 6 2021 45045 (by decide) (by decide) residual_6]
    norm_num

  have residual_8 : 1 - S 8 = (1324 : ℚ) / 765765 := by
    rw [show 8 = 7+1 by decide, computed_step 7 1039 90090 (by decide) (by decide) residual_7]
    norm_num

  have residual_9 : 1 - S 9 = (14071 : ℚ) / 451035585 := by
    rw [show 9 = 8+1 by decide, computed_step 8 1324 765765 (by decide) (by decide) residual_8]
    norm_num

  have residual_10 : 1 - S 10 = (316 : ℚ) / 25508568085 := by
    rw [show 10 = 9+1 by decide, computed_step 9 14071 451035585 (by decide) (by decide) residual_9]
    norm_num

  have residual_11 : 1 - S 11 = (839 : ℚ) / 411827311870584610 := by
    rw [show 11 = 10+1 by decide, computed_step 10 316 25508568085 (by decide) (by decide) residual_10]
    norm_num

  have residual_12 : 1 - S 12 = (29 : ℚ) / 525058386770138717020639964850 := by
    rw [show 12 = 11+1 by decide, computed_step 11 839 411827311870584610 (by decide) (by decide) residual_11]
    norm_num

  have residual_13 : 1 - S 13 = (41 : ℚ) / 528134692562568161116953143877712480332943632586669596900 := by
    rw [show 13 = 12+1 by decide, computed_step 12 29 525058386770138717020639964850 (by decide) (by decide) residual_12]
    norm_num

  have residual_14 : 1 - S 14 = (349 : ℚ) / 2267693117789905604207315326366543773113615946806750184592188584359364943382168221068055512231683584106110224100 := by
    rw [show 14 = 13+1 by decide, computed_step 13 41 528134692562568161116953143877712480332943632586669596900 (by decide) (by decide) residual_13]
    norm_num

  have residual_15 : 1 - S 15 = (1 : ℚ) / 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 := by
    rw [show 15 = 14+1 by decide, computed_step 14 349 2267693117789905604207315326366543773113615946806750184592188584359364943382168221068055512231683584106110224100 (by decide) (by decide) residual_14]
    norm_num

  have unit_at_fifteen : ∃ D : ℕ, 0 < D ∧ 1 - S 15 = 1 / (D : ℚ) := by
    exact ⟨29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775, by decide, residual_15⟩

  have next_reciprocal_iff (n D : ℕ) (hD : 0 < D) (hs : 1-S n = 1/(D : ℚ)) :
      (∃ e : ℕ, 0 < e ∧ 1-S (n+1) = 1/(e : ℚ)) ↔ gap (2*(n+1)+1) D ∣ D^2 := by
    rw [S_step, residual_step (S n) _ D (by omega) hD hs]
    exact unit_iff D _ hD (gap_pos _ _ (by omega))

  /- Every odd positive integer through the indicated bound divides the denominator. -/
  let OddFactors (n D : ℕ) : Prop := ∀ m : ℕ, Odd m → m ≤ n → m ∣ D

  /- Only the power-of-two part of the gap needs to be tested at each step. -/
  have odd_step (n D : ℕ) (h : OddFactors (2*n+31) D)
      (ht : ∀ k : ℕ, 2^k ∣ gap (2*n+33) D → 2^k ∣ D^2) :
      gap (2*n+33) D ∣ D^2 ∧
      OddFactors (2*n+33) (D + D^2/gap (2*n+33) D) := by
    let c := 2*n+33
    let u := gap c D
    have hc : 0 < c := by dsimp [c]; omega
    have hu : 0 < u := gap_pos _ _ hc
    obtain ⟨k,b,hb,huf⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
    have huc : u ≤ c := Nat.sub_le _ _
    have hbpos : 0 < b := by rcases hb with ⟨j,hj⟩; omega
    have hbu : b ≤ u := by rw [huf]; exact Nat.le_mul_of_pos_left b (by positivity)
    have hbD : b ∣ D := by
      by_cases eq : b = c
      · have ueq : u = c := by omega
        have hm := Nat.mod_lt D hc
        change c - D % c = c at ueq
        rw [eq]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · apply h _ hb
        obtain ⟨j,hj⟩ := hb
        dsimp [c] at eq huc
        omega
    have hpow := ht k (by change 2^k ∣ u; rw [huf]; exact dvd_mul_right _ _)
    have bpow : b ∣ D^2 := hbD.trans (by rw [pow_two]; exact dvd_mul_right _ _)
    have hud : u ∣ D^2 := by
      rw [huf]
      exact (hb.coprime_two_left.pow_left k).mul_dvd_of_dvd_of_dvd hpow bpow
    refine ⟨hud, ?_⟩
    change OddFactors c (D+D^2/u)
    obtain ⟨w,hw⟩ := hbD
    have qid : 2^k*(D^2/u) = w*D := by
      apply Nat.eq_of_mul_eq_mul_left hbpos
      calc
        b*(2^k*(D^2/u)) = u*(D^2/u) := by rw [huf]; ring
        _ = D^2 := Nat.mul_div_cancel' hud
        _ = b*(w*D) := by rw [hw]; ring
    have cid : c ∣ D+u := by
      rw [← chosen_multiple c D hc]; exact dvd_mul_right _ _
    intro m hm hmc
    apply (hm.coprime_two_right.pow_right k).dvd_of_dvd_mul_left
    rw [Nat.mul_add, qid]
    by_cases eq : m=c
    · rw [eq]
      have eqn : 2^k*D+w*D = w*(D+u) := by rw [huf,hw]; ring
      rw [eqn]; exact dvd_mul_of_dvd_right cid _
    · have hmold : m ∣ D := by
        apply h m hm
        obtain ⟨j,hj⟩ := hm
        dsimp [c] at hmc eq
        omega
      exact dvd_add (dvd_mul_of_dvd_right hmold _) (dvd_mul_of_dvd_right hmold _)

  have num_gap_of_unit (s : ℚ) (D : ℕ) (hD : 0 < D) (hs : 1-s=1/(D : ℚ)) :
      (s.den : ℤ)-s.num=1 := by
    have hDc : (D : ℚ) ≠ 0 := by positivity
    have heq : s = (((D-1 : ℕ) : ℤ) : ℚ) / ((D : ℤ) : ℚ) := by
      push_cast [Nat.cast_sub (show 1 ≤ D from hD)]
      field_simp at hs ⊢
      linarith
    have hcop : Nat.Coprime (D-1) D := (Nat.coprime_self_sub_left hD).2 (by simp)
    have hcop' : Nat.Coprime ((D-1 : ℕ) : ℤ).natAbs (D : ℤ).natAbs := by simpa using hcop
    have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
    rw [heq, Rat.num_div_eq_of_coprime hDZ hcop', Rat.den_div_eq_of_coprime hDZ hcop']
    omega

  /- Denominator of the remaining distance at step 15. -/
  let seedDen : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775

  /- A computable integer continuation, indexed from step 15. -/
  let candidate : ℕ → ℕ := Nat.rec seedDen fun n D => D+D^2/gap (2*n+33) D

  /- At each step the power of two dividing the new gap already divides D squared. -/
  let TwoPart : Prop :=
    ∀ n k : ℕ, 2^k ∣ gap (2*n+33) (candidate n) → 2^k ∣ (candidate n)^2

  have explicit_next (n D : ℕ) (hD : 0 < D) (hs : 1-S n = 1/(D : ℚ))
      (hg : gap (2*(n+1)+1) D ∣ D^2) :
      1-S (n+1) = 1 / ((D+D^2/gap (2*(n+1)+1) D : ℕ) : ℚ) := by
    let u := gap (2*(n+1)+1) D
    have hu : 0<u := gap_pos _ _ (by omega)
    have hq : u * (D^2/u) = D^2 := Nat.mul_div_cancel' hg
    have hz : (u : ℚ) * ((D^2/u : ℕ) : ℚ) = (D : ℚ)^2 := by exact_mod_cast hq
    rw [S_step, residual_step (S n) _ D (by omega) hD hs]
    change (u : ℚ) / (D * (D+u)) = 1 / ((D+D^2/u : ℕ) : ℚ)
    push_cast only [Nat.cast_add]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    nlinarith only [hz]

  have from_two_part (test : TwoPart) : ∀ t : ℕ, 15 ≤ t →
      ((S t).den : ℤ) - (S t).num = 1 := by
    have all (n : ℕ) : 0 < candidate n ∧ OddFactors (2*n+31) (candidate n) ∧
        1-S (15+n) = 1/(Nat.cast (R := ℚ) (candidate n)) := by
      induction n with
      | zero =>
        refine ⟨by decide, ?_, ?_⟩
        · intro m hm hle
          change m ∣ seedDen
          change m ≤ 31 at hle
          interval_cases m <;> first | decide | norm_num [Nat.odd_iff] at hm
        · convert residual_15 using 1 <;> norm_num [candidate, seedDen]
      | succ n ih =>
        obtain ⟨hD,hod,hs⟩ := ih
        obtain ⟨hd,ho⟩ := odd_step n (candidate n) hod (test n)
        have c : 2*(15+n+1)+1 = 2*n+33 := by omega
        have hdd : gap (2*(15+n+1)+1) (candidate n) ∣ (candidate n)^2 := by rwa [c]
        refine ⟨Nat.add_pos_left hD _, ?_, ?_⟩
        · simpa only [show 2*(n+1)+31=2*n+33 by omega,candidate] using ho
        · have result := explicit_next (15+n) (candidate n) hD hs hdd
          rw [c] at result
          exact result
    intro t ht
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact num_gap_of_unit _ _ (all n).1 (all n).2.2

  /- These two statements concern first encounters with odd primes and with their higher powers. -/
  let PrimeSteps : Prop := ∀ n : ℕ, (2*n+33).Prime →
    ∀ k : ℕ, 2^k ∣ gap (2*n+33) (candidate n) → 2^k ∣ (candidate n)^2

  let PrimePowerSteps : Prop := ∀ n p e : ℕ, p.Prime → 2 ≤ e → 2*n+33=p^e →
    ∀ k : ℕ, 2^k ∣ gap (2*n+33) (candidate n) → 2^k ∣ (candidate n)^2

  have composite_dvd (n D : ℕ) (hD : 0 < D) (old : OddFactors (2*n+31) D)
      (hc : ¬ (2*n+33).Prime)
      (hp : ¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ 2*n+33=p^e) : (2*n+33) ∣ D := by
    let c := 2*n+33
    have hcpos : 0<c := by dsimp [c]; omega
    have hodd : Odd c := ⟨n+16, by dsimp [c]; omega⟩
    apply (Nat.factorization_le_iff_dvd hcpos.ne' hD.ne').mp
    intro p
    by_cases pp : p.Prime
    · let e := c.factorization p
      have hd : p^e ∣ c := Nat.ordProj_dvd c p
      have hpo := hodd.of_dvd_nat hd
      have hle := Nat.le_of_dvd hcpos hd
      have hne : c ≠ p^e := by
        intro eq
        by_cases ez : e = 0
        · rw [ez, pow_zero] at eq
          dsimp [c] at eq
          omega
        by_cases eo : e = 1
        · rw [eo, pow_one] at eq
          apply hc
          change c.Prime
          rwa [eq]
        exact hp ⟨p,e,pp,by omega,eq⟩
      apply (pp.pow_dvd_iff_le_factorization hD.ne').1
      apply old _ hpo
      obtain ⟨j,hj⟩ := hpo
      dsimp [c] at hle hne
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

  have prime_reduction (first : PrimeSteps) (powers : PrimePowerSteps) :
      ∀ t : ℕ, 15 ≤ t → ((S t).den : ℤ) - (S t).num = 1 := by
    apply from_two_part
    have both (n : ℕ) : (0 < candidate n ∧ OddFactors (2*n+31) (candidate n)) ∧
        ∀ k : ℕ, 2^k ∣ gap (2*n+33) (candidate n) → 2^k ∣ (candidate n)^2 := by
      induction n with
      | zero =>
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · intro m hm hle
          change m ∣ seedDen
          change m ≤ 31 at hle
          interval_cases m <;> first | decide | norm_num [Nat.odd_iff] at hm
        · intro k hk
          have h0 : gap (2*0+33) (candidate 0) = 33 := by norm_num [gap,candidate,seedDen]
          rw [h0] at hk
          cases k with
          | zero => simp
          | succ k =>
            have h2 : 2 ∣ 33 := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hk
            norm_num at h2
      | succ n ih =>
        have hD : 0 < candidate (n+1) := Nat.add_pos_left ih.1.1 _
        have old : OddFactors (2*(n+1)+31) (candidate (n+1)) := by
          simpa only [show 2*(n+1)+31=2*n+33 by omega,candidate] using
            (odd_step n _ ih.1.2 ih.2).2
        refine ⟨⟨hD,old⟩,?_⟩
        by_cases hc : (2*(n+1)+33).Prime
        · exact first (n+1) hc
        by_cases hp : ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ 2*(n+1)+33=p^e
        · obtain ⟨p,e,hp,he,eq⟩ := hp
          exact powers _ p e hp he eq
        have hd := composite_dvd (n+1) _ hD old hc hp
        intro k hk
        dsimp only [gap] at hk
        rw [Nat.mod_eq_zero_of_dvd hd, Nat.sub_zero] at hk
        exact hk.trans (hd.trans (by rw [pow_two]; exact dvd_mul_right _ _))
    exact fun n => (both n).2
  exact prime_reduction primes powers

end OMA.R_oeis_a376055_R1
