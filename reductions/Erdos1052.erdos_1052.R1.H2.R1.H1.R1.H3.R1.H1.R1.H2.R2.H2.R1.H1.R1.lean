import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
import Mathlib

/-! Bounds on prime valuations of odd component shifts imply the nine-prime exponent bound. -/
-- Credit: @Aryan-Poonacha
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 24 = 1 → n.factorization q % 2 = 1 →
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization q % 2 = 0 →
      q ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → n.factorization q % 2 = 0 →
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization q % 2 = 1 →
      q ≤ B



-- Multiplication by the inverse square of u + v sqrt D strictly contracts
-- the absolute first coordinate, and preserves divisibility by 2*u.
theorem contract {D u v x y : ℤ} (hD : 1 < D)
    (hu : 0 < u) (hv : 0 ≤ v) (hux : u < x) (hy : 0 ≤ y)
    (h₁ : D * v^2 = u^2 + 1) (h₂ : D * y^2 = x^2 + 1)
    (hd : 2*u ∣ x) :
    ∃ X Y : ℤ, |X| < x ∧ 2*u ∣ X ∧ D*Y^2 = X^2+1 := by
  let X := (2*u^2+1)*x - 2*D*u*v*y
  let Y := (2*u^2+1)*y - 2*u*v*x
  have hx : 0 < x := lt_trans hu hux
  have hleft : (u*x)^2 < (D*v*y)^2 := by
    calc
      (u*x)^2 < (u^2+1)*(x^2+1) := by nlinarith [sq_nonneg u, sq_nonneg x]
      _ = (D*v*y)^2 := by rw [← h₁, ← h₂]; ring
  have hlt : u*x < D*v*y := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ D*v*y by positivity) hh]
  have hright : (D*u*v*y)^2 < ((u^2+1)*x)^2 := by
    calc
      (D*u*v*y)^2 = u^2*(D*v^2)*(D*y^2) := by ring
      _ = u^2*(u^2+1)*(x^2+1) := by rw [h₁,h₂]
      _ < ((u^2+1)*x)^2 := by
        have hp : 0 < (u^2+1)*(x-u)*(x+u) := by
          exact mul_pos (mul_pos (by positivity) (by omega)) (by omega)
        nlinarith only [hp]
  have hgt : D*u*v*y < (u^2+1)*x := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ (u^2+1)*x by positivity) hh]
  refine ⟨X,Y, abs_lt.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · dsimp [X]
    linarith only [hgt]
  · dsimp [X]
    nlinarith only [mul_pos hu (sub_pos.mpr hlt)]
  · obtain ⟨k,hk⟩ := hd
    exact ⟨(2*u^2+1)*k - D*v*y, by dsimp [X]; rw [hk]; ring⟩
  · dsimp [X,Y]
    linear_combination ((2*u^2+1)^2-4*D*u^2*v^2)*h₂ - 4*u^2*h₁

private theorem no_multiple (D u v : ℕ) (hD : 1 < D) (hu : 0 < u)
    (h₁ : D*v^2 = u^2+1) (x : ℕ) :
    ∀ y : ℕ, 2*u ∣ x → D*y^2 = x^2+1 → False := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hd h₂
    have hx : x ≠ 0 := by
      rintro rfl
      have hem : D ∣ 1 := ⟨y^2, by simpa using h₂.symm⟩
      have := Nat.le_of_dvd (by decide : 0 < 1) hem
      omega
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
    obtain ⟨X,Y,hX,hdiv,hn⟩ := contract (D := (D:ℤ)) (u := (u:ℤ)) (v := (v:ℤ))
      (x := (x:ℤ)) (y := (y:ℤ)) (by exact_mod_cast hD) (by exact_mod_cast hu)
      (by positivity) (by exact_mod_cast (show u < x by omega)) (by positivity)
      (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast hd)
    have habs : (X.natAbs : ℤ) = |X| := Int.natCast_natAbs X
    have hx' : X.natAbs < x := by exact_mod_cast (habs ▸ hX : (X.natAbs : ℤ) < x)
    apply ih X.natAbs hx' Y.natAbs
    · simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
    · have hxx : (X.natAbs : ℤ)^2 = X^2 := by rw [Int.natCast_natAbs, sq_abs]
      have hyy : (Y.natAbs : ℤ)^2 = Y^2 := by rw [Int.natCast_natAbs, sq_abs]
      exact_mod_cast (show (D:ℤ)*(Y.natAbs : ℤ)^2 = (X.natAbs : ℤ)^2+1 by rw [hxx,hyy]; exact hn)

private theorem same_exponent {D j k v y : ℕ}
    (hj : D*v^2 = (2^j)^2+1) (hk : D*y^2 = (2^k)^2+1) : j = k := by
  have hD : 1 < D := by
    by_contra! h
    interval_cases D
    · simp at hj
    · simp only [one_mul] at hj
      have hp : 0 < (2:ℕ)^j := by positivity
      rcases le_or_gt v (2^j) with hl | hl
      · nlinarith [Nat.pow_le_pow_left hl 2]
      · have hz : 2^j+1 ≤ v := by omega
        nlinarith [Nat.pow_le_pow_left hz 2]
  have imp (a b t s : ℕ) (h : a < b) (h₁ : D*t^2=(2^a)^2+1)
      (h₂ : D*s^2=(2^b)^2+1) : False := by
    apply no_multiple D (2^a) t hD (by positivity) h₁ (2^b) s _ h₂
    rw [mul_comm, ← pow_succ]
    exact pow_dvd_pow 2 h
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (imp j k v y h hj hk)
  · exact h
  · exact False.elim (imp k j y v h hk hj)


-- The order-eight lemma is from the earlier H3.R3 reduction.
lemma mod_eight_of_dvd_two_pow_four_mul_add_one {q a : ℕ} (hq : q.Prime) (ha : 4 ≤ a)
    (h4 : 4 ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (4 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ 4 = -1 := by
    rw [← pow_mul, mul_comm k 4]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
  have hu4 : u ^ 4 = -1 := Units.ext (by simpa [u] using hneg)
  have hu8 : u ^ 8 = 1 := by
    calc
      u ^ 8 = (u ^ 4) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu4]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 4 ≠ 1 := by
    rw [hu4]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 8 := by
    have hd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
    have hnd : ¬ orderOf u ∣ 4 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 8 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

private theorem large_odd_mod_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 5) (hq : q.Prime) (hl : 37 < q)
    (odd : n.factorization q % 2 = 1)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) : q % 3 = 1 := by
  have hnon : q % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  by_contra! hh
  have hres : q % 3 = 2 := by omega
  have hshift : 3 ∣ 1 + q ^ n.factorization q := by
    have hmod : q ≡ 2 [MOD 3] := hres
    have he : Odd (n.factorization q) := Nat.odd_iff.mpr odd
    have hd : 3 ∣ 2^n.factorization q + 1 := by
      simpa using he.nat_add_dvd_pow_add_pow (2:ℕ) 1
    exact Nat.dvd_of_mod_eq_zero (by
      rw [add_comm, Nat.add_mod, (hmod.pow (n.factorization q)), ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hd)
  let T : Finset ℕ := {5,11,17,23}
  have hqT : q ∉ T := by simp [T]; omega
  have hval (p) (h : p ∈ T) : n.factorization p = 1 := by
    apply ((simple p).mpr ?_).2.2
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hfixed : (∏ p ∈ T, (1 + p ^ n.factorization p)) = 6*12*18*24 := by
    calc
      _ = ∏ p ∈ T, (1+p) := Finset.prod_congr rfl fun p hp => by rw [hval p hp, pow_one]
      _ = _ := by decide
  have ch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.component_charge
    hn Nat.prime_three (by decide) (insert q T) (fun p => n.factorization p)
    (by
      intro p hp
      refine ⟨rfl,?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · omega
      · rw [hval p hp]; decide)
    (k := 6) (by
      rw [Finset.prod_insert hqT,hfixed]
      change 3 * 3^5 ∣ _
      exact Nat.mul_dvd_mul hshift (by decide : 3^5 ∣ 6*12*18*24))
  omega

private theorem bounded_roots (B : ℕ) : ∃ M : ℕ, ∀ D ≤ B, ∀ k y : ℕ,
    D*y^2 = (2^k)^2+1 → k ≤ M := by
  induction B with
  | zero =>
    refine ⟨0, ?_⟩
    intro D h k y hk
    have hz : D = 0 := by omega
    simp [hz] at hk
  | succ B ih =>
    obtain ⟨M, hm⟩ := ih
    by_cases h : ∃ t z : ℕ, (B+1)*z^2=(2^t)^2+1
    · obtain ⟨t,z,hz⟩ := h
      refine ⟨max M t, ?_⟩
      intro D hD k y hy
      rcases Nat.lt_or_eq_of_le hD with hl | rfl
      · exact (hm D (by omega) k y hy).trans (le_max_left ..)
      · exact (same_exponent hy hz).le.trans (le_max_right ..)
    · refine ⟨M, ?_⟩
      intro D hD k y hy
      rcases Nat.lt_or_eq_of_le hD with hl | rfl
      · exact hm D (by omega) k y hy
      · exact (h ⟨k,y,hy⟩).elim

private theorem split_square (s B : ℕ) (hs : s ≠ 0)
    (good : ∀ q ∈ s.primeFactors, s.factorization q % 2 = 1 → q ≤ B) :
    ∃ D ≤ B.factorial, ∃ y : ℕ, D*y^2 = s := by
  classical
  let P := s.primeFactors
  let O := P.filter (fun q => s.factorization q % 2 = 1)
  let D := ∏ q ∈ O, q
  let y := ∏ q ∈ P, q^(s.factorization q/2)
  have hsO : O ⊆ Finset.Ico 1 (B+1) := by
    intro q hq
    obtain ⟨hq1,ho⟩ := Finset.mem_filter.mp hq
    have hp := (Nat.prime_of_mem_primeFactors hq1).pos
    exact Finset.mem_Ico.mpr ⟨hp, by have := good q hq1 ho; omega⟩
  have fac : (∏ q ∈ Finset.Ico 1 (B+1), q) = B.factorial := by
    exact Finset.prod_Ico_id_eq_factorial B
  have hd : D ∣ B.factorial := by
    rw [← fac]
    exact Finset.prod_dvd_prod_of_subset O _ id hsO
  refine ⟨D, Nat.le_of_dvd (Nat.factorial_pos _) hd, y, ?_⟩
  have rep : (∏ q ∈ P, q^s.factorization q) = s := Nat.prod_factorization_pow_eq_self hs
  have hprod : D = ∏ q ∈ P, (if s.factorization q % 2 = 1 then q else 1) := by
    dsimp [D,O]
    rw [Finset.prod_filter]
  rw [hprod]
  dsimp [y]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ rep
  apply Finset.prod_congr rfl
  intro q _
  rw [← pow_mul]
  split_ifs with ho
  · rw [← pow_succ']
    congr 1
    omega
  · rw [one_mul]
    congr 1
    omega

private theorem shifted_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ padicValNat 2 n) (q : ℕ) (hq : q ≠ 2) :
    (2 ^ padicValNat 2 n + 1).factorization q +
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization q =
      n.factorization q := by
  have ht : n.factorization 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have htmem : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have heq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ htmem, ht, add_comm 1] at heq
  have hprod : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hv := congrArg (fun t : ℕ => t.factorization q) heq
  simpa only [Nat.factorization_mul (by positivity : 2 ^ padicValNat 2 n + 1 ≠ 0) hprod,
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq), zero_add] using hv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩
  let B := max 37 (max B₁ B₂)
  obtain ⟨M,hm⟩ := bounded_roots B.factorial
  refine ⟨2*M, ?_⟩
  intro n hn ha h3 h61 h4 hs
  let a := padicValNat 2 n
  let s := 2^a+1
  have good (q) (hq : q ∈ s.primeFactors) (ho : s.factorization q % 2 = 1) : q ≤ B := by
    by_cases hsmall : q ≤ 37
    · exact hsmall.trans (le_max_left ..)
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hq8 := mod_eight_of_dvd_two_pow_four_mul_add_one hqpr (by omega : 4 ≤ padicValNat 2 n) h4
      (Nat.dvd_of_mem_primeFactors hq)
    have hz := shifted_balance hn ha q (by omega)
    change s.factorization q + _ = _ at hz
    by_cases hodd : n.factorization q % 2 = 1
    · have hq3 := large_odd_mod_three hn h3 hqpr (by omega) hodd hs
      exact (h₁ n hn ha h3 h61 h4 hs q hqpr (by omega) (by omega) hodd (by omega)).trans
        ((le_max_left ..).trans (le_max_right ..))
    · exact (h₂ n hn ha h3 h61 h4 hs q hqpr (by omega) hq8 (by omega) (by omega)).trans
        ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨D,hD,y,hy⟩ := split_square s B (by dsimp [s]; positivity) good
  have he : a / 2 * 2 = a := by dsimp [a]; omega
  have hr : D*y^2 = (2^(a/2))^2+1 := by simpa only [← pow_mul,he] using hy
  have := hm D hD (a/2) y hr
  change a ≤ 2*M
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1
