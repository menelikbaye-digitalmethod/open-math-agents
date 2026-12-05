import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Credit: @UlteriorAI
/-!
If `L*R = 7*F` with `L ≤ R`, the pure binary balance for `F`
implies `8*L*F ≤ 7*R*2^i`. The estimate tends to a normalized
upper bound of 7/8 when the two factors approach equality. For odd
`s`, the Aurifeuillean factors of `3^(2*s)-3^s+1` are close enough
to contradict the defect bound for the least prime 127.

The split and complement lemmas are due to @intellicoins1 in #65707.
OEIS A176007 and A176008 record the classical base-three factors.
The sibling H1 proof in #154513 independently uses the same factors
to obtain a nine-tenths obstruction.
-/

namespace OMA.TernarySeedBinaryGap

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- The two Aurifeuillean factors are within a factor of 36/35 for s ≥ 9. -/
private lemma seed_factors {s F : ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7*F + 3^s = 3^(2*s) + 1) :
    ∃ L R : ℕ, 0 < L ∧ L ≤ R ∧ 35*R < 36*L ∧ L*R = 7*F := by
  obtain ⟨t,ht⟩ := odd
  have ht4 : 4 ≤ t := by omega
  have size : 81 ≤ (3:ℕ)^t := by
    exact Nat.pow_le_pow_right (n:=3) (by decide) ht4
  obtain ⟨x,hx⟩ : ∃ x, (3:ℕ)^t = x+1 := Nat.exists_eq_add_of_le' (by omega)
  have ternary : (3:ℕ)^s = 3*(x+1)^2 := calc
    _ = 3^(t*2)*3 := by rw [ht, Nat.mul_comm 2 t, pow_succ]
    _ = _ := by rw [pow_mul,hx]; ring
  let L := 3*x*(x+1)+1
  let R := L+6*(x+1)
  have Lpos : 0 < L := by dsimp [L]; positivity
  have ordered : L ≤ R := by dsimp [R]; omega
  have close : 35*R < 36*L := by
    have hx80 : 80 ≤ x := by omega
    have h := Nat.mul_le_mul_right (x+1) hx80
    dsimp [R,L]
    nlinarith only [h]
  have product : L*R = 7*F := by
    rw [Nat.mul_comm 2 s, pow_mul, ternary] at seed
    dsimp [R,L]
    nlinarith only [seed]
  exact ⟨L, R, Lpos, ordered, close, product⟩

private lemma seed_le_budget {d j : ℕ} {T : Finset ℕ}
    (positive : ∀ r ∈ T, 0 < r)
    (balance : d*(∏ r ∈ T, (r+1)) = 2^j*(∏ r ∈ T, r)) : d ≤ 2^j := by
  have le : d*(∏ r ∈ T, r) ≤ 2^j*(∏ r ∈ T, r) := calc
    _ ≤ d*(∏ r ∈ T, (r+1)) := Nat.mul_le_mul_left _ (Finset.prod_le_prod'
      (fun r _ => Nat.le_succ r))
    _ = _ := balance
  exact Nat.le_of_mul_le_mul_right le (Finset.prod_pos positive)

/-- The two binary exponents differ by at most two in the indicated
direction, or the second power is at least eight times the first. -/
private lemma split_budget_gap {d k F i : ℕ} {U : Finset ℕ} (fac : F = d*k)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (balance : F*(∏ r ∈ U, (r+1)) = 2^i*(∏ r ∈ U, r)) :
    8*d^2 ≤ 2^i ∨ k^2 ≤ 4*2^i := by
  have full : d*k*(∏ r ∈ U, (r+1)) = 2^i*3^0*(∏ r ∈ U, r) := by
    simpa only [← fac, pow_zero, mul_one] using balance
  obtain ⟨T,sub,u,ui,b,hb,part⟩ := split_seed U pr d k i 0 full
  have bz : b = 0 := by omega
  subst b
  have remaining := complementary sub (fun r hr => (pr r hr).1.pos) ui (le_refl 0) part full
  have small : d ≤ 2^u := seed_le_budget (fun r hr => (pr r (sub hr)).1.pos)
    (by simpa using part)
  have big : k ≤ 2^(i-u) := seed_le_budget (T:=U \ T)
    (fun r hr => (pr r (Finset.mem_sdiff.mp hr).1).1.pos) (by simpa using remaining)
  have total : (2:ℕ)^u * 2^(i-u) = 2^i := by
    rw [←pow_add, show u+(i-u)=i by omega]
  by_cases gap : u+3 ≤ i-u
  · left
    have upper : 8*2^u ≤ (2:ℕ)^(i-u) := calc
      _ = 2^(u+3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) gap
    have prod := Nat.mul_le_mul small (show 8*d ≤ 2^(i-u) by omega)
    rw [←total]
    nlinarith only [prod]
  · right
    have upper : (2:ℕ)^(i-u) ≤ 4*2^u := calc
      _ ≤ 2^(u+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; ring
    have prod := Nat.mul_le_mul (big.trans upper) big
    rw [←total]
    nlinarith only [prod]

/-- A factorization of seven times a seed bounds its fraction of the
binary budget by (7/8)(R/L), for any positive ordered factors L ≤ R. -/
theorem sevenfold_seed_bound {L R F i : ℕ} {U : Finset ℕ}
    (ordered : L ≤ R) (product : L*R = 7*F)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (balance : F*(∏ r ∈ U, (r+1)) = 2^i*(∏ r ∈ U, r)) :
    8*L*F ≤ 7*R*2^i := by
  obtain ⟨d,k,fac,leDiv,leOther⟩ :
      ∃ d k : ℕ, F = d*k ∧ L ≤ 7*d ∧ L ≤ k := by
    have seven : 7 ∣ L*R := ⟨F, product⟩
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp seven with h | h
    · obtain ⟨d,hd⟩ := h
      refine ⟨d,R,?_,hd.le,ordered⟩
      rw [hd] at product
      nlinarith only [product]
    · obtain ⟨d,hd⟩ := h
      refine ⟨d,L,?_,ordered.trans hd.le,le_rfl⟩
      rw [hd] at product
      nlinarith only [product]
  have square : 8*L^2 ≤ 49*2^i := by
    rcases split_budget_gap fac pr balance with h | h
    · nlinarith only [Nat.mul_le_mul leDiv leDiv, h]
    · nlinarith only [Nat.mul_le_mul leOther leOther, h, Nat.zero_le ((2:ℕ)^i)]
  have identity : 7*(8*L*F) = 8*L^2*R := calc
    _ = 8*L*(7*F) := by ring
    _ = _ := by rw [←product]; ring
  nlinarith only [Nat.mul_le_mul_right R square, identity]

end OMA.TernarySeedBinaryGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a s F G _ hs odd _ _ _ _ _ _ seed
  dsimp only
  intro _ low _ U V _ _ primes _ _ _ _ _ balance _ _ _ _ _ _ defect
  have near : 9*2^(F.log2+1) ≤ 10*F := by omega
  obtain ⟨L,R,Lpos,ordered,close,product⟩ :=
    OMA.TernarySeedBinaryGap.seed_factors (by omega) odd seed
  have bound := OMA.TernarySeedBinaryGap.sevenfold_seed_bound ordered product
    (fun r hr => ⟨(primes r (Finset.mem_union_left V hr)).1,
      (primes r (Finset.mem_union_left V hr)).2.1⟩) balance
  exfalso
  nlinarith only [bound, Nat.mul_le_mul_left L near,
    Nat.mul_lt_mul_of_pos_right close (by positivity : 0 < (2:ℕ)^(F.log2+1))]
