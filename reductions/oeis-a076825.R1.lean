import OMAStatements.S_oeis_a076825

namespace OMA.R_oeis_a076825_R1
open OMA.S_oeis_a076825 Filter

/-- Unbounded dyadic resets, tested two steps before a power of two. -/
def H1 : Prop := ∀ b : ℕ, ∃ j > b, j ≤ 2^(u (2^j-2) % j)

/-- The local-order sieve with a positive predecessor has sub-square-root count. -/
def H2 : Prop := ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C*(Nat.count (fun m : ℕ => Odd m ∧ 0 < u (m-1) ∧ ∀ p ∈ m.primeFactors, orderOf (2 : ZMod p) ∣ u (m-1)) x)^2 ≤ x

lemma step {m : ℕ} (hm : 2 ≤ m) : u m = 2^u (m-1) % m := by
  obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  rfl

lemma mersenne {j : ℕ} (hj : 2 ≤ j) :
    u (2^j-1) = 2^(u (2^j-2) % j) := by
  let e := u (2^j-2)
  have four : 4 ≤ 2^j := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hj
  rw [step (by omega),show 2^j-1-1=2^j-2 by omega]
  change 2^e % (2^j-1) = 2^(e%j)
  have h : 2^j ≡ 1 [MOD 2^j-1] := Nat.modEq_sub (by omega)
  have hq := (h.pow (e/j)).mul_right (2^(e%j))
  rw [← pow_mul,← pow_add,Nat.mul_comm j (e/j),Nat.div_add_mod' e j] at hq
  have hr := Nat.mod_lt e (show 0<j by omega)
  have hpow : 2^(e%j+1) ≤ 2^j := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hr
  rw [pow_succ] at hpow
  have hlt : 2^(e%j) < 2^j-1 := by omega
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hq

lemma infiniteHits (reset : H1) : (Set.ofPred (fun m : ℕ => 1 ≤ m ∧ u m = 1)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨j,hj,h⟩ := reset (b+2)
  have jb : j < 2^j := Nat.lt_two_pow_self
  have hh : j ≤ u (2^j-1) := by rwa [mersenne (by omega)]
  have zero : u (2^j)=0 := by
    rw [step (by omega),Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hh)]
  refine ⟨2^j+1,⟨by omega,?_⟩,by omega⟩
  rw [step (by omega),Nat.add_sub_cancel,zero,pow_zero,Nat.mod_eq_of_lt (by omega)]

lemma classify {m : ℕ} (hm : 3 ≤ m) (h : (fun m : ℕ => 1 ≤ m ∧ u m = 1) m) :
    (fun m : ℕ => Odd m ∧ 0 < u (m-1) ∧ ∀ p ∈ m.primeFactors, orderOf (2 : ZMod p) ∣ u (m-1)) m ∨ ∃ j : ℕ, m=2^j+1 := by
  by_cases hz : u (m-1)=0
  · right
    rw [step (by omega)] at hz
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.dvd_of_mod_eq_zero hz)
    exact ⟨j,by omega⟩
  · have eq : 2^u (m-1) ≡ 1 [MOD m] := by
      change 2^u (m-1) % m = 1%m
      rw [Nat.mod_eq_of_lt (show (1 : ℕ) < m by omega), ← step (show 2 ≤ m by omega)]
      exact h.2
    left
    refine ⟨?_,by omega,?_⟩
    · by_contra ho
      have hd : 2 ∣ m := even_iff_two_dvd.mp ((Nat.not_odd_iff_even.mp ho))
      have h2 := eq.of_dvd hd
      have z := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hz)
      change 2^u (m-1) % 2 = 1%2 at h2
      omega
    · intro p hp
      apply orderOf_dvd_of_pow_eq_one
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eq.of_dvd (Nat.dvd_of_mem_primeFactors hp))

lemma countHits (x : ℕ) : Nat.count (fun m : ℕ => 1 ≤ m ∧ u m = 1) x ≤ Nat.count (fun m : ℕ => Odd m ∧ 0 < u (m-1) ∧ ∀ p ∈ m.primeFactors, orderOf (2 : ZMod p) ∣ u (m-1)) x + (Nat.log 2 x+4) := by
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  let S := (Finset.range x).filter (fun m : ℕ => Odd m ∧ 0 < u (m-1) ∧ ∀ p ∈ m.primeFactors, orderOf (2 : ZMod p) ∣ u (m-1))
  let P := (Finset.range (Nat.log 2 x+1)).image (fun j : ℕ => 2^j+1)
  have sub : (Finset.range x).filter (fun m : ℕ => 1 ≤ m ∧ u m = 1) ⊆ S ∪ P ∪ Finset.range 3 := by
    intro m hm
    obtain ⟨mx,mh⟩ := Finset.mem_filter.mp hm
    have lt := Finset.mem_range.mp mx
    by_cases sm : m<3
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr sm)
    apply Finset.mem_union_left
    rcases classify (by omega) mh with hg | ⟨j,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mx,hg⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by omega))),rfl⟩
  have hp : P.card ≤ Nat.log 2 x+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have ht := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le S P
  change _ ≤ S.card+_
  simp only [Finset.card_range] at ht
  omega

lemma cubeBound {j : ℕ} (hj : 10 ≤ j) : j^3 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    have aux : (k+1)^3 ≤ 2*k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk, Nat.mul_le_mul_right k hk]
    omega

lemma sparseHits (sieve : H2) (C : ℕ) : ∃ X, ∀ x ≥ X, C*(Nat.count (fun m : ℕ => 1 ≤ m ∧ u m = 1) x)^2 ≤ x := by
  obtain ⟨X,hX⟩ := sieve (4*C)
  refine ⟨max X (2^(max 10 (16*C))),?_⟩
  intro x hx
  let l := Nat.log 2 x
  have hx' : 2^(max 10 (16*C)) ≤ x := (le_max_right ..).trans hx
  have hl : max 10 (16*C) ≤ l := Nat.le_log_of_pow_le (by decide) hx'
  have lp : 2^l ≤ x := Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos (max 10 (16*C)); omega)
  let good := (fun m : ℕ => Odd m ∧ 0 < u (m-1) ∧ ∀ p ∈ m.primeFactors, orderOf (2 : ZMod p) ∣ u (m-1))
  have a := hX x ((le_max_left ..).trans hx)
  have b : 4*C*(l+4)^2 ≤ x := calc
    _ ≤ 4*C*(2*l)^2 := by gcongr; omega
    _ = 16*C*l^2 := by ring
    _ ≤ l*l^2 := Nat.mul_le_mul_right _ (by omega)
    _ = l^3 := by ring
    _ ≤ 2^l := cubeBound (by omega)
    _ ≤ x := lp
  have hh : Nat.count (fun m : ℕ => 1 ≤ m ∧ u m = 1) x ≤ Nat.count good x + (l+4) := countHits x
  rcases le_total (Nat.count good x) (l+4) with small | big
  · calc
      _ ≤ C*(2*(l+4))^2 := by gcongr; omega
      _ = 4*C*(l+4)^2 := by ring
      _ ≤ x := b
  · calc
      _ ≤ C*(2*Nat.count good x)^2 := by gcongr; omega
      _ = 4*C*(Nat.count good x)^2 := by ring
      _ ≤ x := a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076825.main := by
  intro reset sieve
  apply tendsto_atTop.2
  intro b
  obtain ⟨C,hC⟩ := exists_nat_gt b
  obtain ⟨X,hX⟩ := sparseHits sieve (C+1)
  filter_upwards [eventually_ge_atTop (max 1 X)] with n hn
  have hn' : 0<n := by omega
  have cnt : Nat.count (fun m : ℕ => 1 ≤ m ∧ u m = 1) (a n+1)=n := by
    simpa [a, Nat.sub_add_cancel (show 1≤n by omega)] using
      Nat.count_nth_succ_of_infinite (infiniteHits reset) (n-1)
  have le : n ≤ a n+1 := by
    have hc := Nat.count_le (fun m : ℕ => 1 ≤ m ∧ u m = 1) (n := a n+1)
    omega
  have bound := hX (a n+1) (by omega)
  rw [cnt, Nat.add_mul,one_mul] at bound
  have sq : 0<n^2 := by positivity
  have final : C*n^2 ≤ a n := by omega
  apply hC.le.trans
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  exact_mod_cast final

end OMA.R_oeis_a076825_R1
