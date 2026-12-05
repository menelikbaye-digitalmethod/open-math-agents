import OMAReductions.R_oeis_a087664_R1_H2_R1

/-!
Approximate squaring on quarter-integers. The odd residue itinerary of a
positive numerator cannot be periodic before it reaches an even numerator:
agreement of k symbols determines k base-four digits of the start. This
reduces the 24 assigned arithmetic progressions to six.
-/
namespace QuarterRigidity

lemma Fmono : Monotone (fun x : ℕ => x*(x/4)) := fun _ _ h => Nat.mul_le_mul h (Nat.div_le_div_right h)

lemma lift_dvd (x y k : ℕ) (hxy : x ≤ y) (hr : x % 4 = y % 4) (hodd : Odd x)
    (h : 4^k ∣ (fun x : ℕ => x*(x/4)) y - (fun x : ℕ => x*(x/4)) x) : 4^(k+1) ∣ y-x := by
  let u := (y-x)/4
  have hy : y=x+4*u := by dsimp [u]; omega
  have hdiv : y/4 = x/4 + u := by omega
  have eq : (fun x : ℕ => x*(x/4)) y - (fun x : ℕ => x*(x/4)) x = u * (y+4*(x/4)) := by
    change y*(y/4) - x*(x/4) = _
    apply Nat.sub_eq_of_eq_add
    rw [hdiv, hy]
    ring
  rw [eq] at h
  have h2 : Nat.Coprime 2 (y+4*(x/4)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨z,hz⟩ := hodd; omega)
  have hc : Nat.Coprime (4^k) (y+4*(x/4)) := by
    simpa only [pow_mul, Nat.reducePow] using h2.pow_left (2*k)
  obtain ⟨z,hz⟩ := hc.dvd_of_dvd_mul_right h
  refine ⟨z,?_⟩
  have hsub : y-x=4*u := by omega
  rw [hsub, hz, pow_succ]; ring

/-- A prefix of k odd residues modulo four determines the initial numerator modulo 4^k. -/
theorem same_prefix (x y k : ℕ) (hxy : x ≤ y)
    (h : ∀ i < k, ((fun x : ℕ => x*(x/4))^[i] x)%4 = ((fun x : ℕ => x*(x/4))^[i] y)%4 ∧ Odd ((fun x : ℕ => x*(x/4))^[i] x)) :
    4^k ∣ y-x := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h0 := h 0 (by omega)
    apply lift_dvd x y k hxy h0.1 h0.2
    apply ih ((fun x : ℕ => x*(x/4)) x) ((fun x : ℕ => x*(x/4)) y) (Fmono hxy)
    intro i hi
    simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)

lemma iterate_increases {n : ℕ} (hn : 8 ≤ n) : StrictMono (fun i : ℕ => (fun x : ℕ => x*(x/4))^[i] n) := by
  have hg (x : ℕ) (hx : 8 ≤ x) : x < (fun x : ℕ => x*(x/4)) x := by
    have hp : 2 ≤ x/4 := by omega
    change x < x*(x/4)
    have := Nat.mul_le_mul_left x hp; omega
  have hbig : ∀ i, 8 ≤ (fun x : ℕ => x*(x/4))^[i] n := by
    intro i
    induction i with
    | zero => exact hn
    | succ i ih => rw [Function.iterate_succ_apply']; exact le_trans ih (hg _ ih).le
  apply strictMono_nat_of_lt_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact hg _ (hbig i)

theorem odd_aperiodic {n : ℕ} (hn : 8 ≤ n) (h : ∀ i, Odd ((fun x : ℕ => x*(x/4))^[i] n))
    (t p : ℕ) (hp : 0 < p) : ∃ i, ((fun x : ℕ => x*(x/4))^[t+i] n)%4 ≠ ((fun x : ℕ => x*(x/4))^[t+p+i] n)%4 := by
  by_contra! hper
  let x := (fun x : ℕ => x*(x/4))^[t] n
  let y := (fun x : ℕ => x*(x/4))^[t+p] n
  have hxy : x < y := iterate_increases hn (by omega : t<t+p)
  have H (k : ℕ) : 4^k ∣ y-x := by
    apply same_prefix x y k hxy.le
    intro i _
    change ((fun x : ℕ => x*(x/4))^[i] ((fun x : ℕ => x*(x/4))^[t] n))%4 = ((fun x : ℕ => x*(x/4))^[i] ((fun x : ℕ => x*(x/4))^[t+p] n))%4 ∧ Odd ((fun x : ℕ => x*(x/4))^[i] ((fun x : ℕ => x*(x/4))^[t] n))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    simpa only [add_comm i t, add_comm i (t+p)] using And.intro (hper i) (h (t+i))
  have hsmall := Nat.le_of_dvd (show 0<y-x by omega) (H (y-x))
  have hlarge := Nat.lt_pow_self (n := y-x) (by decide : 1 < 4)
  omega
end QuarterRigidity

namespace OMA.R_oeis_a087664_R1_H2_R1_H2_R1

-- Half-integer proof as in the merged A087664.R1.H1 in PR #36249, following PR #26706.
/-!
Even starts of the floor recurrence in OEIS A087664.
The half-integer descent follows the proof in PR #26706.
-/

open OMA.S_oeis_a087664

private theorem floor_half (t : ℕ) : ⌊(t : ℚ) + 1 / 2⌋ = (t : ℤ) := by
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  constructor <;> linarith

private theorem descent (j u : ℕ) (odd : Odd u) :
    ∃ k : ℕ, ∃ m : ℤ, ((fun x : ℚ => x*(Int.floor x : ℚ))^[k]) (((2 ^ j * u + 1 : ℕ) : ℚ) + 1 / 2) = (m : ℚ) := by
  induction j generalizing u with
  | zero =>
    obtain ⟨v, rfl⟩ := odd
    refine ⟨1, (v + 1 : ℤ) * (4 * v + 5), ?_⟩
    rw [Function.iterate_one, floor_half]
    push_cast
    ring
  | succ j ih =>
    let s := 2 ^ j * u
    have oddFactor : Odd (4 * s + 5) := ⟨2 * s + 2, by omega⟩
    obtain ⟨k, m, hm⟩ := ih (u * (4 * s + 5)) (odd.mul oddFactor)
    refine ⟨k + 1, m, ?_⟩
    rw [Function.iterate_succ_apply, ← hm]
    congr 1
    rw [floor_half, pow_succ]
    dsimp [s]
    push_cast
    ring

private theorem orbit (n k : ℕ) : b n k = ((fun x : ℚ => x*(Int.floor x : ℚ))^[k]) ((n : ℚ) / 4) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (fun x : ℚ => x*(Int.floor x : ℚ)) (b n k) = _
    rw [ih]

private theorem evenCase : OMA.R_oeis_a087664_R1.H1 := by
  intro n hn he
  obtain ⟨a, ha⟩ := he
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' a
  · refine ⟨0, (t : ℤ), ?_⟩
    rw [orbit, Function.iterate_zero_apply, show n = 4 * t by omega]
    push_cast
    ring
  · obtain ⟨j, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd (show t - 1 ≠ 0 by omega)
    obtain ⟨k, m, hm⟩ := descent j u hu
    refine ⟨k, m, ?_⟩
    rw [orbit, ← hm, show 2 ^ j * u + 1 = t by omega, show n = 4 * t + 2 by omega]
    congr 1
    push_cast
    ring

open OMA.S_oeis_a087664 QuarterRigidity
open OMA.R_oeis_a087664_R1_H2_R1 (b_eq iter_congr)

private theorem even_iterate {n : ℕ} (hn : 8 ≤ n) (j : ℕ) (he : Even ((fun x : ℕ => x*(x/4))^[j] n)) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  have hn' : 8 ≤ (fun x : ℕ => x*(x/4))^[j] n := hn.trans ((iterate_increases hn).monotone (Nat.zero_le j))
  obtain ⟨k,m,hm⟩ := evenCase _ hn' he
  refine ⟨k+j,m,?_⟩
  rw [b_eq] at hm ⊢
  change (((fun x : ℕ => x*(x/4))^[k] ((fun x : ℕ => x*(x/4))^[j] n) : ℕ) : ℚ) / 4 = (m : ℚ) at hm
  change (((fun x : ℕ => x*(x/4))^[k+j] n : ℕ) : ℚ) / 4 = (m : ℚ)
  rw [Function.iterate_add_apply]
  exact hm

theorem reaches_iff_periodic {n : ℕ} (hn : 8 ≤ n) :
    (∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)) ↔ (∃ t p : ℕ, 0 < p ∧ ∀ i : ℕ, ((fun x : ℕ => x*(x/4))^[t+i] n)%4 = ((fun x : ℕ => x*(x/4))^[t+p+i] n)%4) := by
  constructor
  · rintro ⟨k,m,hm⟩
    rw [b_eq] at hm
    change (((fun x : ℕ => x*(x/4))^[k] n : ℕ) : ℚ) / 4 = m at hm
    have hz : (((fun x : ℕ => x*(x/4))^[k] n : ℕ) : ℤ) = m*4 := by exact_mod_cast (div_eq_iff (by norm_num : (4:ℚ) ≠ 0)).mp hm
    have hdiv : 4 ∣ (fun x : ℕ => x*(x/4))^[k] n := by omega
    have stays (i : ℕ) : 4 ∣ (fun x : ℕ => x*(x/4))^[i] ((fun x : ℕ => x*(x/4))^[k] n) := by
      induction i with
      | zero => exact hdiv
      | succ i ih =>
        rw [Function.iterate_succ_apply']; exact dvd_mul_of_dvd_left ih _
    refine ⟨k,1,by omega,fun i => ?_⟩
    have ha := Nat.mod_eq_zero_of_dvd (stays i)
    have hb := Nat.mod_eq_zero_of_dvd (stays (i+1))
    rw [←Function.iterate_add_apply] at ha hb
    simpa only [show k+i=i+k by omega,show k+1+i=i+1+k by omega] using ha.trans hb.symm
  · rintro ⟨t,p,hp,word⟩
    by_contra hnone
    have oddAll (k : ℕ) : Odd ((fun x : ℕ => x*(x/4))^[k] n) := by
      rcases Nat.even_or_odd ((fun x : ℕ => x*(x/4))^[k] n) with he | ho
      · exact (hnone (even_iterate hn k he)).elim
      · exact ho
    obtain ⟨i, hi⟩ := odd_aperiodic hn oddAll t p hp
    exact hi (word i)

set_option maxRecDepth 60000 in
private lemma cover : ∀ r : Fin 1024,
    r.val ∈ ([237,261,269,271,285,287,293,295,301,311,325,331,335,345,357,389,391,397,399,421,429,431,459,469] : List ℕ) →
    r.val ∈ ([301,397] : List ℕ) ∨ r.val ∈ ([269,293,421,431] : List ℕ) ∨
    ((fun x : ℕ => x*(x/4))^[4] r.val)%2 = 0 := by decide

/-- The two residual classes whose fourth numerator is 1 modulo four. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n%1024 ∈ ([301,397] : List ℕ) → (∃ t p : ℕ, 0 < p ∧ ∀ i : ℕ, ((fun x : ℕ => x*(x/4))^[t+i] n)%4 = ((fun x : ℕ => x*(x/4))^[t+p+i] n)%4)

/-- The four residual classes whose fourth numerator is 3 modulo four. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n%1024 ∈ ([269,293,421,431] : List ℕ) → (∃ t p : ℕ, 0 < p ∧ ∀ i : ℕ, ((fun x : ℕ => x*(x/4))^[t+i] n)%4 = ((fun x : ℕ => x*(x/4))^[t+p+i] n)%4)

theorem main : H1 → H2 → OMA.R_oeis_a087664_R1_H2_R1.H2 := by
  intro h1 h2 n hn hr
  let r : Fin 1024 := ⟨n%1024, Nat.mod_lt _ (by decide)⟩
  rcases cover r hr with ha | hb | hs
  · exact (reaches_iff_periodic hn).mpr (h1 n hn ha)
  · exact (reaches_iff_periodic hn).mpr (h2 n hn hb)
  · have e := iter_congr 4 1 n r.val (by dsimp [r]; omega)
    have he : ((fun x : ℕ => x*(x/4))^[4] n)%2 = 0 := e.trans hs
    apply even_iterate hn 4
    exact Nat.even_iff.mpr he

end OMA.R_oeis_a087664_R1_H2_R1_H2_R1
