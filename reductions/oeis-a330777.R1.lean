import OMAStatements.S_oeis_a330777

namespace LucasDivisorCount
open OMA.S_oeis_a330777
open scoped goldenRatio

private theorem positive (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih jh => change 0 < lucas (n+1)+lucas n; omega

private theorem rising : StrictMono (fun n => lucas (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change lucas (n+1) < lucas (n+1)+lucas n
  exact Nat.lt_add_of_pos_right (positive n)

private theorem rise {a b : ℕ} (a1 : 1 ≤ a) (ab : a < b) : lucas a < lucas b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact rising (by omega : x < y)

private theorem gap {a b : ℕ} (ab : a+2 ≤ b) : lucas a < lucas b := by
  by_cases h : a=0
  · subst a
    rcases Nat.eq_or_lt_of_le ab with e|e
    · subst b; decide
    · exact (by decide : lucas 0 < lucas 2).trans (rise (by decide) e)
  · exact rise (by omega) (by omega)

private theorem binet (n : ℕ) : (lucas n : ℝ) = φ^n+ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simpa [lucas] using Real.goldenRatio_add_goldenConj.symm
  | more n ih jh =>
    change ((lucas (n+1)+lucas n : ℕ) : ℝ) = _
    rw [Nat.cast_add, jh, ih, pow_add φ n 2, pow_add ψ n 2, Real.goldenRatio_sq,
      Real.goldenConj_sq, pow_succ φ n, pow_succ ψ n]
    ring

private theorem odd_product (a r : ℕ) (ha : Odd a) :
    lucas a * lucas (a+r) + lucas r = lucas (a+a+r) := by
  have cross : φ^a*ψ^a = -1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ha.neg_one_pow]
  have alg : (lucas a : ℝ)*(lucas (a+r) : ℝ)+(lucas r : ℝ) = (lucas (a+a+r) : ℝ) := by
    simp only [binet, pow_add]
    linear_combination (φ^r+ψ^r)*cross
  exact_mod_cast alg

private theorem odd_mult (a k : ℕ) (ha : Odd a) : lucas a ∣ lucas ((2*k+1)*a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let r := (2*k+1)*a
    have idx : (2*(k+1)+1)*a = a+a+r := by dsimp [r];ring
    rw [idx, ←odd_product a r ha]
    exact dvd_add (dvd_mul_right _ _) ih

private theorem map_dvd {a n : ℕ} (hn : Odd n) (h : a ∣ n) : lucas a ∣ lucas n := by
  rcases h with ⟨v,rfl⟩
  have pair := Nat.odd_mul.mp hn
  obtain ⟨k,hk⟩ := pair.2
  rw [hk,mul_comm]
  exact odd_mult a k pair.1

private theorem no_product {a b m : ℕ} (ha : Odd a) (a3 : 3 ≤ a)
    (b3 : 3 ≤ b) (hab : a ≤ b) (m1 : 1 ≤ m) : lucas a * lucas b ≠ lucas m := by
  let r := b-a
  have e : a+r=b := by dsimp [r];omega
  have q := odd_product a r ha
  rw [e,show a+a+r=a+b by omega] at q
  have small := gap (show r+2 ≤ a+b-2 by dsimp [r];omega)
  have recur : lucas (a+b)=lucas (a+b-1)+lucas (a+b-2) := by
    conv_lhs => rw [show a+b=(a+b-2)+2 by omega, lucas]
    rw [show a+b-2+1=a+b-1 by omega]
  have lo : lucas (a+b-1)<lucas a*lucas b := by omega
  have hi : lucas a*lucas b<lucas (a+b) := by have := positive r;omega
  intro he
  rw [he] at lo hi
  rcases le_or_gt m (a+b-1) with left|right
  · rcases left.eq_or_lt with h|h
    · rw [h] at lo; omega
    · have := rise m1 h;omega
  · have bound : a + b ≤ m := by omega
    rcases bound.eq_or_lt with h|h
    · rw [h] at hi;omega
    · have := rise (by omega : 1≤a+b) h;omega

theorem odd_composite {n : ℕ} (h : Odd n) (n2 : 2 ≤ n) (np : ¬ n.Prime) :
    n.divisors.card < (lucas n).divisors.card := by
  obtain ⟨a,ad,a2,an⟩ := Nat.exists_dvd_of_not_prime2 n2 np
  have nz : n≠0 := by omega
  have lz : lucas n ≠ 0 := (positive n).ne'
  have odd_div (d : ℕ) (hd : d ∣ n) : Odd d := by
    obtain ⟨v,hv⟩ := hd
    exact (Nat.odd_mul.mp (hv ▸ h : Odd (d*v))).1
  have oa := odd_div a ad
  have la := map_dvd h ad
  let s := n.divisors.image lucas
  have sub : s ⊆ (lucas n).divisors := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    exact Nat.mem_divisors.mpr ⟨map_dvd h (Nat.mem_divisors.mp hd).1,lz⟩
  have fact : lucas a*(lucas n/lucas a)=lucas n := by rw [Nat.mul_comm, Nat.div_mul_cancel la]
  have extra : lucas n/lucas a ∉ s := by
    intro hx
    obtain ⟨d,hd,ed⟩ := Finset.mem_image.mp hx
    have od := odd_div d (Nat.mem_divisors.mp hd).1
    have a3 : 3≤a := by obtain ⟨k,hk⟩:=oa;omega
    by_cases d1 : d=1
    · subst d
      have one : lucas 1=1 := rfl
      rw [←ed,one,mul_one] at fact
      exact (rise (by omega) an).ne fact
    · have d3 : 3≤d := by obtain ⟨k,hk⟩:=od;omega
      rw [←ed] at fact
      rcases le_total a d with u|u
      · exact no_product oa a3 d3 u (by omega) fact
      · exact no_product (m := n) od d3 a3 u (by omega) (by simpa [mul_comm] using fact)
  have extra_mem : lucas n/lucas a ∈ (lucas n).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd la,lz⟩
  have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr ⟨_,extra_mem,extra⟩)
  have inj : Set.InjOn lucas (↑n.divisors) := by
    intro i hi j hj eq
    have ip := Nat.pos_of_mem_divisors hi
    have jp := Nat.pos_of_mem_divisors hj
    rcases lt_trichotomy i j with l|e|l
    · exact False.elim ((rise ip l).ne eq)
    · exact e
    · exact False.elim ((rise jp l).ne eq.symm)
  simpa [s,Finset.card_image_of_injOn inj] using lt

end LucasDivisorCount

namespace OMA.R_oeis_a330777_R1

open OMA.S_oeis_a330777

/-- A twice-odd composite index has a different divisor count from its Lucas number. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 2 ≤ m → ¬ m.Prime →
    (2 * m).divisors.card ≠ (lucas (2 * m)).divisors.card

/-- At indices divisible by four only the prime-times-power-of-two conclusion remains. -/
def H2 : Prop := ∀ n : ℕ, 4 ∣ n → 2 ≤ n →
    n.divisors.card = (lucas n).divisors.card →
    ∃ j p : ℕ, p.Prime ∧ n = 2 ^ j * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330777.main := by
  intro twice four n ht hn
  have eq : n.divisors.card = (lucas n).divisors.card := ht.2
  by_cases even : 2 ∣ n
  · obtain ⟨m,rfl⟩ := even
    by_cases em : 2 ∣ m
    · obtain ⟨v,rfl⟩ := em
      exact four _ ⟨v, by ring⟩ hn eq
    · have om : Odd m := Nat.odd_iff.mpr (by omega)
      by_cases m1 : m = 1
      · exact ⟨0,2,by decide,by simp [m1]⟩
      · by_cases prime : m.Prime
        · exact ⟨1,m,prime,by simp⟩
        · exact False.elim (twice m om (by omega) prime eq)
  · have odd : Odd n := Nat.odd_iff.mpr (by omega)
    by_cases prime : n.Prime
    · exact ⟨0,n,prime,by simp⟩
    · exact False.elim ((LucasDivisorCount.odd_composite odd hn prime).ne eq)

end OMA.R_oeis_a330777_R1
