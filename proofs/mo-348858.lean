import OMAStatements.S_mo_348858
/- Pierre, December 21, 2019, proposed primality and a different argument in the question. The coefficient proof and Lean formalization here are this submission’s own. Credit: @Aryan-Poonacha -/
namespace L2S348858
open MvPowerSeries
def Good (p : ℕ) (d : ℕ →₀ ℕ) : Prop := ∀ i, d i < p ^ (i+1)
variable {K : Type*} [Field K]
def box (p : ℕ) : Ideal (MvPowerSeries ℕ K) where
  carrier := {f | ∀ d, Good p d → coeff d f = 0}
  zero_mem' := by simp
  add_mem' ha hb d hd := by rw [map_add, ha d hd, hb d hd, add_zero]
  smul_mem' a b hb d hd := by
    classical
    change coeff d (a*b) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have he : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hv : v ≤ d := he ▸ le_add_self
    rw [hb v (fun i => lt_of_le_of_lt (hv i) (hd i)), mul_zero]

theorem span_box (p : ℕ) :
    Ideal.span {f : MvPowerSeries ℕ K | ∀ d : ℕ →₀ ℕ, (∀ i, d i < p^(i+1)) → f d = 0} =
      box p := by
  exact Ideal.span_eq (box (K := K) p)
end L2S348858

namespace L2S348858
open MvPowerSeries
theorem pow_exponents {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 2 < p)
    (b : MvPowerSeries ℕ K) (k : ℕ) (d : ℕ →₀ ℕ) (hd : coeff d (b^(p^k)) ≠ 0) (i : ℕ) :
    p^k ∣ d i := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le K p (by omega)⟩
  by_contra h
  have hpn : p ≠ 0 := by omega
  rw [← map_iterateFrobenius_expand p hpn b k, coeff_map,
    coeff_expand_of_not_dvd (p^k) (pow_ne_zero _ hpn) b h, map_zero] at hd
  exact hd rfl
end L2S348858

namespace L2S348858
open MvPowerSeries
variable {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 2 < p)

include hp in
theorem primary_step (a b : MvPowerSeries ℕ K) (hab : a*b ∈ box p) (ha : a ∉ box p) :
    b ∈ (box p).radical := by
  classical
  change ¬ ∀ d, Good p d → coeff d a = 0 at ha
  push Not at ha
  obtain ⟨u,hu,hau⟩ := ha
  let k := u.support.sup (fun i => i+1)
  let q := p^k
  have hq : 0 < q := pow_pos (by omega : 0 < p) _
  refine ⟨q, ?_⟩
  by_contra notmem
  change ¬ ∀ v, Good p v → coeff v (b^q) = 0 at notmem
  push Not at notmem
  obtain ⟨v,hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun v => Good p v ∧ coeff v (b^q) ≠ 0) notmem
  obtain ⟨⟨hv,hbv⟩,hmin⟩ := minimal_iff.mp hmin
  have vanish : ∀ (z : ℕ →₀ ℕ), Good p z → coeff z (b^q) ≠ 0 →
      ∀ i, u i ≠ 0 → z i = 0 := by
    intro z hz hn i hi
    have hib : i+1 ≤ k := Finset.le_sup (f := fun i => i+1) (Finsupp.mem_support_iff.mpr hi)
    have hsmall : z i < q := lt_of_lt_of_le (hz i) (Nat.pow_le_pow_right (by omega) hib)
    have hdiv := pow_exponents p hp b k z hn i
    by_contra h
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hsmall) hdiv
  have huv : Good p (u+v) := by
    intro i
    by_cases h : u i = 0
    · simpa [Finsupp.add_apply,h] using hv i
    · simpa [Finsupp.add_apply,vanish v hv hbv i h] using hu i
  have hmul : a*b^q ∈ box p := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [ht, pow_succ', ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hab
  have hz : coeff (u+v) (a*b^q) = 0 := hmul _ huv
  rw [coeff_mul, Finset.sum_eq_single (u,v)] at hz
  · exact (mul_ne_zero hau hbv) hz
  · rintro ⟨w,z⟩ hmem hne
    change coeff w a * coeff z (b^q) = 0
    by_cases hn : coeff z (b^q) = 0
    · simp [hn]
    have he : w+z=u+v := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have hle : z ≤ u+v := he ▸ le_add_self
    have hgood : Good p z := fun i => lt_of_le_of_lt (hle i) (huv i)
    have hzv : z ≤ v := by
      intro i
      by_cases hi : u i = 0
      · simpa [Finsupp.add_apply,hi] using hle i
      · simp [vanish z hgood hn i hi]
    obtain rfl : v = z := hmin ⟨hgood, hn⟩ hzv
    obtain rfl : w = u := add_right_cancel he
    exact (hne rfl).elim
  · simp
end L2S348858

open L2S348858
theorem OMA.solution : type_of% @OMA.S_mo_348858.main := by
  intro K _ p _ hp
  rw [span_box]
  constructor
  · intro htop
    have h := Ideal.radical_eq_top.mp htop
    have hone : (1 : MvPowerSeries ℕ K) ∈ box p := h.symm ▸ Submodule.mem_top
    have hz := hone 0 (fun i => by simpa using pow_pos (by omega : 0 < p) (i+1))
    simpa [MvPowerSeries.coeff_one] using hz
  · intro x y hxy
    obtain ⟨n, hn⟩ := hxy
    rw [mul_pow] at hn
    by_cases hx : x^n ∈ box p
    · exact Or.inl ⟨n,hx⟩
    · exact Or.inr (Ideal.mem_radical_of_pow_mem (primary_step p hp _ _ hn hx))
