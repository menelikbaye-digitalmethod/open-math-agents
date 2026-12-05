import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R2

/-- Extract the cubefree coefficient of a positive 3-full number. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n) →
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ a * x ^ 3 = n ∧
      ∀ p ∈ a.primeFactors, p ∣ x ∧ ¬ p ^ 3 ∣ a

/-- Seek a positive Pell index whose second coordinate has no prime of exponent one
outside the squarefree core. For fixed `d` the fundamental solution is unique, and the
second coordinates form a Lucas sequence. -/
def H2 : Prop :=
  ∃ d : ℕ, 1 < d ∧ Squarefree d ∧
    ∃ u : Pell.Solution₁ (4 * (d : ℤ) ^ 3), Pell.IsFundamental u ∧
      ∃ k : ℕ, 0 < k ∧
        ∀ p : ℕ, p.Prime → p ∣ (u ^ k).y.toNat → p ∣ d ∨ p ^ 2 ∣ (u ^ k).y.toNat

lemma pell_y_recurrence {D : ℤ} (u : Pell.Solution₁ D) (k : ℕ) :
    (u ^ (k + 2)).y = 2 * u.x * (u ^ (k + 1)).y - (u ^ k).y := by
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ u (k + 1), pow_succ u k]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -(u ^ k).y * u.prop

theorem cubic_normalization : H1 := by
  intro n hn hfull
  let x := Nat.floorRoot 3 n
  have hx : x ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn.ne'⟩
  obtain ⟨a, ha⟩ : x ^ 3 ∣ n := Nat.floorRoot_pow_dvd
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, hn.ne'] at ha
  refine ⟨a, x, Nat.pos_of_ne_zero ha0, Nat.pos_of_ne_zero hx, by rw [ha, mul_comm], ?_⟩
  intro p hp
  obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
  have hpn : p ∣ n := ha ▸ dvd_mul_of_dvd_right hpa (x ^ 3)
  refine ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (hfull p hpp hpn), ?_⟩
  intro h
  have hbig := (hpp.pow_dvd_iff_le_factorization ha0).mp h
  have hsum := congrArg (fun m : ℕ => m.factorization p) ha
  simp only [Nat.factorization_mul (pow_ne_zero _ hx) ha0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hsum
  have hroot : x.factorization p = n.factorization p / 3 := by
    simp [x, Nat.factorization_floorRoot, Nat.floorDiv_eq_div]
  omega

lemma full_of_cubic {a x : ℕ} (ha : a ≠ 0)
    (hs : ∀ p ∈ a.primeFactors, p ∣ x ∧ ¬ p ^ 3 ∣ a)
    {p : ℕ} (hp : p.Prime) (h : p ∣ a * x ^ 3) : p ^ 3 ∣ a * x ^ 3 := by
  have hpx : p ∣ x := (hp.dvd_mul.mp h).elim
    (fun hd => (hs p (hp.mem_primeFactors hd ha)).1) hp.dvd_of_dvd_pow
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx 3) a

lemma full_of_pell_coordinate {d t : ℕ}
    (ht : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ d ∨ p ^ 2 ∣ t)
    {p : ℕ} (hp : p.Prime) (h : p ∣ d ^ 3 * t ^ 2) : p ^ 3 ∣ d ^ 3 * t ^ 2 := by
  have hd_or_t : p ∣ d ∨ p ∣ t :=
    (hp.dvd_mul.mp h).imp hp.dvd_of_dvd_pow hp.dvd_of_dvd_pow
  rcases hd_or_t.elim Or.inl (ht p hp) with hd | ht2
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 3) _
  · have hfour : p ^ 4 ∣ t ^ 2 := by
      rw [show p ^ 4 = (p ^ 2) ^ 2 by ring]
      exact pow_dvd_pow_of_dvd ht2 2
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by decide : 3 ≤ 4)).trans hfour) _

lemma split_full {a b : ℕ} (hc : a.Coprime b)
    (h : ∀ p : ℕ, p.Prime → p ∣ a * b → p ^ 3 ∣ a * b) :
    (∀ p : ℕ, p.Prime → p ∣ a → p ^ 3 ∣ a) ∧
    (∀ p : ℕ, p.Prime → p ∣ b → p ^ 3 ∣ b) := by
  constructor
  · intro p hp hpa
    exact ((hc.coprime_dvd_left hpa).pow_left 3).dvd_mul_right.mp
      (h p hp (dvd_mul_of_dvd_left hpa b))
  · intro p hp hpb
    exact ((hc.symm.coprime_dvd_left hpb).pow_left 3).dvd_mul_left.mp
      (h p hp (dvd_mul_of_dvd_right hpb a))

lemma pell_product {d : ℕ} (hd : 1 < d) {u : Pell.Solution₁ (4 * (d : ℤ) ^ 3)}
    (hu : Pell.IsFundamental u) {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ n * (n + 1) = d ^ 3 * (u ^ k).y.toNat ^ 2 := by
  let v := u ^ k
  have hvx : 0 < v.x := Pell.Solution₁.x_pow_pos hu.x_pos k
  have hvy : 0 < v.y := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 j
  let x := v.x.toNat
  let t := v.y.toNat
  have hxc : (x : ℤ) = v.x := Int.toNat_of_nonneg hvx.le
  have htc : (t : ℤ) = v.y := Int.toNat_of_nonneg hvy.le
  have heZ : (x : ℤ) ^ 2 = 1 + 4 * (d : ℤ) ^ 3 * (t : ℤ) ^ 2 := by
    simpa only [hxc, htc] using v.prop_x
  have he : x ^ 2 = 1 + 4 * (d ^ 3 * t ^ 2) := by
    rw [← mul_assoc]
    exact_mod_cast heZ
  have htZ : (0 : ℤ) < (t : ℤ) := htc ▸ hvy
  have ht : 0 < t := by exact_mod_cast htZ
  have hx : 1 < x := by
    have hxZ : (0 : ℤ) < (x : ℤ) := hxc ▸ hvx
    have hx0 : 0 < x := by exact_mod_cast hxZ
    by_contra! h
    have hx1 : x = 1 := by omega
    rw [hx1] at he
    have hp : 0 < 4 * (d ^ 3 * t ^ 2) := by positivity
    omega
  have hodd : x % 2 = 1 := by
    by_contra hn
    have hx2 : x = 2 * (x / 2) := by omega
    have hm : x ^ 2 = 4 * (x / 2) ^ 2 := by
      conv_lhs => rw [hx2]
      ring
    omega
  let n := x / 2
  have hxn : x = 2 * n + 1 := by omega
  refine ⟨n, by omega, ?_⟩
  change n * (n + 1) = d ^ 3 * t ^ 2
  have hm : x ^ 2 = 1 + 4 * (n * (n + 1)) := by rw [hxn]; ring
  omega

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2 := by
  rintro hnormalize ⟨d, hd, _, u, hu, k, hk, ht⟩
  obtain ⟨n, hn, he⟩ := pell_product hd hu hk
  have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  obtain ⟨hnfull, hsfull⟩ := split_full hc (by rw [he]; exact fun p hp => full_of_pell_coordinate ht hp)
  obtain ⟨a, x, ha, hx, hax, hpa⟩ := hnormalize n hn hnfull
  obtain ⟨b, y, hb, hy, hby, hpb⟩ := hnormalize (n + 1) (by omega) hsfull
  have hab : a.Coprime b := (hc.coprime_dvd_left (hax ▸ dvd_mul_right a (x ^ 3))).coprime_dvd_right
    (hby ▸ dvd_mul_right b (y ^ 3))
  exact ⟨a, b, x, y, ha, hb, hx, hy, hab, hpa, hpb, by rw [hax, hby]⟩

lemma consecutive_product_not_square {n b : ℕ} (hn : 0 < n) : n * (n + 1) ≠ b ^ 2 := by
  intro he
  have hlow : n ^ 2 < n * (n + 1) := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hn
  have hhigh : n * (n + 1) < (n + 1) ^ 2 := by
    simpa [pow_two] using Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (Nat.succ_pos n)
  have hb : n < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hb' : n + 1 ≤ b := hb
  exact hhigh.not_ge (he ▸ Nat.pow_le_pow_left hb' 2)

lemma pell_core_of_full_product {n : ℕ} (hn : 0 < n)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ^ 3 ∣ n * (n + 1)) :
    ∃ d t : ℕ, 1 < d ∧ Squarefree d ∧ 0 < t ∧ n * (n + 1) = d ^ 3 * t ^ 2 ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p ∣ d ∨ p ^ 2 ∣ t := by
  let N := n * (n + 1)
  have hN : 0 < N := Nat.mul_pos hn (Nat.succ_pos n)
  obtain ⟨d, b, hd, hb, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hd1 : 1 < d := by
    by_contra! h
    have : d = 1 := by omega
    exact consecutive_product_not_square hn (by simpa [this, N] using heq.symm)
  have hdb : d ∣ b := by
    apply (Nat.factorization_le_iff_dvd hd.ne' hb.ne').mp
    intro p
    by_cases hp : p ∈ d.primeFactors
    · obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpdN : p ∣ N := heq ▸ dvd_mul_of_dvd_right hpd (b ^ 2)
      have hthree := (hpp.pow_dvd_iff_le_factorization hN.ne').mp (hf p hpp hpdN)
      rw [← heq, Nat.factorization_mul (pow_ne_zero _ hb.ne') hd.ne',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hthree
      have hle := hsq.natFactorization_le_one p
      omega
    · have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
  obtain ⟨t, ht⟩ := hdb
  have ht0 : 0 < t := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, hb.ne'] at ht
  have he : N = d ^ 3 * t ^ 2 := by rw [← heq, ht]; ring
  refine ⟨d, t, hd1, hsq, ht0, he, ?_⟩
  intro p hp hpt
  by_cases hpd : p ∣ d
  · exact Or.inl hpd
  · right
    have hpN : p ∣ N := he.symm ▸ dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) _
    have hthree := (hp.pow_dvd_iff_le_factorization hN.ne').mp (hf p hp hpN)
    rw [he, Nat.factorization_mul (pow_ne_zero _ hd.ne') (pow_ne_zero _ ht0.ne'),
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hpd] at hthree
    exact (hp.pow_dvd_iff_le_factorization ht0.ne').mpr (by omega)

theorem pell_search_of_parent (h : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2) : H2 := by
  obtain ⟨a, b, x, y, ha, hb, hx, _, _, hpa, hpb, he⟩ := h
  let n := a * x ^ 3
  have hn : 0 < n := Nat.mul_pos ha (pow_pos hx 3)
  obtain ⟨d, t, hd, hsq, ht, hprod, htp⟩ := pell_core_of_full_product hn (by
    intro p hp h
    rcases hp.dvd_mul.mp h with hleft | hright
    · exact dvd_mul_of_dvd_left (full_of_cubic ha.ne' hpa hp hleft) _
    · rw [he] at hright ⊢
      exact dvd_mul_of_dvd_right (full_of_cubic hb.ne' hpb hp hright) _)
  have hcurve : (2 * (n : ℤ) + 1) ^ 2 - (4 * (d : ℤ) ^ 3) * (t : ℤ) ^ 2 = 1 := by
    have hcast : (n : ℤ) * ((n : ℤ) + 1) = (d : ℤ) ^ 3 * (t : ℤ) ^ 2 := by exact_mod_cast hprod
    calc
      _ = 1 + 4 * ((n : ℤ) * (n + 1) - (d : ℤ) ^ 3 * (t : ℤ) ^ 2) := by ring
      _ = 1 := by rw [hcast, sub_self, mul_zero, add_zero]
  let v := Pell.Solution₁.mk (2 * (n : ℤ) + 1) (t : ℤ) hcurve
  have hvx : 1 < v.x := by
    change 1 < 2 * (n : ℤ) + 1
    omega
  have hvy : 0 < v.y := by
    change (0 : ℤ) < (t : ℤ)
    exact_mod_cast ht
  obtain ⟨u, hu⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hvx) (Pell.Solution₁.d_nonsquare_of_one_lt_x hvx)
  obtain ⟨k, hk⟩ := hu.eq_pow_of_nonneg (zero_lt_one.trans hvx) hvy.le
  have hk0 : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
    simp [hk, Pell.Solution₁.y_one] at hvy
  refine ⟨d, hd, hsq, u, hu, k, hk0, ?_⟩
  simpa [← hk, v] using htp

theorem pell_search_iff : H2 ↔ OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2 :=
  ⟨main cubic_normalization, pell_search_of_parent⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R2
