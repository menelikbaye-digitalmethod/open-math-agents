import OMAStatements.S_oeis_a329649

-- Credit: @Jakeybakeypants

namespace OEISA329649Proof

open OMA.S_oeis_a329649 Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Prime discriminants, fundamental discriminants, and `kron` -/

private def kron (d : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else kronecker d n

private lemma sum_zmod_eq_sum_range {α : Type*} [AddCommMonoid α] (m : ℕ) [NeZero m]
    (f : ℕ → α) : ∑ x : ZMod m, f x.val = ∑ a ∈ range m, f a := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => exact Fin.sum_univ_eq_sum_range f (k + 1)

private lemma kron_one_left (n : ℕ) (hn : 0 < n) : kron 1 n = 1 := by
  unfold kron kronecker
  rw [if_neg hn.ne', show kron2 1 = 1 by decide, one_pow, one_mul, jacobiSym.one_left]

private lemma neg_ite_mul_right {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (if x < 0 ∧ y < 0 then (-1 : ℤ) else 1) * (if x < 0 ∧ z < 0 then -1 else 1) =
      if x < 0 ∧ y * z < 0 then -1 else 1 := by
  rcases lt_or_gt_of_ne hx with hxn | hxp <;>
  rcases lt_or_gt_of_ne hy with hyn | hyp <;>
  rcases lt_or_gt_of_ne hz with hzn | hzp
  · have hmul : 0 < y * z := mul_pos_of_neg_of_neg hyn hzn
    simp [hxn, hyn, hzn, not_lt.mpr hmul.le]
  · have hmul : y * z < 0 := mul_neg_of_neg_of_pos hyn hzp
    simp [hxn, hyn, not_lt.mpr hzp.le, hmul]
  · have hmul : y * z < 0 := mul_neg_of_pos_of_neg hyp hzn
    simp [hxn, not_lt.mpr hyp.le, hzn, hmul]
  · have hmul : 0 < y * z := mul_pos hyp hzp
    simp [hxn, not_lt.mpr hyp.le, not_lt.mpr hzp.le, not_lt.mpr hmul.le]
  · simp [not_lt.mpr hxp.le]
  · simp [not_lt.mpr hxp.le]
  · simp [not_lt.mpr hxp.le]
  · simp [not_lt.mpr hxp.le]

private lemma neg_ite_mul_left {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (if x < 0 ∧ z < 0 then (-1 : ℤ) else 1) * (if y < 0 ∧ z < 0 then -1 else 1) =
      if x * y < 0 ∧ z < 0 then -1 else 1 := by
  simpa only [and_comm] using neg_ite_mul_right hz hx hy

private def IsPrimeDisc (d : ℤ) : Prop :=
  d = -4 ∨ d = 8 ∨ d = -8 ∨
  (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ d = (p : ℤ)) ∨
  (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = -(p : ℤ))

private def IsFundSigned (d : ℤ) : Prop :=
  (d % 4 = 1 ∧ Squarefree d.natAbs) ∨
  (∃ m : ℤ, d = 4 * m ∧ Squarefree m.natAbs ∧ (m % 4 = 2 ∨ m % 4 = 3))

private lemma isFundSigned_mod4 {d : ℤ} (hd : IsFundSigned d) : d % 4 = 0 ∨ d % 4 = 1 := by
  rcases hd with ⟨h1, _⟩ | ⟨m, rfl, _, _⟩
  · exact Or.inr h1
  · exact Or.inl (by omega)

private lemma isFundSigned_ne_zero {d : ℤ} (hd : IsFundSigned d) : d ≠ 0 := by
  rcases hd with ⟨h1, _⟩ | ⟨m, rfl, _, hm⟩
  · intro h; subst h; omega
  · intro h; have : m = 0 := by omega
    subst this; omega

private lemma isFundSigned_of_isFundamental {D : ℕ} (hD : IsFundamental D) :
    IsFundSigned (D : ℤ) := by
  rcases hD with ⟨h1, hsq⟩ | ⟨m, rfl, hsq, hm⟩
  · left; exact ⟨by omega, by simpa using hsq⟩
  · right; refine ⟨(m : ℤ), by push_cast; ring, by simpa using hsq, by omega⟩

private lemma isPrimeDisc_isFundSigned {d : ℤ} (hd : IsPrimeDisc d) : IsFundSigned d := by
  rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
  · right; exact ⟨-1, rfl, by simp, Or.inr (by decide)⟩
  · right; exact ⟨2, rfl, by simpa using Nat.prime_two.squarefree, Or.inl (by decide)⟩
  · right; exact ⟨-2, rfl, by simpa using Nat.prime_two.squarefree, Or.inl (by decide)⟩
  · left; exact ⟨by omega, by simpa using hp.squarefree⟩
  · left; exact ⟨by omega, by simpa using hp.squarefree⟩

private lemma isPrimeDisc_natAbs_gt_one {d : ℤ} (hd : IsPrimeDisc d) : 1 < d.natAbs := by
  rcases hd with rfl | rfl | rfl | ⟨p, hp, _, rfl⟩ | ⟨p, hp, _, rfl⟩
  · decide
  · decide
  · decide
  · simpa using hp.one_lt
  · simpa using hp.one_lt

private lemma isFundSigned_one_or_split {d : ℤ} (hd : IsFundSigned d) :
    d = 1 ∨ ∃ d₁ d₂ : ℤ, IsPrimeDisc d₁ ∧ IsFundSigned d₂ ∧
      d = d₁ * d₂ ∧ d₁.natAbs.Coprime d₂.natAbs ∧ d₂.natAbs < d.natAbs := by
  by_cases h1 : d.natAbs ≤ 1
  · left
    have hne := isFundSigned_ne_zero hd
    rcases hd with ⟨hm, _⟩ | ⟨m, rfl, _, _⟩
    · omega
    · omega
  · right
    have hgt1 : 1 < d.natAbs := by omega
    rcases hd with ⟨hmod, hsq⟩ | ⟨m, rfl, hsq, hm⟩
    · set p := d.natAbs.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_abs : p ∣ d.natAbs := Nat.minFac_dvd d.natAbs
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · have : 2 ∣ d.natAbs := h2 ▸ hp_dvd_abs
          omega
        · exact hodd
      have hp_dvd_d : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd_abs
      obtain ⟨q, hq⟩ := hp_dvd_d
      have hq_abs : d.natAbs = p * q.natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      have hcop : p.Coprime q.natAbs := by
        refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hsqp : p * p ∣ d.natAbs := by
          rw [hq_abs]; exact mul_dvd_mul_left p hdvd
        exact hp.not_isUnit (hsq p hsqp)
      have hsq_q : Squarefree q.natAbs := by
        rw [hq_abs] at hsq
        exact hsq.of_mul_right
      have hlt : q.natAbs < d.natAbs := by
        have hq_pos : 0 < q.natAbs := by
          have hne := isFundSigned_ne_zero (Or.inl ⟨hmod, hsq⟩)
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [hq, Int.natAbs_eq_zero.mp h0, mul_zero] at hne; exact hne rfl
        calc q.natAbs = 1 * q.natAbs := (one_mul _).symm
          _ < p * q.natAbs := Nat.mul_lt_mul_of_pos_right hp.one_lt hq_pos
          _ = d.natAbs := hq_abs.symm
      by_cases hp4 : p % 4 = 1
      · refine ⟨(p : ℤ), q, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hp4, rfl⟩))),
          Or.inl ⟨?_, hsq_q⟩, hq, by simpa using hcop, hlt⟩
        have : (p : ℤ) % 4 = 1 := by omega
        have hmul : ((p : ℤ) * q) % 4 = 1 := hq ▸ hmod
        rw [Int.mul_emod, this] at hmul
        omega
      · have hp43 : p % 4 = 3 := by omega
        refine ⟨-(p : ℤ), -q, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hp43, rfl⟩))),
          Or.inl ⟨?_, by simpa using hsq_q⟩, by rw [hq]; ring,
          by simpa using hcop, by simpa using hlt⟩
        have : (-(p : ℤ)) % 4 = 1 := by omega
        have hmul : (-(p : ℤ) * (-q)) % 4 = 1 := by rw [neg_mul_neg, ← hq]; exact hmod
        rw [Int.mul_emod, this] at hmul
        omega
    · have hm_ne : m ≠ 0 := by intro h0; subst h0; omega
      have hm_abs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
      rcases hm with hm2 | hm3
      · have h2_dvd_m : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
        obtain ⟨k, hk⟩ := h2_dvd_m
        have hk_abs : m.natAbs = 2 * k.natAbs := by rw [hk, Int.natAbs_mul]; rfl
        have hk_odd : ¬ 2 ∣ k.natAbs := by
          intro h2k
          have h4 : 2 * 2 ∣ m.natAbs := by rw [hk_abs]; exact mul_dvd_mul_left 2 h2k
          exact Nat.prime_two.not_isUnit (hsq 2 h4)
        have hsq_k : Squarefree k.natAbs := (hk_abs ▸ hsq).of_mul_right
        have hcop8 : (8 : ℕ).Coprime k.natAbs :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd).pow_left 3
        have hlt : k.natAbs < (4 * m).natAbs := by
          rw [Int.natAbs_mul, hk_abs]; change k.natAbs < 4 * (2 * k.natAbs); omega
        have hk_mod : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases hk_mod with hk1 | hk3
        · refine ⟨8, k, Or.inr (Or.inl rfl), Or.inl ⟨hk1, hsq_k⟩,
            by rw [hk]; ring, by simpa using hcop8, hlt⟩
        · refine ⟨-8, -k, Or.inr (Or.inr (Or.inl rfl)),
            Or.inl ⟨by omega, by simpa using hsq_k⟩,
            by rw [hk]; ring, by simpa using hcop8, by simpa using hlt⟩
      · have hm_odd : ¬ 2 ∣ m.natAbs := by omega
        have hcop4 : (4 : ℕ).Coprime m.natAbs :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left 2
        have hlt : (-m).natAbs < (4 * m).natAbs := by
          rw [Int.natAbs_neg, Int.natAbs_mul]; change m.natAbs < 4 * m.natAbs; omega
        refine ⟨-4, -m, Or.inl rfl, Or.inl ⟨by omega, by simpa using hsq⟩,
          by ring, by simpa using hcop4, hlt⟩

private lemma kron2_mul {d₁ d₂ : ℤ} (h₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (h₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) :
    kron2 (d₁ * d₂) = kron2 d₁ * kron2 d₂ := by
  unfold kron2
  have hm : (d₁ * d₂) % 8 = (d₁ % 8 * (d₂ % 8)) % 8 := Int.mul_emod d₁ d₂ 8
  have hm2 : (d₁ * d₂) % 2 = (d₁ % 2 * (d₂ % 2)) % 2 := Int.mul_emod d₁ d₂ 2
  have h1r : d₁ % 8 = 0 ∨ d₁ % 8 = 1 ∨ d₁ % 8 = 4 ∨ d₁ % 8 = 5 := by omega
  have h2r : d₂ % 8 = 0 ∨ d₂ % 8 = 1 ∨ d₂ % 8 = 4 ∨ d₂ % 8 = 5 := by omega
  rcases h1r with h1 | h1 | h1 | h1 <;> rcases h2r with h2 | h2 | h2 | h2 <;>
    (have h1_2 : d₁ % 2 = (d₁ % 8) % 2 := by omega;
     have h2_2 : d₂ % 2 = (d₂ % 8) % 2 := by omega;
     simp only [hm, hm2, h1_2, h2_2, h1, h2]; norm_num)

private lemma kronecker_mul_left {d₁ d₂ : ℤ} (h₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (h₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (n : ℕ) :
    kronecker (d₁ * d₂) n = kronecker d₁ n * kronecker d₂ n := by
  unfold kronecker
  rw [kron2_mul h₁ h₂, mul_pow, jacobiSym.mul_left]
  ring

private lemma kron_mul_left {d₁ d₂ : ℤ} (h₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (h₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (n : ℕ) :
    kron (d₁ * d₂) n = kron d₁ n * kron d₂ n := by
  unfold kron
  split_ifs with h
  · simp
  · exact kronecker_mul_left h₁ h₂ n

private lemma kronecker_mul_right {d : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    kronecker d (m * n) = kronecker d m * kronecker d n := by
  unfold kronecker
  have hv : (m * n).factorization 2 = m.factorization 2 + n.factorization 2 := by
    rw [Nat.factorization_mul hm.ne' hn.ne']; rfl
  have hm_div : 2 ^ m.factorization 2 ∣ m := Nat.ordProj_dvd m 2
  have hn_div : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hodd : m * n / 2 ^ (m * n).factorization 2 =
      (m / 2 ^ m.factorization 2) * (n / 2 ^ n.factorization 2) := by
    rw [hv, pow_add]
    have hpos : 0 < 2 ^ m.factorization 2 * 2 ^ n.factorization 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [Nat.mul_div_cancel' (mul_dvd_mul hm_div hn_div)]
    symm
    calc 2 ^ m.factorization 2 * 2 ^ n.factorization 2 *
          (m / 2 ^ m.factorization 2 * (n / 2 ^ n.factorization 2))
        = (2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2)) *
          (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by ring
      _ = m * n := by rw [Nat.mul_div_cancel' hm_div, Nat.mul_div_cancel' hn_div]
  have hm_odd_ne : m / 2 ^ m.factorization 2 ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hm_div; rw [h0, mul_zero] at this; omega
  have hn_odd_ne : n / 2 ^ n.factorization 2 ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hn_div; rw [h0, mul_zero] at this; omega
  rw [hodd, hv, pow_add, jacobiSym.mul_right' d hm_odd_ne hn_odd_ne]
  ring

private lemma kron_mul_right (d : ℤ) (m n : ℕ) :
    kron d (m * n) = kron d m * kron d n := by
  by_cases hm : m = 0
  · subst hm; simp [kron]
  · by_cases hn : n = 0
    · subst hn; simp [kron]
    · unfold kron
      rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn]
      exact kronecker_mul_right (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)

private lemma kron_one (d : ℤ) : kron d 1 = 1 := by
  simp [kron, kronecker]

private lemma kron_prime_pos {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    kron (p : ℤ) n = jacobiSym (n : ℤ) p := by
  by_cases hn : n = 0
  · subst hn; simp [kron, jacobiSym.zero_left hp.one_lt]
  · unfold kron kronecker
    rw [if_neg hn]
    set v := n.factorization 2
    set m := n / 2 ^ v
    have hmn : 2 ^ v * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    have hm_odd : Odd m := by
      have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
      exact Nat.odd_iff.mpr (by omega)
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hk2 : kron2 (p : ℤ) = jacobiSym 2 p := by
      rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      unfold kron2
      have : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases this with h | h <;>
        · have hp2 : p % 2 = 1 := by omega
          have hz1 : (p : ℤ) % 2 = 1 := by omega
          have hz8 : (p : ℤ) % 8 = (p % 8 : ℕ) := by omega
          simp [h, hp2, hz1, hz8]
    have hrec : jacobiSym (p : ℤ) m = jacobiSym (m : ℤ) p :=
      jacobiSym.quadratic_reciprocity_one_mod_four hp4 hm_odd
    rw [hk2, hrec, ← jacobiSym.pow_left, ← jacobiSym.mul_left]
    norm_cast
    rw [hmn]

private lemma kron_prime_neg {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (n : ℕ) :
    kron (-(p : ℤ)) n = jacobiSym (n : ℤ) p := by
  by_cases hn : n = 0
  · subst hn; simp [kron, jacobiSym.zero_left hp.one_lt]
  · unfold kron kronecker
    rw [if_neg hn]
    set v := n.factorization 2
    set m := n / 2 ^ v
    have hmn : 2 ^ v * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    have hm_odd : Odd m := by
      have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
      exact Nat.odd_iff.mpr (by omega)
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hk2 : kron2 (-(p : ℤ)) = jacobiSym 2 p := by
      rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      unfold kron2
      have : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases this with h | h <;>
        · have hp2 : p % 2 = 1 := by omega
          have hz1 : (-(p : ℤ)) % 2 = 1 := by omega
          have hz8 : (-(p : ℤ)) % 8 = (8 - p % 8 : ℕ) := by omega
          simp [h, hp2, hz1, hz8]
    have hrec : jacobiSym (-(p : ℤ)) m = jacobiSym (m : ℤ) p := by
      rw [show (-(p : ℤ)) = (-1) * (p : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hm_odd]
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by
        obtain ⟨k, hk⟩ := hm_odd; omega
      rcases hm4 with h1 | h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd h1,
          ZMod.χ₄_nat_one_mod_four h1, one_mul]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 h3,
          ZMod.χ₄_nat_three_mod_four h3]
        ring
    rw [hk2, hrec, ← jacobiSym.pow_left, ← jacobiSym.mul_left]
    norm_cast
    rw [hmn]

private lemma kron_neg_four (n : ℕ) :
    kron (-4) n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  by_cases hn : n = 0
  · subst hn; simp [kron]
  · unfold kron kronecker
    rw [if_neg hn]
    have hk2 : kron2 (-4) = 0 := by decide
    rw [hk2]
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2]
      have hv : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h2)
      rw [zero_pow (by omega), zero_mul]
    · rw [if_neg h2]
      have hv : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      simp only [hv, pow_zero, Nat.div_one, one_mul]
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      rw [show (-4 : ℤ) = (-1) * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_neg_one hn_odd, jacobiSym.at_four hn_odd, mul_one,
        ZMod.χ₄_nat_eq_if_mod_four, if_neg h2]

private lemma kron_eight (n : ℕ) :
    kron 8 n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  by_cases hn : n = 0
  · subst hn; simp [kron]
  · unfold kron kronecker
    rw [if_neg hn]
    have hk2 : kron2 8 = 0 := by decide
    rw [hk2]
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2]
      have hv : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h2)
      rw [zero_pow (by omega), zero_mul]
    · rw [if_neg h2]
      have hv : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      simp only [hv, pow_zero, Nat.div_one, one_mul]
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_two hn_odd, jacobiSym.at_four hn_odd, mul_one,
        ZMod.χ₈_nat_eq_if_mod_eight, if_neg h2]

private lemma kron_neg_eight (n : ℕ) :
    kron (-8) n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1 := by
  by_cases hn : n = 0
  · subst hn; simp [kron]
  · unfold kron kronecker
    rw [if_neg hn]
    have hk2 : kron2 (-8) = 0 := by decide
    rw [hk2]
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2]
      have hv : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h2)
      rw [zero_pow (by omega), zero_mul]
    · rw [if_neg h2]
      have hv : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      simp only [hv, pow_zero, Nat.div_one, one_mul]
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      rw [show (-8 : ℤ) = (-2) * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_neg_two hn_odd, jacobiSym.at_four hn_odd, mul_one,
        ZMod.χ₈'_nat_eq_if_mod_eight, if_neg h2]

private lemma kron_primeDisc_mod {d : ℤ} (hd : IsPrimeDisc d) (n : ℕ) :
    kron d (n % d.natAbs) = kron d n := by
  rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
  · simp only [kron_neg_four, show (-4 : ℤ).natAbs = 4 by rfl]
    have h1 : (n % 4) % 2 = n % 2 := by omega
    have h2 : (n % 4) % 4 = n % 4 := Nat.mod_mod n 4
    rw [h1, h2]
  · simp only [kron_eight, show (8 : ℤ).natAbs = 8 by rfl]
    have h1 : (n % 8) % 2 = n % 2 := by omega
    have h2 : (n % 8) % 8 = n % 8 := Nat.mod_mod n 8
    rw [h1, h2]
  · simp only [kron_neg_eight, show (-8 : ℤ).natAbs = 8 by rfl]
    have h1 : (n % 8) % 2 = n % 2 := by omega
    have h2 : (n % 8) % 8 = n % 8 := Nat.mod_mod n 8
    rw [h1, h2]
  · simp only [kron_prime_pos hp hp4, Int.natAbs_natCast]
    rw [jacobiSym.mod_left (n : ℤ) p]; norm_cast
  · simp only [kron_prime_neg hp hp4, Int.natAbs_neg, Int.natAbs_natCast]
    rw [jacobiSym.mod_left (n : ℤ) p]; norm_cast

private lemma kron_fund_mod : ∀ {d : ℤ}, IsFundSigned d → 1 < d.natAbs →
    ∀ n : ℕ, kron d (n % d.natAbs) = kron d n := by
  intro d hd
  induction hn_abs : d.natAbs using Nat.strong_induction_on generalizing d with
  | h k ih =>
    intro hk n
    rcases isFundSigned_one_or_split hd with rfl | ⟨d₁, d₂, hd₁, hd₂, rfl, _, hlt⟩
    · simp only [Int.natAbs_one] at hn_abs; omega
    · by_cases hd2_1 : d₂ = 1
      · subst hd2_1; rw [mul_one] at hn_abs ⊢; rw [← hn_abs]; exact kron_primeDisc_mod hd₁ n
      · rw [← hn_abs]
        have hd2_gt : 1 < d₂.natAbs := by
          by_contra hle
          have hne := isFundSigned_ne_zero hd₂
          rcases hd₂ with ⟨hm, _⟩ | ⟨m, rfl, _, _⟩ <;> omega
        have hmod1 := isFundSigned_mod4 (isPrimeDisc_isFundSigned hd₁)
        have hmod2 := isFundSigned_mod4 hd₂
        rw [kron_mul_left hmod1 hmod2, kron_mul_left hmod1 hmod2]
        have habs : (d₁ * d₂).natAbs = d₁.natAbs * d₂.natAbs := Int.natAbs_mul d₁ d₂
        have hm1 : (n % (d₁ * d₂).natAbs) % d₁.natAbs = n % d₁.natAbs := by
          rw [habs]; exact Nat.mod_mul_right_mod n d₁.natAbs d₂.natAbs
        have hm2 : (n % (d₁ * d₂).natAbs) % d₂.natAbs = n % d₂.natAbs := by
          rw [habs]; exact Nat.mod_mul_left_mod n d₁.natAbs d₂.natAbs
        have hpart1 : kron d₁ (n % (d₁ * d₂).natAbs) = kron d₁ n := by
          rw [← kron_primeDisc_mod hd₁, hm1, kron_primeDisc_mod hd₁]
        have hpart2 : kron d₂ (n % (d₁ * d₂).natAbs) = kron d₂ n := by
          rw [← ih d₂.natAbs (hn_abs ▸ hlt) hd₂ rfl hd2_gt (n % (d₁ * d₂).natAbs),
            hm2, ih d₂.natAbs (hn_abs ▸ hlt) hd₂ rfl hd2_gt n]
        rw [hpart1, hpart2]

private lemma kron_fund_add {d : ℤ} (hd : IsFundSigned d) (hgt : 1 < d.natAbs) (n : ℕ) :
    kron d (n + d.natAbs) = kron d n := by
  rw [← kron_fund_mod hd hgt (n + d.natAbs), Nat.add_mod_right, kron_fund_mod hd hgt n]

private lemma kron_fund_self {d : ℤ} (hd : IsFundSigned d) (hgt : 1 < d.natAbs) :
    kron d d.natAbs = 0 := by
  rw [← kron_fund_mod hd hgt d.natAbs, Nat.mod_self]; rfl

private lemma kron_primeDisc_sub {d : ℤ} (hd : IsPrimeDisc d) {a : ℕ} (ha : a ≤ d.natAbs) :
    kron d (d.natAbs - a) = (if 0 < d then 1 else -1) * kron d a := by
  rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
  · simp only [kron_neg_four, show (-4 : ℤ).natAbs = 4 by rfl] at ha ⊢
    interval_cases a <;> decide
  · simp only [kron_eight, show (8 : ℤ).natAbs = 8 by rfl] at ha ⊢
    interval_cases a <;> decide
  · simp only [kron_neg_eight, show (-8 : ℤ).natAbs = 8 by rfl] at ha ⊢
    interval_cases a <;> decide
  · simp only [kron_prime_pos hp hp4, Int.natAbs_natCast] at ha ⊢
    have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    rw [if_pos hpos, one_mul]
    have hmod : ((p - a : ℕ) : ℤ) % p = (-(a : ℤ)) % p := by
      have : ((p - a : ℕ) : ℤ) = (p : ℤ) * 1 + -(a : ℤ) := by omega
      rw [this, Int.mul_add_emod_self_left]
    rw [jacobiSym.mod_left' hmod,
      show -(a : ℤ) = (-1) * a by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four hp4, one_mul]
  · simp only [kron_prime_neg hp hp4, Int.natAbs_neg, Int.natAbs_natCast] at ha ⊢
    have hneg : ¬ (0 : ℤ) < -(p : ℤ) := by
      have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      omega
    rw [if_neg hneg]
    have hmod : ((p - a : ℕ) : ℤ) % p = (-(a : ℤ)) % p := by
      have : ((p - a : ℕ) : ℤ) = (p : ℤ) * 1 + -(a : ℤ) := by omega
      rw [this, Int.mul_add_emod_self_left]
    rw [jacobiSym.mod_left' hmod,
      show -(a : ℤ) = (-1) * a by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four hp4]

private lemma kron_fund_sub : ∀ {d : ℤ}, IsFundSigned d → 1 < d.natAbs →
    ∀ {a : ℕ}, a ≤ d.natAbs →
      kron d (d.natAbs - a) = (if 0 < d then 1 else -1) * kron d a := by
  intro d hd
  induction hn_abs : d.natAbs using Nat.strong_induction_on generalizing d with
  | h k ih =>
    intro hk a ha
    rcases isFundSigned_one_or_split hd with rfl | ⟨d₁, d₂, hd₁, hd₂, rfl, _, hlt⟩
    · simp only [Int.natAbs_one] at hn_abs; omega
    · by_cases hd2_1 : d₂ = 1
      · subst hd2_1; rw [mul_one] at hn_abs ⊢; rw [← hn_abs] at ha ⊢; exact kron_primeDisc_sub hd₁ ha
      · rw [← hn_abs] at ha ⊢
        have hd2_gt : 1 < d₂.natAbs := by
          by_contra hle
          have hne := isFundSigned_ne_zero hd₂
          rcases hd₂ with ⟨hm, _⟩ | ⟨m, rfl, _, _⟩ <;> omega
        have hmod1 := isFundSigned_mod4 (isPrimeDisc_isFundSigned hd₁)
        have hmod2 := isFundSigned_mod4 hd₂
        have habs : (d₁ * d₂).natAbs = d₁.natAbs * d₂.natAbs := Int.natAbs_mul d₁ d₂
        rw [kron_mul_left hmod1 hmod2, kron_mul_left hmod1 hmod2]
        have h1 : kron d₁ ((d₁ * d₂).natAbs - a) =
            (if 0 < d₁ then 1 else -1) * kron d₁ a := by
          have hm : ((d₁ * d₂).natAbs - a) % d₁.natAbs = (d₁.natAbs - a % d₁.natAbs) % d₁.natAbs := by
            have hd1_pos : 0 < d₁.natAbs := lt_trans zero_lt_one (isPrimeDisc_natAbs_gt_one hd₁)
            have hdiv : d₁.natAbs ∣ (d₁ * d₂).natAbs := by rw [habs]; exact dvd_mul_right _ _
            obtain ⟨q, hq⟩ := hdiv
            have ha_mod : a % d₁.natAbs < d₁.natAbs := Nat.mod_lt a hd1_pos
            have hz : (((d₁ * d₂).natAbs - a : ℕ) : ℤ) % d₁.natAbs =
                ((d₁.natAbs - a % d₁.natAbs : ℕ) : ℤ) % d₁.natAbs := by
              have h1' : (((d₁ * d₂).natAbs - a : ℕ) : ℤ) = (d₁.natAbs : ℤ) * q - a := by omega
              have h2' : ((d₁.natAbs - a % d₁.natAbs : ℕ) : ℤ) = (d₁.natAbs : ℤ) - (a % d₁.natAbs : ℕ) := by omega
              have hdiva : (a : ℤ) = (d₁.natAbs : ℤ) * (a / d₁.natAbs : ℕ) + (a % d₁.natAbs : ℕ) := by
                exact_mod_cast (Nat.div_add_mod a d₁.natAbs).symm
              rw [h1', h2',
                show (d₁.natAbs : ℤ) * q - a =
                  (d₁.natAbs : ℤ) * (q - (a / d₁.natAbs : ℕ)) + -((a % d₁.natAbs : ℕ) : ℤ) by linarith,
                Int.mul_add_emod_self_left,
                show (d₁.natAbs : ℤ) - (a % d₁.natAbs : ℕ) =
                  (d₁.natAbs : ℤ) * 1 + -((a % d₁.natAbs : ℕ) : ℤ) by ring,
                Int.mul_add_emod_self_left]
            exact_mod_cast hz
          rw [← kron_primeDisc_mod hd₁, hm, kron_primeDisc_mod hd₁,
            kron_primeDisc_sub hd₁ (le_of_lt (Nat.mod_lt a (lt_trans zero_lt_one (isPrimeDisc_natAbs_gt_one hd₁)))),
            kron_primeDisc_mod hd₁]
        have h2 : kron d₂ ((d₁ * d₂).natAbs - a) =
            (if 0 < d₂ then 1 else -1) * kron d₂ a := by
          have hm : ((d₁ * d₂).natAbs - a) % d₂.natAbs = (d₂.natAbs - a % d₂.natAbs) % d₂.natAbs := by
            have hd2_pos : 0 < d₂.natAbs := lt_trans zero_lt_one hd2_gt
            have hdiv : d₂.natAbs ∣ (d₁ * d₂).natAbs := by rw [habs]; exact dvd_mul_left _ _
            obtain ⟨q, hq⟩ := hdiv
            have ha_mod : a % d₂.natAbs < d₂.natAbs := Nat.mod_lt a hd2_pos
            have hz : (((d₁ * d₂).natAbs - a : ℕ) : ℤ) % d₂.natAbs =
                ((d₂.natAbs - a % d₂.natAbs : ℕ) : ℤ) % d₂.natAbs := by
              have h1' : (((d₁ * d₂).natAbs - a : ℕ) : ℤ) = (d₂.natAbs : ℤ) * q - a := by omega
              have h2' : ((d₂.natAbs - a % d₂.natAbs : ℕ) : ℤ) = (d₂.natAbs : ℤ) - (a % d₂.natAbs : ℕ) := by omega
              have hdiva : (a : ℤ) = (d₂.natAbs : ℤ) * (a / d₂.natAbs : ℕ) + (a % d₂.natAbs : ℕ) := by
                exact_mod_cast (Nat.div_add_mod a d₂.natAbs).symm
              rw [h1', h2',
                show (d₂.natAbs : ℤ) * q - a =
                  (d₂.natAbs : ℤ) * (q - (a / d₂.natAbs : ℕ)) + -((a % d₂.natAbs : ℕ) : ℤ) by linarith,
                Int.mul_add_emod_self_left,
                show (d₂.natAbs : ℤ) - (a % d₂.natAbs : ℕ) =
                  (d₂.natAbs : ℤ) * 1 + -((a % d₂.natAbs : ℕ) : ℤ) by ring,
                Int.mul_add_emod_self_left]
            exact_mod_cast hz
          rw [← kron_fund_mod hd₂ hd2_gt, hm, kron_fund_mod hd₂ hd2_gt,
            ih d₂.natAbs (hn_abs ▸ hlt) hd₂ rfl hd2_gt (le_of_lt (Nat.mod_lt a (lt_trans zero_lt_one hd2_gt))),
            kron_fund_mod hd₂ hd2_gt]
        rw [h1, h2]
        have hsgn : (if 0 < d₁ then (1 : ℤ) else -1) * (if 0 < d₂ then 1 else -1) =
            if 0 < d₁ * d₂ then 1 else -1 := by
          have hne1 := isFundSigned_ne_zero (isPrimeDisc_isFundSigned hd₁)
          have hne2 := isFundSigned_ne_zero hd₂
          rcases lt_or_gt_of_ne hne1 with h1n | h1p <;> rcases lt_or_gt_of_ne hne2 with h2n | h2p
          · rw [if_neg (by omega), if_neg (by omega), if_pos (mul_pos_of_neg_of_neg h1n h2n)]; norm_num
          · rw [if_neg (by omega), if_pos h2p, if_neg (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h1n.le h2p.le))]; norm_num
          · rw [if_pos h1p, if_neg (by omega), if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h1p.le h2n.le))]; norm_num
          · rw [if_pos h1p, if_pos h2p, if_pos (mul_pos h1p h2p)]; norm_num
        rw [← hsgn]; ring

private lemma sum_jacobiSym_prime_eq_zero {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∑ a ∈ range p, jacobiSym (a : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
  have hc_ne : c ≠ 0 := fun h0 => hc (h0 ▸ ⟨0, by simp⟩)
  have hleg : jacobiSym (c.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']
    simpa [ZMod.natCast_zmod_val] using hc
  rw [← sum_zmod_eq_sum_range p (fun a => jacobiSym (a : ℤ) p)]
  set S := ∑ x : ZMod p, jacobiSym (x.val : ℤ) p
  have hneg : -S = S := by
    calc -S = (-1 : ℤ) * S := by ring
      _ = jacobiSym (c.val : ℤ) p * ∑ x : ZMod p, jacobiSym (x.val : ℤ) p := by rw [hleg]
      _ = ∑ x : ZMod p, jacobiSym (c.val : ℤ) p * jacobiSym (x.val : ℤ) p := mul_sum ..
      _ = ∑ x : ZMod p, jacobiSym (((c * x).val : ℕ) : ℤ) p := by
          refine sum_congr rfl fun x _ => ?_
          rw [← jacobiSym.mul_left, ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left]
          push_cast; rfl
      _ = S := Fintype.sum_equiv (Equiv.mulLeft₀ c hc_ne) _ _ fun _ => rfl
  omega

private lemma kron_primeDisc_sum_zero {d : ℤ} (hd : IsPrimeDisc d) :
    ∑ a ∈ range d.natAbs, kron d a = 0 := by
  rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
  · have : ∑ a ∈ range 4, kron (-4) a = 0 := by simp only [kron_neg_four]; decide
    exact this
  · have : ∑ a ∈ range 8, kron 8 a = 0 := by simp only [kron_eight]; decide
    exact this
  · have : ∑ a ∈ range 8, kron (-8) a = 0 := by simp only [kron_neg_eight]; decide
    exact this
  · simp only [kron_prime_pos hp hp4, Int.natAbs_natCast]
    exact sum_jacobiSym_prime_eq_zero hp (by omega)
  · simp only [kron_prime_neg hp hp4, Int.natAbs_neg, Int.natAbs_natCast]
    exact sum_jacobiSym_prime_eq_zero hp (by omega)

private lemma kron_fund_sum_zero {d : ℤ} (hd : IsFundSigned d) (hgt : 1 < d.natAbs) :
    ∑ a ∈ range d.natAbs, kron d a = 0 := by
  induction hn_abs : d.natAbs using Nat.strong_induction_on generalizing d with
  | h k ih =>
    rcases isFundSigned_one_or_split hd with rfl | ⟨d₁, d₂, hd₁, hd₂, rfl, hcop, hlt⟩
    · simp at hgt
    · by_cases hd2_1 : d₂ = 1
      · subst hd2_1; rw [mul_one] at hn_abs ⊢; rw [← hn_abs]; exact kron_primeDisc_sum_zero hd₁
      · rw [← hn_abs]
        have hd2_gt : 1 < d₂.natAbs := by
          by_contra hle
          have hne := isFundSigned_ne_zero hd₂
          rcases hd₂ with ⟨hm, _⟩ | ⟨m, rfl, _, _⟩ <;> omega
        have hmod1 := isFundSigned_mod4 (isPrimeDisc_isFundSigned hd₁)
        have hmod2 := isFundSigned_mod4 hd₂
        have habs : (d₁ * d₂).natAbs = d₁.natAbs * d₂.natAbs := Int.natAbs_mul d₁ d₂
        have hd1_pos : 0 < d₁.natAbs := lt_trans zero_lt_one (isPrimeDisc_natAbs_gt_one hd₁)
        have hd2_pos : 0 < d₂.natAbs := lt_trans zero_lt_one hd2_gt
        have : NeZero d₁.natAbs := ⟨hd1_pos.ne'⟩
        have : NeZero d₂.natAbs := ⟨hd2_pos.ne'⟩
        have : NeZero (d₁.natAbs * d₂.natAbs) := ⟨(Nat.mul_pos hd1_pos hd2_pos).ne'⟩
        rw [habs, ← sum_zmod_eq_sum_range]
        let hcrt := (ZMod.chineseRemainder hcop).toEquiv
        rw [Fintype.sum_equiv hcrt _ (fun p : ZMod d₁.natAbs × ZMod d₂.natAbs =>
            kron d₁ p.1.val * kron d₂ p.2.val) (fun x => ?_)]
        · rw [Fintype.sum_prod_type]
          dsimp only
          rw [← sum_mul_sum]
          have h1 : ∑ a : ZMod d₁.natAbs, kron d₁ a.val = 0 := by
            rw [sum_zmod_eq_sum_range]
            exact kron_primeDisc_sum_zero hd₁
          rw [h1, zero_mul]
        · rw [kron_mul_left hmod1 hmod2]
          have h1 : (hcrt x).1.val = x.val % d₁.natAbs := by
            dsimp only [hcrt, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
            conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            change ((x.val : ZMod d₁.natAbs)).val = x.val % d₁.natAbs
            rw [ZMod.val_natCast]
          have h2 : (hcrt x).2.val = x.val % d₂.natAbs := by
            dsimp only [hcrt, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
            conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            change ((x.val : ZMod d₂.natAbs)).val = x.val % d₂.natAbs
            rw [ZMod.val_natCast]
          rw [h1, h2, kron_primeDisc_mod hd₁, kron_fund_mod hd₂ hd2_gt]

private lemma kron_primeDisc_reciprocity {d₁ d₂ : ℤ} (hd₁ : IsPrimeDisc d₁) (hd₂ : IsPrimeDisc d₂)
    (hcop : d₁.natAbs.Coprime d₂.natAbs) :
    kron d₁ d₂.natAbs * kron d₂ d₁.natAbs = if d₁ < 0 ∧ d₂ < 0 then -1 else 1 := by
  have hrec_pp : ∀ {p q : ℕ}, p.Prime → q.Prime → p.Coprime q → p % 2 = 1 → q % 2 = 1 →
      jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
    intro p q hp hq hcp hp2 hq2
    have hpo : Odd p := Nat.odd_iff.mpr hp2
    have hqo : Odd q := Nat.odd_iff.mpr hq2
    have hsq : jacobiSym (q : ℤ) p * jacobiSym (q : ℤ) p = 1 := by
      have : jacobiSym (q : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa using hcp.symm)
      linarith [sq (jacobiSym (q : ℤ) p)]
    by_cases h3 : p % 4 = 3 ∧ q % 4 = 3
    · rw [if_pos h3, jacobiSym.quadratic_reciprocity_three_mod_four h3.1 h3.2]
      linarith
    · rw [if_neg h3]
      by_cases hp1 : p % 4 = 1
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp1 hqo]; exact hsq
      · have hq1 : q % 4 = 1 := by omega
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpo hq1]; exact hsq
  rcases hd₁ with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩ <;>
  rcases hd₂ with rfl | rfl | rfl | ⟨q, hq, hq4, rfl⟩ | ⟨q, hq, hq4, rfl⟩
  all_goals try (exfalso; revert hcop; decide)
  · -- -4 and q (q % 4 = 1)
    rw [kron_neg_four, kron_prime_pos hq hq4]
    have hq2 : q % 2 = 1 := by omega
    have h4 : jacobiSym (4 : ℤ) q = 1 := jacobiSym.at_four (Nat.odd_iff.mpr hq2)
    have hq0 : ¬ (q : ℤ) < 0 := by omega
    simp [hq2, hq4, h4, hq0]
  · -- -4 and -q (q % 4 = 3)
    rw [kron_neg_four, kron_prime_neg hq hq4]
    have hq2 : q % 2 = 1 := by omega
    have h4 : jacobiSym (4 : ℤ) q = 1 := jacobiSym.at_four (Nat.odd_iff.mpr hq2)
    simp [hq2, hq4, h4, hq.ne_zero]
  · -- 8 and q (q % 4 = 1)
    rw [kron_eight, kron_prime_pos hq hq4]
    simp only [Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hq2 : q % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) q = jacobiSym 2 q := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hq2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hq2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : q % 8 = 1 ∨ q % 8 = 5 := by omega
    rcases this with h | h <;> simp [hq2, h]
  · -- 8 and -q (q % 4 = 3)
    rw [kron_eight, kron_prime_neg hq hq4]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hq2 : q % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) q = jacobiSym 2 q := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hq2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hq2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : q % 8 = 3 ∨ q % 8 = 7 := by omega
    rcases this with h | h <;> simp [hq2, h]
  · -- -8 and q (q % 4 = 1)
    rw [kron_neg_eight, kron_prime_pos hq hq4]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hq2 : q % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) q = jacobiSym 2 q := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hq2), mul_one]
    have hq0 : ¬ (q : ℤ) < 0 := by omega
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hq2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : q % 8 = 1 ∨ q % 8 = 5 := by omega
    rcases this with h | h <;> simp [hq2, h, hq0]
  · -- -8 and -q (q % 4 = 3)
    rw [kron_neg_eight, kron_prime_neg hq hq4]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hq2 : q % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) q = jacobiSym 2 q := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hq2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hq2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : q % 8 = 3 ∨ q % 8 = 7 := by omega
    rcases this with h | h <;> simp [hq2, h, hq.ne_zero]
  · -- p (p % 4 = 1) and -4
    rw [kron_prime_pos hp hp4, kron_neg_four]
    have hp2 : p % 2 = 1 := by omega
    have h4 : jacobiSym (4 : ℤ) p = 1 := jacobiSym.at_four (Nat.odd_iff.mpr hp2)
    have hp0 : ¬ (p : ℤ) < 0 := by omega
    simp [hp2, hp4, h4, hp0]
  · -- p (p % 4 = 1) and 8
    rw [kron_prime_pos hp hp4, kron_eight]
    simp only [Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hp2 : p % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) p = jacobiSym 2 p := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hp2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hp2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases this with h | h <;> simp [hp2, h]
  · -- p (p % 4 = 1) and -8
    rw [kron_prime_pos hp hp4, kron_neg_eight]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hp2 : p % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) p = jacobiSym 2 p := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hp2), mul_one]
    have hp0 : ¬ (p : ℤ) < 0 := by omega
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hp2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases this with h | h <;> simp [hp2, h, hp0]
  · -- p (1) and q (1)
    simp only [kron_prime_pos hp hp4, kron_prime_pos hq hq4, Int.natAbs_natCast] at hcop ⊢
    rw [hrec_pp hp hq hcop (by omega) (by omega)]
    have hp0 : ¬ (p : ℤ) < 0 := by omega
    simp [hp4, hp0]
  · -- p (1) and -q (3)
    simp only [kron_prime_pos hp hp4, kron_prime_neg hq hq4, Int.natAbs_neg, Int.natAbs_natCast] at hcop ⊢
    rw [hrec_pp hp hq hcop (by omega) (by omega)]
    have hp0 : ¬ (p : ℤ) < 0 := by omega
    simp [hp4, hp0]
  · -- -p (3) and -4
    rw [kron_prime_neg hp hp4, kron_neg_four]
    have hp2 : p % 2 = 1 := by omega
    have h4 : jacobiSym (4 : ℤ) p = 1 := jacobiSym.at_four (Nat.odd_iff.mpr hp2)
    simp [hp2, hp4, h4, hp.ne_zero]
  · -- -p (3) and 8
    rw [kron_prime_neg hp hp4, kron_eight]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hp2 : p % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) p = jacobiSym 2 p := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hp2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hp2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases this with h | h <;> simp [hp2, h]
  · -- -p (3) and -8
    rw [kron_prime_neg hp hp4, kron_neg_eight]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, show ((8 : ℤ).natAbs : ℤ) = 8 by rfl]
    have hp2 : p % 2 = 1 := by omega
    have h8 : jacobiSym (8 : ℤ) p = jacobiSym 2 p := by
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr hp2), mul_one]
    rw [h8, jacobiSym.at_two (Nat.odd_iff.mpr hp2), ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases this with h | h <;> simp [hp2, h, hp.ne_zero]
  · -- -p (3) and q (1)
    simp only [kron_prime_neg hp hp4, kron_prime_pos hq hq4, Int.natAbs_neg, Int.natAbs_natCast] at hcop ⊢
    rw [hrec_pp hp hq hcop (by omega) (by omega)]
    have hq0 : ¬ (q : ℤ) < 0 := by omega
    simp [hq4, hq0]
  · -- -p (3) and -q (3)
    simp only [kron_prime_neg hp hp4, kron_prime_neg hq hq4, Int.natAbs_neg, Int.natAbs_natCast] at hcop ⊢
    rw [hrec_pp hp hq hcop (by omega) (by omega)]
    simp [hp4, hq4, hp.pos, hq.ne_zero]

private lemma kron_fund_reciprocity : ∀ {d₁ d₂ : ℤ}, IsFundSigned d₁ → IsFundSigned d₂ →
    d₁.natAbs.Coprime d₂.natAbs →
      kron d₁ d₂.natAbs * kron d₂ d₁.natAbs = if d₁ < 0 ∧ d₂ < 0 then -1 else 1 := by
  intro d₁ d₂ hd₁ hd₂
  induction hn_abs : d₁.natAbs + d₂.natAbs using Nat.strong_induction_on generalizing d₁ d₂ with
  | h k ih =>
    intro hcop
    rcases isFundSigned_one_or_split hd₁ with rfl | ⟨a₁, b₁, ha₁, hb₁, rfl, hcop1, hlt1⟩
    · rw [Int.natAbs_one, kron_one, kron_one_left _ (Int.natAbs_pos.mpr (isFundSigned_ne_zero hd₂))]
      simp
    · by_cases hb1_1 : b₁ = 1
      · subst hb1_1; rw [mul_one] at hcop ⊢
        rcases isFundSigned_one_or_split hd₂ with rfl | ⟨a₂, b₂, ha₂, hb₂, rfl, hcop2, hlt2⟩
        · rw [Int.natAbs_one, kron_one,
            kron_one_left _ (Int.natAbs_pos.mpr (isFundSigned_ne_zero (isPrimeDisc_isFundSigned ha₁)))]
          simp
        · by_cases hb2_1 : b₂ = 1
          · subst hb2_1; rw [mul_one] at hcop ⊢
            exact kron_primeDisc_reciprocity ha₁ ha₂ hcop
          · have habs2 : (a₂ * b₂).natAbs = a₂.natAbs * b₂.natAbs := Int.natAbs_mul a₂ b₂
            have hcop_a : a₁.natAbs.Coprime a₂.natAbs :=
              (Nat.coprime_mul_iff_right.mp (habs2 ▸ hcop)).1
            have hcop_b : a₁.natAbs.Coprime b₂.natAbs :=
              (Nat.coprime_mul_iff_right.mp (habs2 ▸ hcop)).2
            have hm2a := isFundSigned_mod4 (isPrimeDisc_isFundSigned ha₂)
            have hm2b := isFundSigned_mod4 hb₂
            rw [habs2, kron_mul_right, kron_mul_left hm2a hm2b]
            have hA := kron_primeDisc_reciprocity ha₁ ha₂ hcop_a
            have hB := ih (a₁.natAbs + b₂.natAbs) (by omega)
              (isPrimeDisc_isFundSigned ha₁) hb₂ rfl hcop_b
            have hprod : (kron a₁ a₂.natAbs * kron a₁ b₂.natAbs) *
                (kron a₂ a₁.natAbs * kron b₂ a₁.natAbs) =
                (kron a₁ a₂.natAbs * kron a₂ a₁.natAbs) *
                (kron a₁ b₂.natAbs * kron b₂ a₁.natAbs) := by ring
            rw [hprod, hA, hB]
            exact neg_ite_mul_right (isFundSigned_ne_zero (isPrimeDisc_isFundSigned ha₁))
              (isFundSigned_ne_zero (isPrimeDisc_isFundSigned ha₂))
              (isFundSigned_ne_zero hb₂)
      · have habs1 : (a₁ * b₁).natAbs = a₁.natAbs * b₁.natAbs := Int.natAbs_mul a₁ b₁
        have hcop_a : a₁.natAbs.Coprime d₂.natAbs :=
          (Nat.coprime_mul_iff_left.mp (habs1 ▸ hcop)).1
        have hcop_b : b₁.natAbs.Coprime d₂.natAbs :=
          (Nat.coprime_mul_iff_left.mp (habs1 ▸ hcop)).2
        have hm1a := isFundSigned_mod4 (isPrimeDisc_isFundSigned ha₁)
        have hm1b := isFundSigned_mod4 hb₁
        rw [habs1, kron_mul_left hm1a hm1b, kron_mul_right]
        have hlt_a : a₁.natAbs < (a₁ * b₁).natAbs := by
          have hb1_gt : 1 < b₁.natAbs := by
            by_contra hle
            have hne := isFundSigned_ne_zero hb₁
            rcases hb₁ with ⟨hm, _⟩ | ⟨m, rfl, _, _⟩ <;> omega
          have ha1_pos : 0 < a₁.natAbs := lt_trans zero_lt_one (isPrimeDisc_natAbs_gt_one ha₁)
          rw [habs1]
          calc a₁.natAbs = a₁.natAbs * 1 := (mul_one _).symm
            _ < a₁.natAbs * b₁.natAbs := Nat.mul_lt_mul_of_pos_left hb1_gt ha1_pos
        have hA := ih (a₁.natAbs + d₂.natAbs) (by omega)
          (isPrimeDisc_isFundSigned ha₁) hd₂ rfl hcop_a
        have hB := ih (b₁.natAbs + d₂.natAbs) (by omega)
          hb₁ hd₂ rfl hcop_b
        have hprod : (kron a₁ d₂.natAbs * kron b₁ d₂.natAbs) *
            (kron d₂ a₁.natAbs * kron d₂ b₁.natAbs) =
            (kron a₁ d₂.natAbs * kron d₂ a₁.natAbs) *
            (kron b₁ d₂.natAbs * kron d₂ b₁.natAbs) := by ring
        rw [hprod, hA, hB]
        exact neg_ite_mul_left (isFundSigned_ne_zero (isPrimeDisc_isFundSigned ha₁))
          (isFundSigned_ne_zero hb₁) (isFundSigned_ne_zero hd₂)

/-! ### Section 2: Quadratic Gauss sums via Landsberg-Schaar and CRT -/

private noncomputable def gaussSumK (d : ℤ) (k : ℕ) : ℂ :=
  ∑ a ∈ range d.natAbs, (kron d a : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (d.natAbs : ℂ))

private noncomputable def quadSum (p : ℕ) : ℂ :=
  ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ))

private lemma cexp_two_pi_I_mul_div_mod (m : ℕ) (hm : 0 < m) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : (n : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n m).symm
  rw [hdiv]
  have hsplit : 2 * Real.pi * Complex.I * ((m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ)) / (m : ℂ) =
      ((n / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ) := by
    field_simp
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma sum_roots_of_unity_zero {m : ℕ} (hm : 1 < m) :
    ∑ a ∈ range m, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = ζ ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζm : ζ ^ m = 1 := by
    rw [← hpow m]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : 2 * Real.pi * Complex.I * (m : ℂ) / (m : ℂ) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    have hre : ζ.re = 1 := by rw [h]; simp
    have harg : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcos : ζ.re = Real.cos (2 * Real.pi / (m : ℝ)) := by
      dsimp only [ζ]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hcos] at hre
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h0 : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]; nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hle⟩ h0
    rw [Real.cos_zero] at hlt
    linarith
  have hgeom : (ζ - 1) * ∑ a ∈ range m, ζ ^ a = 0 := by
    rw [mul_comm, geom_sum_mul, hζm, sub_self]
  have hsum : ∑ a ∈ range m, ζ ^ a = 0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
  simpa only [hpow] using hsum

private lemma quadSum_eq_gaussSum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = gaussSumK (if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hcard_sq : ∀ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) =
        (1 : ℂ) + (jacobiSym (a : ℤ) p : ℂ) := by
    intro a ha
    have ha_lt : a < p := mem_range.mp ha
    by_cases ha0 : a = 0
    · subst ha0
      have hfilt : (range p).filter (fun r => r ^ 2 % p = 0) = {0} := by
        ext r; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hr, hmod⟩
          have hdvd : p ∣ r ^ 2 := Nat.dvd_of_mod_eq_zero hmod
          have : p ∣ r := hp.dvd_of_dvd_pow hdvd
          obtain ⟨k, rfl⟩ := this
          cases k with
          | zero => simp
          | succ k => nlinarith
        · rintro rfl; exact ⟨hp_pos, by simp⟩
      rw [hfilt, card_singleton, Nat.cast_zero, jacobiSym.zero_left hp.one_lt]
      simp
    · have ha_zmod : (a : ZMod p) ≠ 0 := by
        intro h
        have := (ZMod.natCast_eq_zero_iff a p).mp h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) this
        omega
      by_cases hsq : IsSquare (a : ZMod p)
      · have hleg : jacobiSym (a : ℤ) p = 1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff' p ha_zmod]; exact hsq
        rw [hleg]
        obtain ⟨x, hx⟩ := hsq
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx; exact ha_zmod hx
        have hx_ne_neg : x ≠ -x := by
          intro h
          have h2x : (2 : ZMod p) * x = 0 := by
            have : x + x = 0 := by rw [← sub_eq_zero]; simpa [sub_neg_eq_add] using congr_arg (fun y => y - (-x)) h
            simpa [two_mul] using this
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
            have := Nat.le_of_dvd (by decide) this
            omega
          exact (mul_eq_zero.mp h2x).elim h2ne hx0
        have hval_ne : x.val ≠ (-x).val := fun h => hx_ne_neg (ZMod.val_injective p h)
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = {x.val, (-x).val} := by
          ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hr, hmod⟩
            have hrz : (r : ZMod p) ^ 2 = (a : ZMod p) := by
              have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
              simpa [ZMod.natCast_mod] using h1
            have hprod : ((r : ZMod p) - x) * ((r : ZMod p) + x) = 0 := by
              rw [show ((r : ZMod p) - x) * ((r : ZMod p) + x) = (r : ZMod p) ^ 2 - x * x by ring,
                hrz, ← hx, sub_self]
            rcases mul_eq_zero.mp hprod with h1 | h2
            · left
              have : (r : ZMod p) = x := sub_eq_zero.mp h1
              rw [← this, ZMod.val_natCast_of_lt hr]
            · right
              have : (r : ZMod p) = -x := eq_neg_of_add_eq_zero_left h2
              rw [← this, ZMod.val_natCast_of_lt hr]
          · rintro (rfl | rfl)
            · refine ⟨x.val_lt, ?_⟩
              have h1 : ((x.val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
            · refine ⟨(-x).val_lt, ?_⟩
              have h1 : (((-x).val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, neg_sq, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
        rw [hfilt, card_pair hval_ne]; norm_num
      · have hleg : jacobiSym (a : ℤ) p = -1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']; exact hsq
        rw [hleg]
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = ∅ := by
          rw [filter_eq_empty_iff]
          intro r _ hmod
          apply hsq
          refine ⟨(r : ZMod p), ?_⟩
          have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
          rw [ZMod.natCast_mod] at h1
          simpa [sq] using h1.symm
        rw [hfilt, card_empty]; norm_num
  have hgroup : quadSum p = ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
    unfold quadSum
    have h1 : ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) =
        ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)) :=
      sum_congr rfl fun r _ => cexp_two_pi_I_mul_div_mod p hp_pos (r ^ 2)
    rw [h1]
    have hfib := sum_fiberwise_of_maps_to (s := range p) (t := range p)
      (g := fun r => r ^ 2 % p)
      (f := fun r => Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)))
      (fun r _ => mem_range.mpr (Nat.mod_lt _ hp_pos))
    rw [← hfib]
    refine sum_congr rfl fun a _ => ?_
    calc ∑ r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ))
        = ∑ _r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) :=
          sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hrewrite : ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) =
      (∑ a ∈ range p, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) +
      (∑ a ∈ range p, (jacobiSym (a : ℤ) p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [hcard_sq a ha]; ring
  rw [hrewrite, sum_roots_of_unity_zero hp.one_lt, zero_add]
  unfold gaussSumK
  split_ifs with hp4
  · simp only [Int.natAbs_natCast, kron_prime_pos hp hp4, Nat.cast_one, mul_one]
  · have hp43 : p % 4 = 3 := by omega
    simp only [Int.natAbs_neg, Int.natAbs_natCast, kron_prime_neg hp hp43, Nat.cast_one, mul_one]

private lemma summable_real_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  let f : ℤ → ℝ := fun n => Real.exp (-c * (n : ℝ) ^ 2)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => f n) := by
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    dsimp only [f]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ ((n : ℤ) : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    have h1 := (summable_nat_add_iff 1).mpr hnat
    exact h1.congr fun n => by dsimp only [f]; congr 1; push_cast; ring
  exact Summable.of_nat_of_neg_add_one (f := f) hnat hneg

private lemma tendsto_theta_unshifted :
    Tendsto (fun a : ℝ => ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0,
      1 ≤ ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ∧
      ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ≤
        1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha_pos
    let f : ℤ → ℝ := fun m => Real.exp (-Real.pi / a * (m : ℝ) ^ 2)
    have hsum : Summable f := by
      simpa [f, neg_div] using summable_real_exp_neg_sq hc
    have hnat : Summable (fun n : ℕ => f n) :=
      hsum.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
      hsum.comp_injective fun i j h => by omega
    have hsplit : ∑' m : ℤ, f m =
        1 + 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
      rw [tsum_of_nat_of_neg_add_one (f := f) hnat hneg, hnat.tsum_eq_zero_add]
      have h0 : f (0 : ℕ) = 1 := by simp [f]
      have heq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_congr fun n => by dsimp only [f]; congr 1; push_cast; ring
      rw [h0, heq]; ring
    change 1 ≤ ∑' m : ℤ, f m ∧ ∑' m : ℤ, f m ≤ _
    rw [hsplit]
    constructor
    · have hnn : 0 ≤ ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    · set r := Real.exp (-Real.pi / a)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
      have hgeom : Summable (fun n : ℕ => r * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left r
      have hle : ∑' n : ℕ, f (n + 1 : ℕ) ≤ ∑' n : ℕ, r * r ^ n := by
        refine ((summable_nat_add_iff 1).mpr hnat).tsum_le_tsum (fun n => ?_) hgeom
        dsimp only [f, r]
        rw [← pow_succ', ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnsq : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have : -Real.pi / a = -(Real.pi / a) := neg_div _ _
        rw [this]
        nlinarith
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at hle
      linarith
  have hlim_r : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun a : ℝ => Real.pi * a⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hinv
    have hneg : Tendsto (fun a : ℝ => -Real.pi / a) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp hmul).congr fun a => by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim_hi : Tendsto (fun a : ℝ => 1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))))
      (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun a : ℝ => 1 - Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlim_r
    have hdiv : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := hlim_r.div hsub one_ne_zero
      rw [zero_div] at h
      exact h
    simpa using tendsto_const_nhds.add (hdiv.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private lemma tendsto_sqrt_mul_theta_shift {p : ℕ} (hp : 0 < p) (r : ℕ) (hr : r < p) :
    Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmain : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have hcomp : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((p : ℝ) ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < t * (p : ℝ) ^ 2; positivity
    have htheta := tendsto_theta_unshifted.comp hcomp
    have hscaled : Tendsto (fun t : ℝ => (1 / (p : ℝ)) *
        ∑' m : ℤ, Real.exp (-Real.pi / (t * (p : ℝ) ^ 2) * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using htheta.const_mul (1 / (p : ℝ))
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have ha_pos : 0 < t * (p : ℝ) ^ 2 := by positivity
    have hpois := Real.tsum_exp_neg_mul_int_sq ha_pos
    have hrew : (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)) =
        ∑' q : ℤ, Real.exp (-Real.pi * (t * (p : ℝ) ^ 2) * (q : ℝ) ^ 2) :=
      tsum_congr fun q => by congr 1; ring
    rw [hrew, hpois]
    have hsqrt_eq : (t * (p : ℝ) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt t * (p : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ht_pos.le, Real.sqrt_sq hp_pos.le]
    rw [hsqrt_eq]
    have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
  have hsand : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2) ≤
        Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ∧
      Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ≤
        Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hpt_pos : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
    have hexp_le : ∀ x y : ℝ, y ≤ x → Real.exp (-Real.pi * t * x) ≤ Real.exp (-Real.pi * t * y) := by
      intro x y hxy
      apply Real.exp_le_exp.mpr
      have : -Real.pi * t * x = -(Real.pi * t) * x := by ring
      have : -Real.pi * t * y = -(Real.pi * t) * y := by ring
      nlinarith
    let f0 : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)
    let fr : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2)
    have hsum0 : Summable f0 := by
      have := summable_real_exp_neg_sq (show 0 < Real.pi * t * (p : ℝ) ^ 2 by positivity)
      exact this.congr fun q => by dsimp only [f0]; congr 1; ring
    have hnat0 : Summable (fun n : ℕ => f0 n) := hsum0.comp_injective Int.ofNat_injective
    have hneg0 : Summable (fun n : ℕ => f0 (-((n : ℤ) + 1))) :=
      hsum0.comp_injective fun i j h => by omega
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr_le : (r : ℝ) ≤ p := by exact_mod_cast hr.le
    have hnat_r : Summable (fun n : ℕ => fr n) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => hexp_le _ _ ?_)
      have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
      nlinarith
    have hneg_r : Summable (fun n : ℕ => fr (-((n : ℤ) + 1))) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      dsimp only [fr, f0]
      have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
        push_cast; ring
      rw [hval, neg_sq]
      refine hexp_le _ _ ?_
      have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
      push_cast; nlinarith
    have hle_nat : ∑' n : ℕ, fr n ≤ ∑' n : ℕ, f0 n :=
      hnat_r.tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
        nlinarith)) hnat0
    have hge_nat : ∑' n : ℕ, f0 (n + 1 : ℕ) ≤ ∑' n : ℕ, fr n :=
      ((summable_nat_add_iff 1).mpr hnat0).tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith)) hnat_r
    have hle_neg : ∑' n : ℕ, fr (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, f0 n :=
      hneg_r.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        rw [hval, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith) hnat0
    have hge_neg : ∑' n : ℕ, f0 (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, fr (-((n : ℤ) + 1)) :=
      hneg0.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        have hval0 : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((p : ℝ) * n + p) := by
          push_cast; ring
        rw [hval, hval0, neg_sq, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        nlinarith) hneg_r
    have hsplit_r := tsum_of_nat_of_neg_add_one (f := fr) hnat_r hneg_r
    have hsplit_0 := tsum_of_nat_of_neg_add_one (f := f0) hnat0 hneg0
    have hnat0_shift := hnat0.tsum_eq_zero_add
    have h0_eq : f0 (0 : ℕ) = 1 := by simp [f0]
    have hneg0_eq : (∑' n : ℕ, f0 (-((n : ℤ) + 1))) = ∑' n : ℕ, f0 (n + 1 : ℕ) :=
      tsum_congr fun n => by dsimp only [f0]; congr 1; push_cast; ring
    have hlo : (∑' q : ℤ, f0 q) - 2 ≤ ∑' q : ℤ, fr q := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hge_nat, hge_neg]
    have hhi : ∑' q : ℤ, fr q ≤ (∑' q : ℤ, f0 q) + 2 := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hneg0_eq, hle_nat, hle_neg]
    exact ⟨mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg t)⟩
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlo_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) -
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.sub (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  have hhi_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) +
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.add (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => h.2)

private def intModEquiv (m : ℕ) (hm : 0 < m) : Fin m × ℤ ≃ ℤ where
  toFun := fun x => (m : ℤ) * x.2 + (x.1.val : ℤ)
  invFun := fun n => (⟨(n % (m : ℤ)).toNat, by
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hlt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    omega⟩, n / (m : ℤ))
  left_inv := fun ⟨r, q⟩ => by
    ext
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr hrlt]
      omega
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hr hrlt, zero_add]
  right_inv := fun n => by
    dsimp only
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hto : ((n % (m : ℤ)).toNat : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hnn
    rw [hto, add_comm, Int.emod_add_mul_ediv]

private lemma tsum_int_split {m : ℕ} (hm : 0 < m) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ r ∈ range m, ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ)) := by
  let he := intModEquiv m hm
  rw [← he.tsum_eq]
  have hprod : Summable (fun x : Fin m × ℤ => f (he x)) := hf.comp_injective he.injective
  have hinner : ∀ r : Fin m, Summable (fun q : ℤ => f (he (r, q))) :=
    fun r => hprod.comp_injective (fun _ _ h => by simpa using h)
  rw [hprod.tsum_prod' hinner, tsum_fintype]
  change ∑ b : Fin m, ∑' q : ℤ, f ((m : ℤ) * q + (b.val : ℤ)) = _
  exact Fin.sum_univ_eq_sum_range (fun r => ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ))) m

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [abs_div, h2] at hsin
  linarith

private lemma mul_exp_neg_half_le_two {x : ℝ} (_hx : 0 ≤ x) :
    x * Real.exp (-x / 2) ≤ 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hneg : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, mul_inv_le_iff₀ hpos]
  linarith

private lemma cpow_neg_I_half {p : ℕ} (hp : 0 < p) :
    (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (1 - Complex.I) / (Real.sqrt p : ℂ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hs_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  set z : ℂ := (((-(2 / (p : ℝ)) : ℝ) : ℂ)) * Complex.I
  set w : ℂ := (1 - Complex.I) / (Real.sqrt p : ℂ)
  have hz_ne : z ≠ 0 := by
    dsimp only [z]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have : (-(2 / (p : ℝ)) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hz_im : z.im = -(2 / (p : ℝ)) := by dsimp only [z]; simp
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_lt : z.arg < Real.pi := by
    have hlt := Complex.arg_le_pi z
    rcases eq_or_lt_of_le hlt with heq | hlt'
    · exfalso
      have h1 := (Complex.arg_eq_pi_iff.mp heq).2
      have h2 : (0 : ℝ) < 2 / (p : ℝ) := by positivity
      linarith
    · exact hlt'
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im]
    simp [Complex.log_im]
    ring
  have hw_sq : w ^ 2 = z := by
    dsimp only [w, z]
    have hsq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
      exact_mod_cast Real.sq_sqrt hp_pos.le
    rw [div_pow, hsq]
    have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; simp [Complex.I_sq]; ring
    rw [h1]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    push_cast
    field_simp
  have hz_cpow_sq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have hprod : (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = 0 := by
    rw [show (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = (z ^ (1 / 2 : ℂ)) ^ 2 - w ^ 2 by ring,
      hz_cpow_sq, hw_sq, sub_self]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hneg : z ^ (1 / 2 : ℂ) = -w := eq_neg_of_add_eq_zero_left h2
    have hre_neg : (z ^ (1 / 2 : ℂ)).re < 0 := by
      rw [hneg]
      have : (-w).re = -(1 / Real.sqrt p) := by
        dsimp only [w]
        rw [Complex.neg_re, Complex.div_ofReal_re]
        simp
      rw [this]
      linarith [div_pos one_pos hs_pos]
    have hre_pos : 0 < (z ^ (1 / 2 : ℂ)).re := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]
      have hlog : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
        rw [Complex.mul_re]
        simp [Complex.log_re]
        ring
      rw [Complex.exp_re, hlog, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    linarith

private lemma landsberg_lim_LHS {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi * ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  have hterm : ∀ r ∈ range p,
      Tendsto (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) * ((1 / (p : ℝ) : ℝ) : ℂ))) := by
    intro r hr
    have hreal := tendsto_sqrt_mul_theta_shift hp_pos r (mem_range.mp hr)
    exact ((Complex.continuous_ofReal.tendsto (1 / (p : ℝ))).comp hreal).const_mul _
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
        ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
    have h := tendsto_finsetSum (range p) hterm
    convert h using 2
    unfold quadSum; rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hsumm : Summable (fun n : ℤ => Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    have hbase := summable_real_exp_neg_sq (show 0 < Real.pi * t by positivity)
    refine hbase.congr fun n => ?_
    rw [Complex.norm_exp]
    congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [a]; rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  rw [tsum_int_split hp_pos hsumm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hsplit_q : ∀ q : ℤ,
      Complex.exp (-Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2) =
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hexp_eq : -Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 =
        ((p * q ^ 2 + 2 * q * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ) +
          ((-Real.pi * t * ((p : ℝ) * q + r) ^ 2 : ℝ) : ℂ) := by
      dsimp only [a]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      push_cast
      field_simp
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.ofReal_exp]
  simp_rw [hsplit_q, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  ring

private lemma landsberg_inv_a {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht : 0 < t) :
    (1 : ℂ) / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I +
        ((-((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have ha_ne : ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    linarith
  rw [div_eq_iff ha_ne]
  have hp0 : (p : ℝ) ≠ 0 := hp_rpos.ne'
  have hden0 : t ^ 2 + 4 / (p : ℝ) ^ 2 ≠ 0 := hden_pos.ne'
  apply Complex.ext
  · simp only [Complex.one_re, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im, Complex.sub_im]
    field_simp; ring
  · simp only [Complex.one_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.add_re, Complex.sub_re]
    field_simp; ring

private lemma landsberg_u_props {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (t / (t ^ 2 + 4 / (p : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hden : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        have h1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h1.add tendsto_const_nhds
      have hnum : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hd0 : (4 / (p : ℝ) ^ 2) ≠ 0 := by positivity
      have hdiv := hnum.div hden hd0
      rw [zero_div] at hdiv
      exact hdiv
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      show 0 < u t
      dsimp only [u]; positivity
  have hsqrt_ratio : Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (u t)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
    have hcont : Tendsto (fun t : ℝ => Real.sqrt (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
      have h1 : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have h2 := (Real.continuous_sqrt.tendsto (4 / (p : ℝ) ^ 2)).comp h1
      have hsq : Real.sqrt (4 / (p : ℝ) ^ 2) = 2 / (p : ℝ) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hp_rpos.le,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rwa [hsq] at h2
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
    dsimp only [u]
    rw [Real.sqrt_div ht_pos.le, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht_pos).ne']
  exact ⟨hu_tend, hsqrt_ratio⟩

private lemma landsberg_lim_Main {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi *
          (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hlim_u : Tendsto (fun t : ℝ =>
      ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) +
      (-Complex.I) ^ p *
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ))) := by
    have h0 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 0 (by decide)).comp hu_tend
    have h1 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 1 (by decide)).comp hu_tend
    have h0c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h0
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_zero, add_zero] using this
    have h1c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h1
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_one] using this
    exact h0c.add (h1c.const_mul _)
  have hrat_c : Tendsto (fun t : ℝ => ((Real.sqrt t / Real.sqrt (u t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((2 / (p : ℝ) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto (2 / (p : ℝ))).comp hsqrt_ratio
  have hprod := hrat_c.mul hlim_u
  have htarget : ((2 / (p : ℝ) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ)) =
      ((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p) := by push_cast; ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hsumm : Summable (fun n : ℤ =>
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
    rw [Complex.norm_exp]; congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  rw [tsum_int_split (m := 2) (by decide) hsumm, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  have heven : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) := by
    intro q
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * q ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          ((-Real.pi * u t * ((2 : ℝ) * q) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.ofReal_exp]
  have hodd : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2) =
      (-Complex.I) ^ p * ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hnegI : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) = (-Complex.I) ^ p := by
      rw [show -(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ) = (p : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul]
      congr 1
      rw [show -(Real.pi / 2 : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * (q ^ 2 + q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) +
          ((-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      hnegI, Complex.ofReal_exp]
  simp_rw [heven, hodd, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hsu_ne : (Real.sqrt (u t) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
  push_cast
  field_simp

private lemma landsberg_err_pointwise {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht_pos : 0 < t) (n : ℤ) :
    ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi *
        (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
    (p : ℝ) * t * Real.exp (-Real.pi * (t / (t ^ 2 + 4 / (p : ℝ) ^ 2) / 2) * (n : ℝ) ^ 2) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  set a : ℂ := (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  set u : ℝ := t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  set δ : ℝ := -((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hfactor : Complex.exp (-Real.pi / a * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) =
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) *
        (Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    have h1 := landsberg_inv_a hp_pos ht_pos
    rw [show -Real.pi / a = -Real.pi * ((1 : ℂ) / a) by ring]
    dsimp only [a, u, δ] at h1 ⊢
    rw [h1]
    push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_exp]
  have hre_eq : (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2).re =
      -Real.pi * u * (n : ℝ) ^ 2 := by
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  rw [hre_eq]
  have hsin := norm_cexp_I_mul_sub_one_le (-Real.pi * δ * (n : ℝ) ^ 2)
  have habs : |-Real.pi * δ * (n : ℝ) ^ 2| = Real.pi * |δ| * (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hratio : |δ| = ((p : ℝ) / 2) * t * u := by
    dsimp only [δ, u]
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2), abs_of_nonneg (sq_nonneg t)]
    ring
  have hhalf := mul_exp_neg_half_le_two (show 0 ≤ Real.pi * u * (n : ℝ) ^ 2 by positivity)
  have hsplit_e : Real.exp (-Real.pi * u * (n : ℝ) ^ 2) =
      Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2) * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-Real.pi * u * (n : ℝ) ^ 2) *
          ‖Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1‖
      ≤ Real.exp (-Real.pi * u * (n : ℝ) ^ 2) * (Real.pi * |δ| * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (habs ▸ hsin) (Real.exp_pos _).le
    _ = ((p : ℝ) / 2 * t) *
          (Real.pi * u * (n : ℝ) ^ 2 * Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2)) *
          Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        rw [hratio, hsplit_e]; ring
    _ ≤ ((p : ℝ) / 2 * t) * 2 * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf (by positivity)) (Real.exp_pos _).le
    _ = (p : ℝ) * t * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by ring

private lemma landsberg_lim_Err {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi *
            (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hbd_lim : Tendsto (fun t : ℝ =>
      (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hu2 : Tendsto (fun t : ℝ => u t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_iff.mp hu_tend).1.div_const 2
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < u t / 2
        dsimp only [u]; positivity
    have hth1 : Tendsto (fun t : ℝ => Real.sqrt (u t / 2) *
        ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have h := (tendsto_sqrt_mul_theta_shift (p := 1) (by decide) 0 (by decide)).comp hu2
      simpa only [Function.comp_def, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, div_one] using h
    have ht0 : Tendsto (fun t : ℝ => (p : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul (p : ℝ)
    have h1 := ((ht0.mul hsqrt_ratio).mul_const (Real.sqrt 2)).mul hth1
    simpa using h1
  refine squeeze_zero_norm' ?_ hbd_lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hpt : ∀ n : ℤ,
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
      (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    fun n => landsberg_err_pointwise hp_pos ht_pos n
  have hsumm_dom : Summable (fun n : ℤ => (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
    ((summable_real_exp_neg_sq (show 0 < Real.pi * (u t / 2) by positivity)).congr
      fun n => by congr 1; ring).mul_left _
  have hsumm_err : Summable (fun n : ℤ =>
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖) :=
    hsumm_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have htri : ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖ ≤
      ∑' n : ℤ, (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    (norm_tsum_le_tsum_norm hsumm_err).trans (hsumm_err.tsum_le_tsum hpt hsumm_dom)
  rw [tsum_mul_left] at htri
  calc Real.sqrt t * ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖
      ≤ Real.sqrt t * ((p : ℝ) * t * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg t)
    _ = (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) := by
        rw [Real.sqrt_div hu_pos.le]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsu : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp

private lemma landsberg_schaar_prime {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  let LHS : ℝ → ℂ := fun t => (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  let MainSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  let ErrSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, (Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
  have hlim_LHS : Tendsto LHS (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) :=
    landsberg_lim_LHS hp_pos
  have hlim_Main : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t) (𝓝[>] 0)
      (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) :=
    landsberg_lim_Main hp_pos
  have hlim_Err : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * ErrSum t) (𝓝[>] 0) (𝓝 0) :=
    landsberg_lim_Err hp_pos
  have hlim_a : Tendsto a (𝓝[>] 0) (𝓝 (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsub := ht0.sub (tendsto_const_nhds (x := ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I))
    simpa [a] using hsub
  have hslit : (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    right; simp; exact hp_pos.ne'
  have hlim_inv_sqrt : Tendsto (fun t : ℝ => (1 : ℂ) / (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt p : ℂ) * (1 + Complex.I) / 2)) := by
    have hc : Tendsto (fun t : ℝ => (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))) :=
      hlim_a.cpow tendsto_const_nhds hslit
    rw [cpow_neg_I_half hp_pos] at hc
    have hw_ne : (1 - Complex.I) / (Real.sqrt p : ℂ) ≠ 0 := by
      refine div_ne_zero ?_ (by exact_mod_cast (Real.sqrt_pos.mpr hp_rpos).ne')
      intro h0; have := congr_arg Complex.re h0; simp at this
    have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hc hw_ne
    have hsimp : (1 : ℂ) / ((1 - Complex.I) / (Real.sqrt p : ℂ)) =
        (Real.sqrt p : ℂ) * (1 + Complex.I) / 2 := by
      have h1 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
      have hne : (1 - Complex.I : ℂ) ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this
      field_simp
      rw [← h1]; ring
    rwa [hsimp] at hdiv
  have hlim_RHS : Tendsto LHS (𝓝[>] 0)
      (𝓝 (((Real.sqrt p : ℂ) * (1 + Complex.I) / 2) *
        (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p)))) := by
    have hsum_me : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t + (Real.sqrt t : ℂ) * ErrSum t)
        (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
      simpa using hlim_Main.add hlim_Err
    have hprod := hlim_inv_sqrt.mul hsum_me
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hu_pos : 0 < u t := by dsimp only [u]; positivity
    have hare : 0 < (a t).re := by dsimp only [a]; simp [ht_pos]
    have hpois := Complex.tsum_exp_neg_mul_int_sq hare
    have hsumm1 : Summable (fun n : ℤ => Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [show -Real.pi / a t = -Real.pi * ((1 : ℂ) / a t) by ring]
      dsimp only [a, u]
      rw [landsberg_inv_a hp_pos ht_pos, hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hsumm2 : Summable (fun n : ℤ =>
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hdecomp : (∑' n : ℤ, Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) = MainSum t + ErrSum t := by
      dsimp only [MainSum, ErrSum]
      rw [← hsumm2.tsum_add (hsumm1.sub hsumm2)]
      exact tsum_congr fun n => by ring
    dsimp only [LHS]
    rw [hpois, hdecomp]
    ring
  have heq := tendsto_nhds_unique hlim_LHS hlim_RHS
  have hp_inv_ne : ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (1 / (p : ℝ)) ≠ 0 := by positivity
    exact_mod_cast this
  have hcancel : quadSum p = (Real.sqrt p : ℂ) * (1 + Complex.I) * (1 + (-Complex.I) ^ p) / 2 := by
    apply mul_left_cancel₀ hp_inv_ne
    rw [heq]; ring
  rw [hcancel]
  have hp4_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4_cases with h1 | h3
  · rw [if_pos h1]
    have hpow : (-Complex.I) ^ p = -Complex.I := by
      have : p = 4 * (p / 4) + 1 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + -Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
    rw [mul_assoc, this]; ring
  · rw [if_neg (by omega : p % 4 ≠ 1)]
    have hpow : (-Complex.I) ^ p = Complex.I := by
      have : p = 4 * (p / 4) + 3 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      ring_nf; simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
    rw [mul_assoc, this]; ring

private lemma gaussSumK_primeDisc {d : ℤ} (hd : IsPrimeDisc d) (k : ℕ) :
    gaussSumK d k = (kron d k : ℂ) *
      (if 0 < d then (Real.sqrt d.natAbs : ℂ) else Complex.I * (Real.sqrt d.natAbs : ℂ)) := by
  -- Step 1: evaluate gaussSumK d 1 for each prime discriminant
  have hbase : gaussSumK d 1 =
      if 0 < d then (Real.sqrt d.natAbs : ℂ) else Complex.I * (Real.sqrt d.natAbs : ℂ) := by
    rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
    · -- d = -4
      unfold gaussSumK
      rw [show (-4 : ℤ).natAbs = 4 by rfl, if_neg (by decide : ¬ (0 : ℤ) < -4)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one, mul_one,
        kron_neg_four]
      norm_num
      have h1 : Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I := by
        rw [show 2 * Real.pi * Complex.I / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have h3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 4) = -Complex.I := by
        rw [show 2 * Real.pi * Complex.I * 3 / 4 = ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hc : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two, neg_zero]
        have hs : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]
        simp [hc, hs]
      rw [h1, h3]; ring
    · -- d = 8
      unfold gaussSumK
      rw [show (8 : ℤ).natAbs = 8 by rfl, if_pos (by decide : (0 : ℤ) < 8)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one, mul_one,
        kron_eight]
      norm_num
      have he : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 8) =
          (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ^ j := by
        intro j; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      set w := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
      have hw : w = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [w]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hw2 : w ^ 2 = Complex.I := by
        rw [hw, sq]
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have h1 : Complex.exp (2 * Real.pi * Complex.I / 8) = w := by simpa using he 1
      have h3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 8) = w * Complex.I := by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, he 3, pow_succ', hw2]
      have h5 : Complex.exp (2 * Real.pi * Complex.I * 5 / 8) = -w := by
        rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, he 5, show 5 = 2 + 2 + 1 by rfl,
          pow_add, pow_add, hw2, pow_one, Complex.I_mul_I]; ring
      have h7 : Complex.exp (2 * Real.pi * Complex.I * 7 / 8) = -w * Complex.I := by
        rw [show (7 : ℂ) = ((7 : ℕ) : ℂ) by norm_num, he 7, show 7 = 2 + 2 + 2 + 1 by rfl,
          pow_add, pow_add, pow_add, hw2, pow_one, Complex.I_mul_I]; ring
      have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h1, h3, h5, h7, hw, hsq8]
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    · -- d = -8
      unfold gaussSumK
      rw [show (-8 : ℤ).natAbs = 8 by rfl, if_neg (by decide : ¬ (0 : ℤ) < -8)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one, mul_one,
        kron_neg_eight]
      norm_num
      have he : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 8) =
          (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ^ j := by
        intro j; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      set w := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
      have hw : w = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [w]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hw2 : w ^ 2 = Complex.I := by
        rw [hw, sq]
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have h1 : Complex.exp (2 * Real.pi * Complex.I / 8) = w := by simpa using he 1
      have h3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 8) = w * Complex.I := by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, he 3, pow_succ', hw2]
      have h5 : Complex.exp (2 * Real.pi * Complex.I * 5 / 8) = -w := by
        rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, he 5, show 5 = 2 + 2 + 1 by rfl,
          pow_add, pow_add, hw2, pow_one, Complex.I_mul_I]; ring
      have h7 : Complex.exp (2 * Real.pi * Complex.I * 7 / 8) = -w * Complex.I := by
        rw [show (7 : ℂ) = ((7 : ℕ) : ℂ) by norm_num, he 7, show 7 = 2 + 2 + 2 + 1 by rfl,
          pow_add, pow_add, pow_add, hw2, pow_one, Complex.I_mul_I]; ring
      have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h1, h3, h5, h7, hw, hsq8]
      push_cast; ring_nf; simp [Complex.I_sq]
    · -- d = p (p % 4 = 1)
      have hq := quadSum_eq_gaussSum hp (by omega)
      rw [if_pos hp4] at hq
      rw [← hq, landsberg_schaar_prime hp (by omega), if_pos hp4]
      have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      rw [if_pos hpos, Int.natAbs_natCast]
    · -- d = -p (p % 4 = 3)
      have hq := quadSum_eq_gaussSum hp (by omega)
      rw [if_neg (by omega : p % 4 ≠ 1)] at hq
      rw [← hq, landsberg_schaar_prime hp (by omega), if_neg (by omega : p % 4 ≠ 1)]
      have hneg : ¬ (0 : ℤ) < -(p : ℤ) := by have := hp.pos; omega
      rw [if_neg hneg, Int.natAbs_neg, Int.natAbs_natCast]
  -- Step 2: separability for all k : ℕ
  rw [← hbase]
  set m := d.natAbs
  have hm_gt1 : 1 < m := isPrimeDisc_natAbs_gt_one hd
  have hm_pos : 0 < m := lt_trans zero_lt_one hm_gt1
  by_cases hcop : k.Coprime m
  · -- Change of variables u = k * a mod m
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hkz : IsUnit (k : ZMod m) := (ZMod.isUnit_iff_coprime k m).mpr hcop
    obtain ⟨ku, hku⟩ := hkz
    have hkron_sq : kron d k * kron d k = 1 := by
      rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
      · rw [kron_neg_four]
        have : k % 2 = 1 := by
          have hc4 : k.Coprime 4 := hcop
          by_contra h
          have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h24 : 2 ∣ 4 := by decide
          have := Nat.dvd_gcd h2 h24
          rw [hc4] at this; omega
        simp [this]; split_ifs <;> norm_num
      · rw [kron_eight]
        have : k % 2 = 1 := by
          have hc8 : k.Coprime 8 := hcop
          by_contra h
          have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h28 : 2 ∣ 8 := by decide
          have := Nat.dvd_gcd h2 h28
          rw [hc8] at this; omega
        simp [this]; split_ifs <;> norm_num
      · rw [kron_neg_eight]
        have : k % 2 = 1 := by
          have hc8 : k.Coprime 8 := hcop
          by_contra h
          have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h28 : 2 ∣ 8 := by decide
          have := Nat.dvd_gcd h2 h28
          rw [hc8] at this; omega
        simp [this]; split_ifs <;> norm_num
      · rw [kron_prime_pos hp hp4]
        have hcop' : k.Coprime p := by simpa [m] using hcop
        have : jacobiSym (k : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa using hcop')
        nlinarith [sq (jacobiSym (k : ℤ) p)]
      · rw [kron_prime_neg hp hp4]
        have hcop' : k.Coprime p := by simpa [m] using hcop
        have : jacobiSym (k : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa using hcop')
        nlinarith [sq (jacobiSym (k : ℤ) p)]
    have hkron_sq_c : (kron d k : ℂ) * (kron d k : ℂ) = 1 := by exact_mod_cast hkron_sq
    unfold gaussSumK
    have hmul : (kron d k : ℂ) * ∑ a ∈ range m, (kron d a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (m : ℂ)) =
        ∑ a ∈ range m, (kron d a : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * 1 * (a : ℂ) / (m : ℂ)) := by
      rw [mul_sum]
      have hterm : ∀ a ∈ range m,
          (kron d k : ℂ) * ((kron d a : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (m : ℂ))) =
          (kron d ((k * a) % m) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((k * a) % m : ℕ) : ℂ) / (m : ℂ)) := by
        intro a _
        rw [kron_primeDisc_mod hd, kron_mul_right, Int.cast_mul, ← mul_assoc]
        congr 1
        have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (m : ℂ) =
            2 * Real.pi * Complex.I * ((k * a : ℕ) : ℂ) / (m : ℂ) := by push_cast; ring
        rw [h1, cexp_two_pi_I_mul_div_mod m hm_pos (k * a)]
      rw [sum_congr rfl hterm]
      rw [← sum_zmod_eq_sum_range, ← sum_zmod_eq_sum_range]
      let eku : ZMod m ≃ ZMod m :=
        { toFun := fun x => (ku : ZMod m) * x
          invFun := fun x => (↑ku⁻¹ : ZMod m) * x
          left_inv := fun x => by simp [← mul_assoc]
          right_inv := fun x => by simp [← mul_assoc] }
      refine Fintype.sum_equiv eku _ _ fun x => ?_
      have hval : (eku x).val = (k * x.val) % m := by
        change ((ku : ZMod m) * x).val = (k * x.val) % m
        conv_lhs => rw [hku, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast]
      rw [hval]
      simp only [mul_one]
    calc gaussSumK d k
        = (kron d k : ℂ) * ((kron d k : ℂ) * gaussSumK d k) := by rw [← mul_assoc, hkron_sq_c, one_mul]
      _ = (kron d k : ℂ) * gaussSumK d 1 := by
          unfold gaussSumK
          simpa only [m, Nat.cast_one] using congr_arg ((kron d k : ℂ) * ·) hmul
  · -- Not coprime: both sides are 0!
    rcases hd with rfl | rfl | rfl | ⟨p, hp, hp4, rfl⟩ | ⟨p, hp, hp4, rfl⟩
    · -- d = -4, k even
      have hk2 : k % 2 = 0 := by
        have : ¬ k.Coprime 4 := hcop
        by_contra h; exact this (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)) |>.pow_right 2)
      rw [kron_neg_four, if_pos hk2, Int.cast_zero, zero_mul]
      unfold gaussSumK
      rw [show (-4 : ℤ).natAbs = 4 by rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, kron_neg_four]
      norm_num
      have h13 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 3 / 4) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) := by
        obtain ⟨q, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk2
        have harg : 2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * 3 / 4 =
            (q : ℂ) * (2 * Real.pi * Complex.I) +
              2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) / 4 := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      rw [h13]; ring
    · -- d = 8, k even
      have hk2 : k % 2 = 0 := by
        have : ¬ k.Coprime 8 := hcop
        by_contra h; exact this (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)) |>.pow_right 3)
      rw [kron_eight, if_pos hk2, Int.cast_zero, zero_mul]
      unfold gaussSumK
      rw [show (8 : ℤ).natAbs = 8 by rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, kron_eight]
      norm_num
      obtain ⟨q, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk2
      have hshift : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * ((a + 4 : ℕ) : ℂ) / 8) =
            Complex.exp (2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * (a : ℂ) / 8) := by
        intro a
        have harg : 2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * ((a + 4 : ℕ) : ℂ) / 8 =
            (q : ℂ) * (2 * Real.pi * Complex.I) +
              2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * (a : ℂ) / 8 := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      have h5 := hshift 1
      have h7 := hshift 3
      push_cast at h5 h7 ⊢
      norm_num at h5 h7
      rw [h5, h7]; ring
    · -- d = -8, k even
      have hk2 : k % 2 = 0 := by
        have : ¬ k.Coprime 8 := hcop
        by_contra h; exact this (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)) |>.pow_right 3)
      rw [kron_neg_eight, if_pos hk2, Int.cast_zero, zero_mul]
      unfold gaussSumK
      rw [show (-8 : ℤ).natAbs = 8 by rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, kron_neg_eight]
      norm_num
      obtain ⟨q, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk2
      have hshift : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * ((a + 4 : ℕ) : ℂ) / 8) =
            Complex.exp (2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * (a : ℂ) / 8) := by
        intro a
        have harg : 2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * ((a + 4 : ℕ) : ℂ) / 8 =
            (q : ℂ) * (2 * Real.pi * Complex.I) +
              2 * Real.pi * Complex.I * ((2 * q : ℕ) : ℂ) * (a : ℂ) / 8 := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      have h5 := hshift 1
      have h7 := hshift 3
      push_cast at h5 h7 ⊢
      norm_num at h5 h7
      rw [h5, h7]; ring
    · -- d = p, p ∣ k
      have hpk : p ∣ k := by
        have hcop' : ¬ k.Coprime p := by simpa [m] using hcop
        by_contra hnd; exact hcop' (hp.coprime_iff_not_dvd.mpr hnd).symm
      rw [kron_prime_pos hp hp4]
      have h0 : jacobiSym (k : ℤ) p = 0 := by
        rw [jacobiSym.eq_zero_iff]; refine ⟨hp.ne_zero, ?_⟩
        intro hg
        have : p ∣ k.gcd p := Nat.dvd_gcd hpk dvd_rfl
        have : p ≤ 1 := by
          have h1 : (k : ℤ).gcd p = k.gcd p := by simp
          rw [h1] at hg; rw [hg] at this; exact Nat.le_of_dvd one_pos this
        exact absurd this (by have := hp.two_le; omega)
      rw [h0, Int.cast_zero, zero_mul]
      obtain ⟨q, rfl⟩ := hpk
      unfold gaussSumK
      simp only [Int.natAbs_natCast, kron_prime_pos hp hp4]
      have hexp1 : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * (a : ℂ) / (p : ℂ)) = 1 := by
        intro a
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have : 2 * Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * (a : ℂ) / (p : ℂ) =
            ((q * a : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
        rw [this, Complex.exp_nat_mul_two_pi_mul_I]
      simp_rw [hexp1, mul_one]
      exact_mod_cast sum_jacobiSym_prime_eq_zero hp (by omega)
    · -- d = -p, p ∣ k
      have hpk : p ∣ k := by
        have hcop' : ¬ k.Coprime p := by simpa [m] using hcop
        by_contra hnd; exact hcop' (hp.coprime_iff_not_dvd.mpr hnd).symm
      rw [kron_prime_neg hp hp4]
      have h0 : jacobiSym (k : ℤ) p = 0 := by
        rw [jacobiSym.eq_zero_iff]; refine ⟨hp.ne_zero, ?_⟩
        intro hg
        have : p ∣ k.gcd p := Nat.dvd_gcd hpk dvd_rfl
        have : p ≤ 1 := by
          have h1 : (k : ℤ).gcd p = k.gcd p := by simp
          rw [h1] at hg; rw [hg] at this; exact Nat.le_of_dvd one_pos this
        exact absurd this (by have := hp.two_le; omega)
      rw [h0, Int.cast_zero, zero_mul]
      obtain ⟨q, rfl⟩ := hpk
      unfold gaussSumK
      simp only [Int.natAbs_neg, Int.natAbs_natCast, kron_prime_neg hp hp4]
      have hexp1 : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * (a : ℂ) / (p : ℂ)) = 1 := by
        intro a
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have : 2 * Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * (a : ℂ) / (p : ℂ) =
            ((q * a : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
        rw [this, Complex.exp_nat_mul_two_pi_mul_I]
      simp_rw [hexp1, mul_one]
      exact_mod_cast sum_jacobiSym_prime_eq_zero hp (by omega)

private lemma gaussSumK_mul {d₁ d₂ : ℤ} (hd₁ : IsFundSigned d₁) (hd₂ : IsFundSigned d₂)
    (h1_gt : 1 < d₁.natAbs) (h2_gt : 1 < d₂.natAbs)
    (hcop : d₁.natAbs.Coprime d₂.natAbs) (k : ℕ) :
    gaussSumK (d₁ * d₂) k =
      (kron d₁ d₂.natAbs * kron d₂ d₁.natAbs : ℂ) * gaussSumK d₁ k * gaussSumK d₂ k := by
  set m₁ := d₁.natAbs
  set m₂ := d₂.natAbs
  have hm1_pos : 0 < m₁ := lt_trans zero_lt_one h1_gt
  have hm2_pos : 0 < m₂ := lt_trans zero_lt_one h2_gt
  have : NeZero m₁ := ⟨hm1_pos.ne'⟩
  have : NeZero m₂ := ⟨hm2_pos.ne'⟩
  have : NeZero (m₁ * m₂) := ⟨(Nat.mul_pos hm1_pos hm2_pos).ne'⟩
  have hm1_ne : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm1_pos.ne'
  have hm2_ne : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm2_pos.ne'
  have hmod1 := isFundSigned_mod4 hd₁
  have hmod2 := isFundSigned_mod4 hd₂
  -- Bijection (x, y) : ZMod m₁ × ZMod m₂ ↦ (m₂ * x + m₁ * y : ZMod (m₁ * m₂))
  let φ : ZMod m₁ × ZMod m₂ → ZMod (m₁ * m₂) :=
    fun p => (m₂ : ZMod (m₁ * m₂)) * (p.1.val : ZMod (m₁ * m₂)) +
             (m₁ : ZMod (m₁ * m₂)) * (p.2.val : ZMod (m₁ * m₂))
  have hφ_inj : Function.Injective φ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    let c₁ := ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)
    let c₂ := ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂)
    have h1 : c₁ (φ (x₁, y₁)) = c₁ (φ (x₂, y₂)) := congr_arg c₁ heq
    have h2 : c₂ (φ (x₁, y₁)) = c₂ (φ (x₂, y₂)) := congr_arg c₂ heq
    have hcast1 : ∀ x : ZMod m₁, ∀ y : ZMod m₂, c₁ (φ (x, y)) = (m₂ : ZMod m₁) * x := by
      intro x y; dsimp only [φ]
      rw [map_add, map_mul, map_mul]
      simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have hcast2 : ∀ x : ZMod m₁, ∀ y : ZMod m₂, c₂ (φ (x, y)) = (m₁ : ZMod m₂) * y := by
      intro x y; dsimp only [φ]
      rw [map_add, map_mul, map_mul]
      simp only [map_natCast, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    rw [hcast1, hcast1] at h1
    rw [hcast2, hcast2] at h2
    have hu2 : IsUnit (m₂ : ZMod m₁) := (ZMod.isUnit_iff_coprime m₂ m₁).mpr hcop.symm
    have hu1 : IsUnit (m₁ : ZMod m₂) := (ZMod.isUnit_iff_coprime m₁ m₂).mpr hcop
    exact Prod.ext (hu2.mul_left_cancel h1) (hu1.mul_left_cancel h2)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by simp [ZMod.card]⟩
  let eφ : ZMod m₁ × ZMod m₂ ≃ ZMod (m₁ * m₂) := Equiv.ofBijective φ hφ_bij
  unfold gaussSumK
  have habs : (d₁ * d₂).natAbs = m₁ * m₂ := Int.natAbs_mul d₁ d₂
  rw [habs, ← sum_zmod_eq_sum_range (m₁ * m₂), ← sum_zmod_eq_sum_range m₁, ← sum_zmod_eq_sum_range m₂]
  rw [← Fintype.sum_equiv eφ _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [mul_assoc (kron d₁ m₂ * kron d₂ m₁ : ℂ), sum_mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hval : (eφ (x, y)).val = (m₂ * x.val + m₁ * y.val) % (m₁ * m₂) := by
    change (φ (x, y)).val = _
    dsimp only [φ]
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
  rw [hval]
  have hkr : kron (d₁ * d₂) ((m₂ * x.val + m₁ * y.val) % (m₁ * m₂)) =
      kron d₁ m₂ * kron d₂ m₁ * kron d₁ x.val * kron d₂ y.val := by
    rw [kron_mul_left hmod1 hmod2]
    have h1 : kron d₁ ((m₂ * x.val + m₁ * y.val) % (m₁ * m₂)) = kron d₁ m₂ * kron d₁ x.val := by
      rw [← kron_fund_mod hd₁ h1_gt, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left,
        kron_fund_mod hd₁ h1_gt, kron_mul_right]
    have h2 : kron d₂ ((m₂ * x.val + m₁ * y.val) % (m₁ * m₂)) = kron d₂ m₁ * kron d₂ y.val := by
      rw [← kron_fund_mod hd₂ h2_gt, Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_left,
        kron_fund_mod hd₂ h2_gt, kron_mul_right]
    rw [h1, h2]; ring
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
      (((m₂ * x.val + m₁ * y.val) % (m₁ * m₂) : ℕ) : ℂ) / ((m₁ * m₂ : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / (m₁ : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y.val : ℂ) / (m₂ : ℂ)) := by
    have hmul_c : 2 * Real.pi * Complex.I * (k : ℂ) *
        (((m₂ * x.val + m₁ * y.val) % (m₁ * m₂) : ℕ) : ℂ) / ((m₁ * m₂ : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((k * ((m₂ * x.val + m₁ * y.val) % (m₁ * m₂)) : ℕ) : ℂ) / ((m₁ * m₂ : ℕ) : ℂ) := by
      push_cast; ring
    rw [hmul_c, cexp_two_pi_I_mul_div_mod (m₁ * m₂) (Nat.mul_pos hm1_pos hm2_pos)]
    have hmod_eq : (k * ((m₂ * x.val + m₁ * y.val) % (m₁ * m₂))) % (m₁ * m₂) =
        (k * (m₂ * x.val + m₁ * y.val)) % (m₁ * m₂) := Nat.mul_mod_mod k (m₂ * x.val + m₁ * y.val) (m₁ * m₂)
    rw [hmod_eq, ← cexp_two_pi_I_mul_div_mod (m₁ * m₂) (Nat.mul_pos hm1_pos hm2_pos)]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  rw [hkr, hexp]
  push_cast; ring

private lemma gaussSumK_fund : ∀ {d : ℤ}, IsFundSigned d → 1 < d.natAbs → ∀ k : ℕ,
    gaussSumK d k = (kron d k : ℂ) *
      (if 0 < d then (Real.sqrt d.natAbs : ℂ) else Complex.I * (Real.sqrt d.natAbs : ℂ)) := by
  intro d hd
  induction hn_abs : d.natAbs using Nat.strong_induction_on generalizing d with
  | h m ih =>
    intro hgt k
    rcases isFundSigned_one_or_split hd with rfl | ⟨d₁, d₂, hd₁, hd₂, rfl, hcop, hlt⟩
    · simp only [Int.natAbs_one] at hn_abs; omega
    · by_cases hd2_1 : d₂ = 1
      · subst hd2_1; rw [mul_one] at hn_abs ⊢; rw [← hn_abs]; exact gaussSumK_primeDisc hd₁ k
      · rw [← hn_abs]
        have hd1_gt : 1 < d₁.natAbs := isPrimeDisc_natAbs_gt_one hd₁
        have hd2_gt : 1 < d₂.natAbs := by
          by_contra hle
          have hne := isFundSigned_ne_zero hd₂
          rcases hd₂ with ⟨hm, _⟩ | ⟨m', rfl, _, _⟩ <;> omega
        have hd1_fund := isPrimeDisc_isFundSigned hd₁
        rw [gaussSumK_mul hd1_fund hd₂ hd1_gt hd2_gt hcop k,
          gaussSumK_primeDisc hd₁ k,
          ih d₂.natAbs (hn_abs ▸ hlt) hd₂ rfl hd2_gt k]
        have hrec := kron_fund_reciprocity hd1_fund hd₂ hcop
        have hrec_c : (kron d₁ d₂.natAbs * kron d₂ d₁.natAbs : ℂ) =
            if d₁ < 0 ∧ d₂ < 0 then -1 else 1 := by
          have : ((kron d₁ d₂.natAbs * kron d₂ d₁.natAbs : ℤ) : ℂ) =
              ((if d₁ < 0 ∧ d₂ < 0 then (-1 : ℤ) else 1) : ℂ) := by exact_mod_cast hrec
          split_ifs at this ⊢ <;> simpa using this
        rw [hrec_c, kron_mul_left (isFundSigned_mod4 hd1_fund) (isFundSigned_mod4 hd₂)]
        have hsqrt_mul : (Real.sqrt (d₁ * d₂).natAbs : ℂ) =
            (Real.sqrt d₁.natAbs : ℂ) * (Real.sqrt d₂.natAbs : ℂ) := by
          rw [Int.natAbs_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
        rw [hsqrt_mul]
        have hne1 := isFundSigned_ne_zero hd1_fund
        have hne2 := isFundSigned_ne_zero hd₂
        rcases lt_or_gt_of_ne hne1 with h1n | h1p <;> rcases lt_or_gt_of_ne hne2 with h2n | h2p
        · rw [if_pos ⟨h1n, h2n⟩, if_neg (by omega), if_neg (by omega),
            if_pos (mul_pos_of_neg_of_neg h1n h2n)]
          push_cast; ring_nf; simp [Complex.I_sq]
        · rw [if_neg (by omega), if_neg (by omega), if_pos h2p,
            if_neg (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h1n.le h2p.le))]
          push_cast; ring
        · rw [if_neg (by omega), if_pos h1p, if_neg (by omega),
            if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h1p.le h2n.le))]
          push_cast; ring
        · rw [if_neg (by omega), if_pos h1p, if_pos h2p, if_pos (mul_pos h1p h2p)]
          push_cast; ring

/-! ### Section 3: Part (d) (`HasSum` for `L(2, χ_D)`) and positivity `0 < b D` -/

private lemma hasSum_finset_sum {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma kron_fund_sum_mul_eq_zero {D : ℕ} (hD1 : 1 < D) (hD : IsFundamental D) :
    ∑ a ∈ range D, kron (D : ℤ) a * (a : ℤ) = 0 := by
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < (D : ℤ).natAbs := by simpa using hD1
  have hsum0 : ∑ a ∈ range D, kron (D : ℤ) a = 0 := by
    simpa using kron_fund_sum_zero hfund hgt
  set S := ∑ a ∈ range D, kron (D : ℤ) a * (a : ℤ)
  have hpair : 2 * S = (D : ℤ) * ∑ a ∈ range D, kron (D : ℤ) a := by
    have hsplit : S = ∑ a ∈ Ico 1 D, kron (D : ℤ) a * (a : ℤ) := by
      dsimp only [S]
      have h0 : range D = insert 0 (Ico 1 D) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [h0, sum_insert (by simp)]
      simp [kron]
    have hrev : ∑ a ∈ Ico 1 D, kron (D : ℤ) a * (a : ℤ) =
        ∑ a ∈ Ico 1 D, kron (D : ℤ) a * ((D : ℤ) - (a : ℤ)) := by
      refine sum_bij (fun a _ => D - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [mem_Ico] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [mem_Ico] at ha₁ ha₂; omega
      · intro b hb; simp only [mem_Ico] at hb; exact ⟨D - b, by simp; omega, by omega⟩
      · intro a ha
        simp only [mem_Ico] at ha
        have hsub := kron_fund_sub hfund hgt (a := a) (by simpa using ha.2.le)
        have hpos : (0 : ℤ) < (D : ℤ) := by omega
        rw [if_pos hpos, one_mul, Int.natAbs_natCast] at hsub
        rw [hsub]
        have : ((D - a : ℕ) : ℤ) = (D : ℤ) - (a : ℤ) := by omega
        rw [this]; ring
    have hadd : S + S = (D : ℤ) * ∑ a ∈ Ico 1 D, kron (D : ℤ) a := by
      conv_lhs => rw [hsplit]
      conv_lhs => arg 2; rw [hrev]
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun a _ => by ring
    have hsum0' : ∑ a ∈ Ico 1 D, kron (D : ℤ) a = ∑ a ∈ range D, kron (D : ℤ) a := by
      have h0 : range D = insert 0 (Ico 1 D) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [h0, sum_insert (by simp)]; simp [kron]
    rw [← hsum0']
    linarith
  rw [hsum0, mul_zero] at hpair
  omega

private lemma b_eq_sum_range {D : ℕ} (hD1 : 1 < D) (hD : IsFundamental D) :
    b D = ∑ a ∈ range D, kron (D : ℤ) a * (a : ℤ) ^ 2 := by
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < (D : ℤ).natAbs := by simpa using hD1
  unfold b
  have hIcc : Icc 1 D = insert D (Ico 1 D) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  have hrange : range D = insert 0 (Ico 1 D) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hIcc, hrange, sum_insert (by simp), sum_insert (by simp)]
  have hD0 : kronecker (D : ℤ) D = 0 := by
    have := kron_fund_self hfund hgt
    simpa [kron, show D ≠ 0 by omega] using this
  rw [hD0, zero_mul, zero_add]
  have hk0 : kron (D : ℤ) 0 = 0 := rfl
  rw [hk0, zero_mul, zero_add]
  refine sum_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := by have := (mem_Ico.mp ha).1; omega
  unfold kron
  rw [if_neg ha0]

private lemma hasSum_L2_fund {D : ℕ} (hD1 : 1 < D) (hD : IsFundamental D) :
    HasSum (fun k : ℕ => (kronecker (D : ℤ) (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D)) := by
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < (D : ℤ).natAbs := by simpa using hD1
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  -- Fourier series of B_2(x) = x^2 - x + 1/6 on [0, 1]
  have hB2 : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      HasSum (fun k : ℕ => Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2)
        (Real.pi ^ 2 * (x ^ 2 - x + 1 / 6)) := by
    intro x hx
    have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
    have hshift : HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (2 * 1) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))
        ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (2 * 1).factorial *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x) := by
      rw [← hasSum_nat_add_iff' 1] at h
      simpa using h
    have hbern : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
        x ^ 2 - x + 1 / 6 := by
      rw [Polynomial.bernoulli_def]
      simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]
      ring
    have hval : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (2 * 1).factorial *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
        Real.pi ^ 2 * (x ^ 2 - x + 1 / 6) := by
      rw [show (2 * 1 : ℕ) = 2 by rfl, hbern, show (2 : ℕ).factorial = 2 by rfl]
      push_cast; ring
    have hfun : (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (2 * 1) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) =
        (fun k : ℕ => Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2) := by
      ext k; push_cast; ring
    rwa [hval, hfun] at hshift
  -- Weighted sum over a ∈ range D at x = a / D
  have hweighted : HasSum
      (fun k : ℕ => ∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
        (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D)) / ((k : ℝ) + 1) ^ 2))
      (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
        (Real.pi ^ 2 * (((a : ℝ) / D) ^ 2 - (a : ℝ) / D + 1 / 6))) := by
    refine hasSum_finset_sum (range D) fun a ha => ?_
    have hax : (a : ℝ) / D ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hD_pos).mpr ?_⟩
      exact_mod_cast (mem_range.mp ha).le
    exact (hB2 ((a : ℝ) / D) hax).mul_left (kron (D : ℤ) a : ℝ)
  -- Simplify RHS to π^2 * b(D) / D^2
  have hRHS : (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
      (Real.pi ^ 2 * (((a : ℝ) / D) ^ 2 - (a : ℝ) / D + 1 / 6))) =
      Real.pi ^ 2 * (b D : ℝ) / (D : ℝ) ^ 2 := by
    have hsum0 : (∑ a ∈ range D, (kron (D : ℤ) a : ℝ)) = 0 := by
      exact_mod_cast (by simpa using kron_fund_sum_zero hfund hgt : ∑ a ∈ range D, kron (D : ℤ) a = 0)
    have hsum1 : (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) * (a : ℝ)) = 0 := by
      exact_mod_cast kron_fund_sum_mul_eq_zero hD1 hD
    have hsum2 : (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) * (a : ℝ) ^ 2) = (b D : ℝ) := by
      exact_mod_cast (b_eq_sum_range hD1 hD).symm
    have hexpand : ∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
        (Real.pi ^ 2 * (((a : ℝ) / D) ^ 2 - (a : ℝ) / D + 1 / 6)) =
        (Real.pi ^ 2 / (D : ℝ) ^ 2) * (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) * (a : ℝ) ^ 2) -
        (Real.pi ^ 2 / (D : ℝ)) * (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) * (a : ℝ)) +
        (Real.pi ^ 2 / 6) * (∑ a ∈ range D, (kron (D : ℤ) a : ℝ)) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => by ring
    rw [hexpand, hsum2, hsum1, hsum0]; ring
  -- Simplify LHS term k using real part of gaussSumK D (k + 1)
  have hLHS : ∀ k : ℕ, (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
      (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D)) / ((k : ℝ) + 1) ^ 2)) =
      Real.sqrt D * ((kronecker (D : ℤ) (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hgs := gaussSumK_fund hfund hgt (k + 1)
    have hpos : (0 : ℤ) < (D : ℤ) := by omega
    rw [if_pos hpos, Int.natAbs_natCast] at hgs
    have hre := congr_arg Complex.re hgs
    unfold gaussSumK at hre
    rw [Int.natAbs_natCast, Complex.re_sum] at hre
    have hre_R : ((kron (D : ℤ) (k + 1) : ℂ) * (Real.sqrt D : ℂ)).re =
        (kronecker (D : ℤ) (k + 1) : ℝ) * Real.sqrt D := by
      simp [kron, Complex.mul_re]
    have hre_L : (∑ a ∈ range D, ((kron (D : ℤ) a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (a : ℂ) / (D : ℂ))).re) =
        ∑ a ∈ range D, (kron (D : ℤ) a : ℝ) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D)) := by
      refine sum_congr rfl fun a _ => ?_
      have harg : 2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (a : ℂ) / (D : ℂ) =
          ((2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.add_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre_L, hre_R] at hre
    calc (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
            (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D)) / ((k : ℝ) + 1) ^ 2))
        = (∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
            Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D))) / ((k : ℝ) + 1) ^ 2 := by
            rw [sum_div]; refine sum_congr rfl fun a _ => by ring
      _ = ((kronecker (D : ℤ) (k + 1) : ℝ) * Real.sqrt D) / ((k : ℝ) + 1) ^ 2 := by rw [hre]
      _ = Real.sqrt D * ((kronecker (D : ℤ) (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by ring
  rw [hRHS] at hweighted
  have hdiv := hweighted.mul_left (Real.sqrt D)⁻¹
  have hfun : (fun k : ℕ => (Real.sqrt D)⁻¹ * ∑ a ∈ range D, (kron (D : ℤ) a : ℝ) *
      (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((a : ℝ) / D)) / ((k : ℝ) + 1) ^ 2)) =
      (fun k : ℕ => (kronecker (D : ℤ) (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    ext k; rw [hLHS k, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hval : (Real.sqrt D)⁻¹ * (Real.pi ^ 2 * (b D : ℝ) / (D : ℝ) ^ 2) =
      Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) := by ring
  rwa [hfun, hval] at hdiv

private lemma b_fund_pos {D : ℕ} (hD1 : 1 < D) (hD : IsFundamental D) : 0 < b D := by
  have hL := hasSum_L2_fund hD1 hD
  have hzeta : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    have hf : (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
        (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by ext k; push_cast; ring
    have hv : Real.pi ^ 2 / 6 - ∑ i ∈ range 1, (1 : ℝ) / (i : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
      simp
    rwa [hf, hv] at h
  have htail : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hzeta
    have hf : (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
        (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by ext k; push_cast; ring
    have hv : Real.pi ^ 2 / 6 - ∑ i ∈ range 1, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 - 1 := by
      simp
    rwa [hf, hv] at h
  have hL_tail : HasSum (fun k : ℕ => (kronecker (D : ℤ) (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2)
      (Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hL
    have h0 : (kronecker (D : ℤ) (0 + 1) : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by
      simp [kronecker]
    have hf : (fun n : ℕ => (kronecker (D : ℤ) (n + 1 + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
        (fun k : ℕ => (kronecker (D : ℤ) (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2) := by ext k; push_cast; ring
    have hv : Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) -
        ∑ i ∈ range 1, (kronecker (D : ℤ) (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2 =
        Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) - 1 := by
      rw [Finset.sum_range_one, h0]
    rwa [hf, hv] at h
  have hkron_abs : ∀ n : ℕ, |(kronecker (D : ℤ) n : ℝ)| ≤ 1 := by
    intro n
    unfold kronecker
    have h1 : |kron2 (D : ℤ)| ≤ 1 := by
      unfold kron2; split_ifs <;> norm_num
    have h2 : |jacobiSym (D : ℤ) (n / 2 ^ n.factorization 2)| ≤ 1 := by
      rcases jacobiSym.trichotomy (D : ℤ) (n / 2 ^ n.factorization 2) with h | h | h <;>
        rw [h] <;> norm_num
    have h3 : |kronecker (D : ℤ) n| ≤ 1 := by
      unfold kronecker
      rw [abs_mul, abs_pow]
      calc |kron2 (D : ℤ)| ^ n.factorization 2 * |jacobiSym (D : ℤ) (n / 2 ^ n.factorization 2)|
          ≤ 1 ^ n.factorization 2 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _) h2 (abs_nonneg _) (by positivity)
        _ = 1 := by simp
    exact_mod_cast h3
  have hge : -(Real.pi ^ 2 / 6 - 1) ≤ Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) - 1 := by
    have hneg_tail := htail.neg
    refine hasSum_le (fun k => ?_) hneg_tail hL_tail
    have hle := (abs_le.mp (hkron_abs (k + 2))).1
    have hpos : (0 : ℝ) < ((k : ℝ) + 2) ^ 2 := by positivity
    rw [show -((1 : ℝ) / ((k : ℝ) + 2) ^ 2) = (-1 : ℝ) / ((k : ℝ) + 2) ^ 2 by ring]
    exact div_le_div_of_nonneg_right hle hpos.le
  have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpos_val : 0 < Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D) := by linarith
  have hden_pos : 0 < (D : ℝ) ^ 2 * Real.sqrt D := by
    have : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    positivity
  have hnum_pos : 0 < Real.pi ^ 2 * (b D : ℝ) := (div_pos_iff_of_pos_right hden_pos).mp hpos_val
  have hb_real : (0 : ℝ) < (b D : ℝ) := by nlinarith [Real.pi_pos]
  exact_mod_cast hb_real

/-! ### Section 4: Divisibility of `b D` for fundamental discriminants -/

private lemma four_dvd_b_odd_fund {D : ℕ} (hD1 : 1 < D) (hD4 : D % 4 = 1) (hsq : Squarefree D) :
    (4 : ℤ) ∣ b D := by
  have hD : IsFundamental D := Or.inl ⟨hD4, hsq⟩
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < (D : ℤ).natAbs := by simpa using hD1
  have hsum0 : ∑ a ∈ range D, kron (D : ℤ) a = 0 := by
    simpa using kron_fund_sum_zero hfund hgt
  rw [b_eq_sum_range hD1 hD]
  set k := (D - 1) / 2
  have hD_eq : D = 2 * k + 1 := by omega
  have hpair_fn : ∀ f : ℕ → ℤ, f 0 = 0 →
      (∑ a ∈ range D, f a) = ∑ i ∈ Icc 1 k, (f i + f (D - i)) := by
    intro f hf0
    have hsplit : range D = insert 0 (Icc 1 k ∪ Icc (k + 1) (2 * k)) := by
      ext x; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 k) (Icc (k + 1) (2 * k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hsplit, sum_insert (by simp), hf0, zero_add, sum_union hdisj]
    have hrev : ∑ a ∈ Icc (k + 1) (2 * k), f a = ∑ i ∈ Icc 1 k, f (D - i) := by
      refine sum_bij (fun a _ => D - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [mem_Icc] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [mem_Icc] at ha₁ ha₂; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨D - i, by simp; omega, by omega⟩
      · intro a ha; simp only [mem_Icc] at ha; congr 1; omega
    rw [hrev, ← sum_add_distrib]
  have hkron_sym : ∀ i ∈ Icc 1 k, kron (D : ℤ) (D - i) = kron (D : ℤ) i := by
    intro i hi
    simp only [mem_Icc] at hi
    have hsub := kron_fund_sub hfund hgt (a := i) (by simpa using (show i ≤ D by omega))
    have hpos : (0 : ℤ) < (D : ℤ) := by omega
    rwa [if_pos hpos, one_mul, Int.natAbs_natCast] at hsub
  have hhalf_zero : ∑ i ∈ Icc 1 k, kron (D : ℤ) i = 0 := by
    have h1 := hpair_fn (fun a => kron (D : ℤ) a) (by simp [kron])
    rw [hsum0] at h1
    have h2 : ∑ i ∈ Icc 1 k, (kron (D : ℤ) i + kron (D : ℤ) (D - i)) =
        2 * ∑ i ∈ Icc 1 k, kron (D : ℤ) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => by rw [hkron_sym i hi]; ring
    rw [h2] at h1
    omega
  rw [hpair_fn (fun a => kron (D : ℤ) a * (a : ℤ) ^ 2) (by simp [kron])]
  have hrewrite : ∑ i ∈ Icc 1 k, (kron (D : ℤ) i * (i : ℤ) ^ 2 +
      kron (D : ℤ) (D - i) * ((D - i : ℕ) : ℤ) ^ 2) =
      (D : ℤ) ^ 2 * (∑ i ∈ Icc 1 k, kron (D : ℤ) i) +
      ∑ i ∈ Icc 1 k, kron (D : ℤ) i * (2 * (i : ℤ) * ((i : ℤ) - (D : ℤ))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hkron_sym i hi]
    simp only [mem_Icc] at hi
    have hsub : ((D - i : ℕ) : ℤ) = (D : ℤ) - (i : ℤ) := by omega
    rw [hsub]; ring
  rw [hrewrite, hhalf_zero, mul_zero, zero_add]
  refine Finset.dvd_sum fun i _ => ?_
  have heven : (2 : ℤ) ∣ (i : ℤ) * ((i : ℤ) - (D : ℤ)) := by
    by_cases hi2 : i % 2 = 0
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨t, ht⟩ := heven
  exact ⟨kron (D : ℤ) i * t, by
    rw [show 2 * (i : ℤ) * ((i : ℤ) - (D : ℤ)) = 2 * ((i : ℤ) * ((i : ℤ) - (D : ℤ))) by ring, ht]; ring⟩

private lemma prime_dvd_b_prime_gt_five {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : p ≠ 5) :
    (p : ℤ) ∣ b p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp13 : 13 ≤ p := by
    have hp2 := hp.two_le
    by_contra hlt
    interval_cases p <;> first | omega | norm_num at hp
  have hD : IsFundamental p := Or.inl ⟨hp4, hp.squarefree⟩
  rw [b_eq_sum_range hp.one_lt hD]
  -- Work in ZMod p: show (∑ a ∈ range p, kron p a * a^2 : ZMod p) = 0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  -- Find g : (ZMod p)ˣ with g ^ 4 ≠ 1 (since x^4 = 1 has ≤ 4 solutions in ZMod p, and p - 1 ≥ 12)
  have hex_g : ∃ g : ZMod p, g ≠ 0 ∧ g ^ 4 ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (univ.filter (fun x : ZMod p => x ≠ 0)).card ≤ 4 := by
      by_cases hneg1 : ∃ i : ZMod p, i ^ 2 = -1
      · obtain ⟨i, hi⟩ := hneg1
        have hinc : univ.filter (fun x : ZMod p => x ≠ 0) ⊆ ({1, -1, i, -i} : Finset (ZMod p)) := by
          intro x hx
          have hx4 : x ^ 4 = 1 := hall x (mem_filter.mp hx).2
          have hfac : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by
            rw [show (x ^ 2 - 1) * (x ^ 2 + 1) = x ^ 4 - 1 by ring, hx4, sub_self]
          simp only [mem_insert, mem_singleton]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · have hsq1 : (x - 1) * (x + 1) = 0 := by
              rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring, h1]
            rcases mul_eq_zero.mp hsq1 with ha | hb
            · left; exact sub_eq_zero.mp ha
            · right; left; exact eq_neg_of_add_eq_zero_left hb
          · have hsqi : (x - i) * (x + i) = 0 := by
              rw [show (x - i) * (x + i) = x ^ 2 - i ^ 2 by ring, hi, sub_neg_eq_add, h2]
            rcases mul_eq_zero.mp hsqi with ha | hb
            · right; right; left; exact sub_eq_zero.mp ha
            · right; right; right; exact eq_neg_of_add_eq_zero_left hb
        calc (univ.filter (fun x : ZMod p => x ≠ 0)).card
            ≤ ({1, -1, i, -i} : Finset (ZMod p)).card := card_le_card hinc
          _ ≤ 4 := by
              refine (card_insert_le _ _).trans ?_
              have := card_insert_le (-1 : ZMod p) {i, -i}
              have := card_insert_le i {-i}
              simp at *; omega
      · push Not at hneg1
        have hinc : univ.filter (fun x : ZMod p => x ≠ 0) ⊆ ({1, -1} : Finset (ZMod p)) := by
          intro x hx
          have hx4 : x ^ 4 = 1 := hall x (mem_filter.mp hx).2
          have hfac : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by
            rw [show (x ^ 2 - 1) * (x ^ 2 + 1) = x ^ 4 - 1 by ring, hx4, sub_self]
          simp only [mem_insert, mem_singleton]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · have hsq1 : (x - 1) * (x + 1) = 0 := by
              rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring, h1]
            rcases mul_eq_zero.mp hsq1 with ha | hb
            · left; exact sub_eq_zero.mp ha
            · right; exact eq_neg_of_add_eq_zero_left hb
          · exact absurd (eq_neg_of_add_eq_zero_left h2) (hneg1 x)
        calc (univ.filter (fun x : ZMod p => x ≠ 0)).card
            ≤ ({1, -1} : Finset (ZMod p)).card := card_le_card hinc
          _ ≤ 2 := card_le_two
          _ ≤ 4 := by decide
    have hcard_nz : (univ.filter (fun x : ZMod p => x ≠ 0)).card = p - 1 := by
      have : univ.filter (fun x : ZMod p => x ≠ 0) = univ.erase 0 := by
        ext x; simp
      rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  obtain ⟨g, hg0, hg4⟩ := hex_g
  have hsum_zmod : (∑ a ∈ range p, (kron (p : ℤ) a : ZMod p) * (a : ZMod p) ^ 2) =
      ∑ x : ZMod p, (jacobiSym (x.val : ℤ) p : ZMod p) * x ^ 2 := by
    rw [← sum_zmod_eq_sum_range p]
    refine sum_congr rfl fun x _ => ?_
    rw [kron_prime_pos hp hp4, ZMod.natCast_zmod_val]
  rw [hsum_zmod]
  set S : ZMod p := ∑ x : ZMod p, (jacobiSym (x.val : ℤ) p : ZMod p) * x ^ 2
  set c : ZMod p := (jacobiSym (g.val : ℤ) p : ZMod p) * g ^ 2
  have hc_ne1 : c ≠ 1 := by
    intro h
    have hsq : c ^ 2 = 1 := by rw [h, one_pow]
    have hj_sq : (jacobiSym (g.val : ℤ) p : ZMod p) ^ 2 = 1 := by
      have hcop : (g.val : ℤ).gcd p = 1 := by
        have hnd : ¬ p ∣ g.val := fun hdvd => hg0 (by
          rw [← ZMod.natCast_zmod_val g]
          exact (ZMod.natCast_eq_zero_iff g.val p).mpr hdvd)
        rw [Int.gcd_natCast_natCast]
        exact (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hj_int : jacobiSym (g.val : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hcop
      rw [← Int.cast_pow, hj_int, Int.cast_one]
    have : g ^ 4 = 1 := by
      dsimp only [c] at hsq
      rw [mul_pow, hj_sq, one_mul, ← pow_mul] at hsq
      exact hsq
    exact hg4 this
  have hmul : c * S = S := by
    calc c * S = ∑ x : ZMod p, c * ((jacobiSym (x.val : ℤ) p : ZMod p) * x ^ 2) := mul_sum ..
      _ = ∑ x : ZMod p, (jacobiSym ((g * x).val : ℤ) p : ZMod p) * (g * x) ^ 2 := by
          refine sum_congr rfl fun x _ => ?_
          dsimp only [c]
          have hj : jacobiSym ((g * x).val : ℤ) p = jacobiSym (g.val : ℤ) p * jacobiSym (x.val : ℤ) p := by
            rw [← jacobiSym.mul_left, ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left]
            push_cast; rfl
          rw [hj]; push_cast; ring
      _ = S := Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) _ _ fun _ => rfl
  have hsub : (c - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne1)

private lemma self_dvd_b_odd_fund {D : ℕ} (hD1 : 1 < D) (hD4 : D % 4 = 1) (hsq : Squarefree D)
    (hD5 : D ≠ 5) : (D : ℤ) ∣ b D := by
  have hD : IsFundamental D := Or.inl ⟨hD4, hsq⟩
  have hfund := isFundSigned_of_isFundamental hD
  by_cases hprime : D.Prime
  · exact prime_dvd_b_prime_gt_five hprime hD4 hD5
  · -- D is composite squarefree with D % 4 = 1; show p ∣ b D for every prime p ∣ D
    have hprod_pf : ∏ p ∈ D.primeFactors, p = D := Nat.prod_primeFactors_of_squarefree hsq
    have hp_dvd_b : ∀ p ∈ D.primeFactors, (p : ℤ) ∣ b D := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp_mem
      set M := D / p
      have hDM : p * M = D := Nat.mul_div_cancel' hp_dvd
      have hM_gt1 : 1 < M := by
        by_contra hle
        have hM1 : M = 1 := by
          have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hDM; omega
          omega
        rw [hM1, mul_one] at hDM
        exact hprime (hDM ▸ hp)
      have hcop : p.Coprime M := by
        refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hpp : p * p ∣ D := by rw [← hDM]; exact mul_dvd_mul_left p hdvd
        exact hp.not_isUnit (hsq p hpp)
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd; omega; exact hodd
      have hsq_M : Squarefree M := (hDM ▸ hsq).of_mul_right
      -- Split D = d₁ * d₂ with |d₁| = p, |d₂| = M
      let d₁ : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)
      let d₂ : ℤ := if p % 4 = 1 then (M : ℤ) else -(M : ℤ)
      have hd1_prime : IsPrimeDisc d₁ := by
        dsimp only [d₁]; split_ifs with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, h1, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, by omega, rfl⟩)))
      have hd2_fund : IsFundSigned d₂ := by
        dsimp only [d₂]; split_ifs with h1
        · left; refine ⟨?_, by simpa using hsq_M⟩
          have : (p * M) % 4 = 1 := hDM.symm ▸ hD4
          rw [Nat.mul_mod, h1] at this; omega
        · left; refine ⟨?_, by simpa using hsq_M⟩
          have hp3 : p % 4 = 3 := by omega
          have : (p * M) % 4 = 1 := hDM.symm ▸ hD4
          rw [Nat.mul_mod, hp3] at this
          have hM3 : M % 4 = 3 := by omega
          omega
      have hD_eq_prod : (D : ℤ) = d₁ * d₂ := by
        dsimp only [d₁, d₂]; split_ifs <;> · rw [← hDM]; push_cast; ring
      have hd2_abs : d₂.natAbs = M := by dsimp only [d₂]; split_ifs <;> simp
      have hd2_gt : 1 < d₂.natAbs := hd2_abs.symm ▸ hM_gt1
      -- Show b D ≡ 0 (mod p)
      rw [b_eq_sum_range hD1 hD, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero M := ⟨(by omega : M ≠ 0)⟩
      -- Sum over range D = range (p * M) via (a, t) ∈ range p × range M ↦ a + p * t
      have hbij : ∑ n ∈ range D, kron (D : ℤ) n * (n : ℤ) ^ 2 =
          ∑ a ∈ range p, ∑ t ∈ range M, kron (D : ℤ) (a + p * t) * ((a + p * t : ℕ) : ℤ) ^ 2 := by
        rw [← sum_product']
        refine sum_bij (fun n _ => (n % p, n / p)) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [mem_product, mem_range] at hn ⊢
          refine ⟨Nat.mod_lt n hp.pos, ?_⟩
          rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, hDM]; exact hn
        · intro n₁ _ n₂ _ h
          simp only [Prod.mk.injEq] at h
          have h1 := Nat.div_add_mod n₁ p
          have h2 := Nat.div_add_mod n₂ p
          rw [h.1, h.2] at h1; linarith
        · intro ⟨a, t⟩ hat
          simp only [mem_product, mem_range] at hat
          refine ⟨a + p * t, mem_range.mpr (by nlinarith), ?_⟩
          ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hat.1]
          · simp [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hat.1]
        · intro n _
          have := Nat.mod_add_div n p
          rw [this]
      rw [hbij]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      refine sum_eq_zero fun a _ => ?_
      have hterm_mod : ∀ t ∈ range M,
          ((kron (D : ℤ) (a + p * t) : ZMod p) * (((a + p * t : ℕ) : ZMod p)) ^ 2) =
          (kron d₁ a : ZMod p) * (a : ZMod p) ^ 2 * (kron d₂ (a + p * t) : ZMod p) := by
        intro t _
        rw [hD_eq_prod, kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime))
          (isFundSigned_mod4 hd2_fund)]
        have hk1 : kron d₁ (a + p * t) = kron d₁ a := by
          have hd1_abs : d₁.natAbs = p := by dsimp only [d₁]; split_ifs <;> simp
          rw [← kron_primeDisc_mod hd1_prime, hd1_abs, Nat.add_mul_mod_self_left,
            ← hd1_abs, kron_primeDisc_mod hd1_prime]
        rw [hk1]
        have hap : ((a + p * t : ℕ) : ZMod p) = (a : ZMod p) := by
          push_cast; simp
        rw [hap]; push_cast; ring
      rw [sum_congr rfl hterm_mod, ← mul_sum]
      have hsum_d2 : (∑ t ∈ range M, kron d₂ (a + p * t)) = 0 := by
        have hsum_zmod : ∑ t ∈ range M, kron d₂ (a + p * t) =
            ∑ x : ZMod M, kron d₂ ((a : ZMod M) + (p : ZMod M) * x).val := by
          rw [← sum_zmod_eq_sum_range M]
          refine sum_congr rfl fun x _ => ?_
          have hval : ((a : ZMod M) + (p : ZMod M) * x).val = (a + p * x.val) % M := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
          have hmod_M : kron d₂ ((a + p * x.val) % M) = kron d₂ (a + p * x.val) := by
            have h := kron_fund_mod hd2_fund hd2_gt (a + p * x.val)
            rwa [hd2_abs] at h
          rw [hval, hmod_M]
        rw [hsum_zmod]
        have hu : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr hcop
        obtain ⟨pu, hpu⟩ := hu
        let e : ZMod M ≃ ZMod M :=
          { toFun := fun x => (a : ZMod M) + (pu : ZMod M) * x
            invFun := fun y => (↑pu⁻¹ : ZMod M) * (y - (a : ZMod M))
            left_inv := fun x => by simp [← mul_assoc]
            right_inv := fun y => by simp [← mul_assoc] }
        have heq : ∑ x : ZMod M, kron d₂ ((a : ZMod M) + (p : ZMod M) * x).val =
            ∑ y : ZMod M, kron d₂ y.val := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          change kron d₂ ((a : ZMod M) + (p : ZMod M) * x).val =
            kron d₂ ((a : ZMod M) + (pu : ZMod M) * x).val
          rw [hpu]
        rw [heq, sum_zmod_eq_sum_range M, ← hd2_abs]
        exact kron_fund_sum_zero hd2_fund hd2_gt
      have hsum_z : (∑ t ∈ range M, (kron d₂ (a + p * t) : ZMod p)) = 0 := by
        rw [← Int.cast_sum, hsum_d2, Int.cast_zero]
      rw [hsum_z, mul_zero]
    -- Product of distinct primes dividing b D divides b D
    have hprod_dvd : (∏ p ∈ D.primeFactors, (p : ℤ)) ∣ b D := by
      refine Finset.prod_dvd_of_coprime ?_ hp_dvd_b
      intro p hp q hq hpq
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact_mod_cast (Nat.coprime_primes hpp hqp).mpr hpq
    rw [← Nat.cast_prod, hprod_pf] at hprod_dvd
    exact hprod_dvd

private lemma four_mul_dvd_b_four_mul {m : ℕ} (hsq : Squarefree m) (hm3 : m % 4 = 3) :
    (4 * (4 * m : ℕ) : ℤ) ∣ b (4 * m) := by
  have hm_ge3 : 3 ≤ m := by omega
  have hD : IsFundamental (4 * m) := Or.inr ⟨m, rfl, hsq, Or.inr hm3⟩
  have hD_gt : 1 < 4 * m := by omega
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < ((4 * m : ℕ) : ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  have hm_fund : IsFundSigned (-(m : ℤ)) := Or.inl ⟨by omega, by simpa using hsq⟩
  have hm_gt : 1 < (-(m : ℤ)).natAbs := by simp; omega
  have h4m_eq : ((4 * m : ℕ) : ℤ) = (-4) * (-(m : ℤ)) := by push_cast; ring
  -- Half-period negation: kron (4m) (i + 2m) = -kron (4m) i
  have hhalf : ∀ i : ℕ, kron ((4 * m : ℕ) : ℤ) (i + 2 * m) = -kron ((4 * m : ℕ) : ℤ) i := by
    intro i
    rw [h4m_eq, kron_mul_left (Or.inl rfl) (isFundSigned_mod4 hm_fund),
      kron_mul_left (Or.inl rfl) (isFundSigned_mod4 hm_fund)]
    have h1 : kron (-4) (i + 2 * m) = -kron (-4) i := by
      rw [kron_neg_four, kron_neg_four]
      have hmod2 : (i + 2 * m) % 2 = i % 2 := by omega
      have hmod4 : (i + 2 * m) % 4 = (i + 2) % 4 := by omega
      rw [hmod2]
      by_cases hi2 : i % 2 = 0
      · simp [hi2]
      · rw [if_neg hi2, if_neg hi2, hmod4]
        have : i % 4 = 1 ∨ i % 4 = 3 := by omega
        rcases this with h | h <;> simp [h] <;> omega
    have h2 : kron (-(m : ℤ)) (i + 2 * m) = kron (-(m : ℤ)) i := by
      have hma : (-(m : ℤ)).natAbs = m := by simp
      have hmod := kron_fund_mod hm_fund hm_gt
      rw [hma] at hmod
      rw [← hmod (i + 2 * m), show i + 2 * m = i + m * 2 by ring,
        Nat.add_mul_mod_self_left, hmod i]
    rw [h1, h2]; ring
  have hrev_half : ∀ i : ℕ, i ≤ 2 * m →
      kron ((4 * m : ℕ) : ℤ) (2 * m - i) = -kron ((4 * m : ℕ) : ℤ) i := by
    intro i hi
    have hsub := kron_fund_sub hfund hgt (a := 2 * m + i) (by rw [Int.natAbs_natCast]; omega)
    have hpos : (0 : ℤ) < ((4 * m : ℕ) : ℤ) := by omega
    rw [if_pos hpos, one_mul, Int.natAbs_natCast] at hsub
    rw [show 2 * m - i = 4 * m - (2 * m + i) by omega, hsub, add_comm, hhalf]
  rw [b_eq_sum_range hD_gt hD]
  -- Split range (4 * m) into range (2 * m) and [2*m, 4*m)
  have hsplit1 : ∑ i ∈ range (4 * m), kron ((4 * m : ℕ) : ℤ) i * (i : ℤ) ^ 2 =
      -4 * (m : ℤ) * ∑ i ∈ range (2 * m), kron ((4 * m : ℕ) : ℤ) i * ((i : ℤ) + (m : ℤ)) := by
    nth_rewrite 1 [show 4 * m = 2 * m + 2 * m by omega]
    rw [sum_range_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm (2 * m) i, hhalf i]
    push_cast; ring
  rw [hsplit1]
  -- Pair i and 2 * m - i inside range (2 * m)
  have hsplit2 : ∑ i ∈ range (2 * m), kron ((4 * m : ℕ) : ℤ) i * ((i : ℤ) + (m : ℤ)) =
      2 * ∑ i ∈ Icc 1 (m - 1), kron ((4 * m : ℕ) : ℤ) i * ((i : ℤ) - (m : ℤ)) := by
    have hpart : range (2 * m) = insert 0 (insert m (Icc 1 (m - 1) ∪ Icc (m + 1) (2 * m - 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 (m - 1)) (Icc (m + 1) (2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hpart, sum_insert (by simp; omega), sum_insert (by simp; omega)]
    have h0 : kron ((4 * m : ℕ) : ℤ) 0 = 0 := rfl
    have hm0 : kron ((4 * m : ℕ) : ℤ) m = 0 := by
      rw [h4m_eq, kron_mul_left (Or.inl rfl) (isFundSigned_mod4 hm_fund)]
      have : kron (-(m : ℤ)) m = 0 := by
        simpa using kron_fund_self hm_fund hm_gt
      rw [this, mul_zero]
    rw [h0, hm0, zero_mul, zero_mul, zero_add, zero_add, sum_union hdisj]
    have hbij : ∑ j ∈ Icc (m + 1) (2 * m - 1), kron ((4 * m : ℕ) : ℤ) j * ((j : ℤ) + (m : ℤ)) =
        ∑ i ∈ Icc 1 (m - 1), (-kron ((4 * m : ℕ) : ℤ) i) * ((3 * (m : ℤ)) - (i : ℤ)) := by
      refine sum_bij (fun j _ => 2 * m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨2 * m - i, by simp; omega, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        have hr := hrev_half (2 * m - j) (by omega)
        rw [show 2 * m - (2 * m - j) = j by omega] at hr
        rw [hr]
        have hj_eq : (j : ℤ) + (m : ℤ) = 3 * (m : ℤ) - ((2 * m - j : ℕ) : ℤ) := by omega
        rw [hj_eq]
    rw [hbij, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [hsplit2]
  have hdvd2 : (2 : ℤ) ∣ ∑ i ∈ Icc 1 (m - 1), kron ((4 * m : ℕ) : ℤ) i * ((i : ℤ) - (m : ℤ)) := by
    refine Finset.dvd_sum fun i _ => ?_
    by_cases hi2 : i % 2 = 0
    · have hk0 : kron ((4 * m : ℕ) : ℤ) i = 0 := by
        rw [h4m_eq, kron_mul_left (Or.inl rfl) (isFundSigned_mod4 hm_fund),
          kron_neg_four, if_pos hi2, zero_mul]
      rw [hk0, zero_mul]; exact dvd_zero 2
    · exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨t, ht⟩ := hdvd2
  rw [ht]
  refine ⟨-t, ?_⟩
  push_cast; ring

private lemma four_mul_dvd_b_eight_mul {m : ℕ} (hsq : Squarefree m) (hm_odd : m % 2 = 1) (hm1 : 1 < m) :
    (4 * (8 * m : ℕ) : ℤ) ∣ b (8 * m) := by
  have hm_ge3 : 3 ≤ m := by omega
  have hD : IsFundamental (8 * m) := by
    right; refine ⟨2 * m, by ring, ?_, by omega⟩
    have hcop : (2 : ℕ).Coprime m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)
    exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hsq⟩
  have hD_gt : 1 < 8 * m := by omega
  have hfund := isFundSigned_of_isFundamental hD
  have hgt : 1 < ((8 * m : ℕ) : ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  let d₁ : ℤ := if m % 4 = 1 then 8 else -8
  let d₂ : ℤ := if m % 4 = 1 then (m : ℤ) else -(m : ℤ)
  have hd1_prime : IsPrimeDisc d₁ := by dsimp only [d₁]; split_ifs <;> simp [IsPrimeDisc]
  have hd2_fund : IsFundSigned d₂ := by
    dsimp only [d₂]; split_ifs with h1
    · exact Or.inl ⟨by omega, by simpa using hsq⟩
    · exact Or.inl ⟨by omega, by simpa using hsq⟩
  have hd2_abs : d₂.natAbs = m := by dsimp only [d₂]; split_ifs <;> simp
  have hd2_gt : 1 < d₂.natAbs := hd2_abs.symm ▸ hm1
  have h8m_eq : ((8 * m : ℕ) : ℤ) = d₁ * d₂ := by
    dsimp only [d₁, d₂]; split_ifs <;> · push_cast; ring
  have hhalf : ∀ i : ℕ, kron ((8 * m : ℕ) : ℤ) (i + 4 * m) = -kron ((8 * m : ℕ) : ℤ) i := by
    intro i
    rw [h8m_eq, kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund),
      kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund)]
    have h1 : kron d₁ (i + 4 * m) = -kron d₁ i := by
      dsimp only [d₁]
      have hmod2 : (i + 4 * m) % 2 = i % 2 := by omega
      have hmod8 : (i + 4 * m) % 8 = (i + 4) % 8 := by omega
      split_ifs
      · rw [kron_eight, kron_eight, hmod2]
        by_cases hi2 : i % 2 = 0
        · simp [hi2]
        · rw [if_neg hi2, if_neg hi2, hmod8]
          have : i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 := by omega
          rcases this with h | h | h | h <;> simp [h] <;> omega
      · rw [kron_neg_eight, kron_neg_eight, hmod2]
        by_cases hi2 : i % 2 = 0
        · simp [hi2]
        · rw [if_neg hi2, if_neg hi2, hmod8]
          have : i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 := by omega
          rcases this with h | h | h | h <;> simp [h] <;> omega
    have h2 : kron d₂ (i + 4 * m) = kron d₂ i := by
      rw [← kron_fund_mod hd2_fund hd2_gt, hd2_abs, show i + 4 * m = i + m * 4 by ring,
        Nat.add_mul_mod_self_left, ← hd2_abs, kron_fund_mod hd2_fund hd2_gt]
    rw [h1, h2]; ring
  have hrev_half : ∀ i : ℕ, i ≤ 4 * m →
      kron ((8 * m : ℕ) : ℤ) (4 * m - i) = -kron ((8 * m : ℕ) : ℤ) i := by
    intro i hi
    have hsub := kron_fund_sub hfund hgt (a := 4 * m + i) (by rw [Int.natAbs_natCast]; omega)
    have hpos : (0 : ℤ) < ((8 * m : ℕ) : ℤ) := by omega
    rw [if_pos hpos, one_mul, Int.natAbs_natCast] at hsub
    rw [show 4 * m - i = 8 * m - (4 * m + i) by omega, hsub, add_comm, hhalf]
  rw [b_eq_sum_range hD_gt hD]
  have hsplit1 : ∑ i ∈ range (8 * m), kron ((8 * m : ℕ) : ℤ) i * (i : ℤ) ^ 2 =
      -8 * (m : ℤ) * ∑ i ∈ range (4 * m), kron ((8 * m : ℕ) : ℤ) i * ((i : ℤ) + 2 * (m : ℤ)) := by
    nth_rewrite 1 [show 8 * m = 4 * m + 4 * m by omega]
    rw [sum_range_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm (4 * m) i, hhalf i]
    push_cast; ring
  rw [hsplit1]
  have hsplit2 : ∑ i ∈ range (4 * m), kron ((8 * m : ℕ) : ℤ) i * ((i : ℤ) + 2 * (m : ℤ)) =
      2 * ∑ i ∈ Icc 1 (2 * m - 1), kron ((8 * m : ℕ) : ℤ) i * ((i : ℤ) - 2 * (m : ℤ)) := by
    have hpart : range (4 * m) =
        insert 0 (insert (2 * m) (Icc 1 (2 * m - 1) ∪ Icc (2 * m + 1) (4 * m - 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 (2 * m - 1)) (Icc (2 * m + 1) (4 * m - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hpart, sum_insert (by simp; omega), sum_insert (by simp; omega)]
    have h0 : kron ((8 * m : ℕ) : ℤ) 0 = 0 := rfl
    have h2m0 : kron ((8 * m : ℕ) : ℤ) (2 * m) = 0 := by
      rw [h8m_eq, kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund)]
      dsimp only [d₁]; split_ifs
      · rw [kron_eight, if_pos (by omega), zero_mul]
      · rw [kron_neg_eight, if_pos (by omega), zero_mul]
    rw [h0, h2m0, zero_mul, zero_mul, zero_add, zero_add, sum_union hdisj]
    have hbij : ∑ j ∈ Icc (2 * m + 1) (4 * m - 1), kron ((8 * m : ℕ) : ℤ) j * ((j : ℤ) + 2 * (m : ℤ)) =
        ∑ i ∈ Icc 1 (2 * m - 1), (-kron ((8 * m : ℕ) : ℤ) i) * (6 * (m : ℤ) - (i : ℤ)) := by
      refine sum_bij (fun j _ => 4 * m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨4 * m - i, by simp; omega, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        have hr := hrev_half (4 * m - j) (by omega)
        rw [show 4 * m - (4 * m - j) = j by omega] at hr
        rw [hr]
        have hj_eq : (j : ℤ) + 2 * (m : ℤ) = 6 * (m : ℤ) - ((4 * m - j : ℕ) : ℤ) := by omega
        rw [hj_eq]
    rw [hbij, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [hsplit2]
  -- Pair i and 2 * m - i inside Icc 1 (2 * m - 1) to get an extra factor of 2!
  have hdvd2 : (2 : ℤ) ∣ ∑ i ∈ Icc 1 (2 * m - 1), kron ((8 * m : ℕ) : ℤ) i * ((i : ℤ) - 2 * (m : ℤ)) := by
    have hpart : Icc 1 (2 * m - 1) = insert m (Icc 1 (m - 1) ∪ Icc (m + 1) (2 * m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (m - 1)) (Icc (m + 1) (2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hpart, sum_insert (by simp; omega)]
    have hm0 : kron ((8 * m : ℕ) : ℤ) m = 0 := by
      rw [h8m_eq, kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund)]
      have : kron d₂ m = 0 := by rw [← hd2_abs]; exact kron_fund_self hd2_fund hd2_gt
      rw [this, mul_zero]
    rw [hm0, zero_mul, zero_add, sum_union hdisj]
    have hbij : ∑ j ∈ Icc (m + 1) (2 * m - 1), kron ((8 * m : ℕ) : ℤ) j * ((j : ℤ) - 2 * (m : ℤ)) =
        ∑ i ∈ Icc 1 (m - 1), kron ((8 * m : ℕ) : ℤ) (2 * m - i) * (-(i : ℤ)) := by
      refine sum_bij (fun j _ => 2 * m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨2 * m - i, by simp; omega, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        rw [show 2 * m - (2 * m - j) = j by omega]
        congr 1; omega
    rw [hbij, ← sum_add_distrib]
    refine Finset.dvd_sum fun i hi => ?_
    simp only [mem_Icc] at hi
    -- Both kron (8m) i and kron (8m) (2m - i) are equal mod 2!
    have hsame_mod2 : (kron ((8 * m : ℕ) : ℤ) (2 * m - i)) % 2 = (kron ((8 * m : ℕ) : ℤ) i) % 2 := by
      rw [h8m_eq, kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund),
        kron_mul_left (isFundSigned_mod4 (isPrimeDisc_isFundSigned hd1_prime)) (isFundSigned_mod4 hd2_fund)]
      have hk1 : (kron d₁ (2 * m - i)) % 2 = (kron d₁ i) % 2 := by
        dsimp only [d₁]
        have hpar : (2 * m - i) % 2 = i % 2 := by omega
        split_ifs
        · rw [kron_eight, kron_eight, hpar]
          by_cases hi2 : i % 2 = 0
          · simp [hi2]
          · rw [if_neg hi2, if_neg hi2]; split_ifs <;> decide
        · rw [kron_neg_eight, kron_neg_eight, hpar]
          by_cases hi2 : i % 2 = 0
          · simp [hi2]
          · rw [if_neg hi2, if_neg hi2]; split_ifs <;> decide
      have hk2 : kron d₂ (2 * m - i) = (if 0 < d₂ then 1 else -1) * kron d₂ i := by
        have hmod : (2 * m - i) % d₂.natAbs = (d₂.natAbs - i) % d₂.natAbs := by
          rw [hd2_abs]
          have : 2 * m - i = (m - i) + m := by omega
          rw [this, Nat.add_mod_right]
        rw [← kron_fund_mod hd2_fund hd2_gt, hmod, kron_fund_mod hd2_fund hd2_gt,
          kron_fund_sub hd2_fund hd2_gt (by rw [hd2_abs]; omega)]
      have hk2_mod : kron d₂ (2 * m - i) % 2 = kron d₂ i % 2 := by
        rw [hk2]; split_ifs <;> omega
      rw [Int.mul_emod (kron d₁ (2 * m - i)), Int.mul_emod (kron d₁ i), hk1, hk2_mod]
    have hval1 : ((i : ℤ) - 2 * (m : ℤ)) % 2 = (-(i : ℤ)) % 2 := by omega
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.add_emod, Int.mul_emod (kron _ i), Int.mul_emod (kron _ (2 * m - i)), hsame_mod2, hval1]
    omega
  obtain ⟨t, ht⟩ := hdvd2
  rw [ht]
  refine ⟨-t, ?_⟩
  push_cast; ring

private lemma four_mul_dvd_b_fund {D : ℕ} (hD1 : 1 < D) (hD : IsFundamental D)
    (hD5 : D ≠ 5) (hD8 : D ≠ 8) : (4 * (D : ℤ)) ∣ b D := by
  rcases hD with ⟨hD4, hsq⟩ | ⟨m, rfl, hsq, hm⟩
  · have h4 : (4 : ℤ) ∣ b D := four_dvd_b_odd_fund hD1 hD4 hsq
    have hself : (D : ℤ) ∣ b D := self_dvd_b_odd_fund hD1 hD4 hsq hD5
    have hcop : IsCoprime (4 : ℤ) (D : ℤ) := by
      have : (4 : ℕ).Coprime D := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 2
      exact Nat.isCoprime_iff_coprime.mpr this
    exact hcop.mul_dvd h4 hself
  · rcases hm with hm2 | hm3
    · obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hk_odd : k % 2 = 1 := by
        by_contra h2k
        have h4 : 2 * 2 ∣ 2 * k := mul_dvd_mul_left 2 (Nat.dvd_of_mod_eq_zero (by omega))
        exact Nat.prime_two.not_isUnit (hsq 2 h4)
      have hk1 : 1 < k := by
        have : k ≠ 0 := by omega
        have : k ≠ 1 := by intro h; subst h; exact hD8 rfl
        omega
      have hsq_k : Squarefree k := hsq.of_mul_right
      have heq : 4 * (2 * k) = 8 * k := by ring
      rw [heq]
      simpa using four_mul_dvd_b_eight_mul hsq_k hk_odd hk1
    · simpa using four_mul_dvd_b_four_mul hsq hm3

private lemma b_five : b 5 = 4 := by
  have h5 : Nat.Prime 5 := by decide
  rw [b_eq_sum_range (by decide) (Or.inl ⟨rfl, h5.squarefree⟩)]
  have hk5 : ∀ n : ℕ, kron 5 n = jacobiSym (n : ℤ) 5 := fun n => by
    simpa using kron_prime_pos h5 rfl n
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, hk5]
  have j0 : jacobiSym 0 5 = 0 := jacobiSym.zero_left (by decide)
  have j1 : jacobiSym 1 5 = 1 := jacobiSym.one_left 5
  have j2 : jacobiSym 2 5 = -1 := by
    rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have j3 : jacobiSym 3 5 = -1 := by
    have hqr := jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide : 5 % 4 = 1)
    push_cast at hqr
    rw [hqr, jacobiSym.mod_left' (a₁ := 5) (a₂ := 2) (b := 3) (by decide),
      jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have j4 : jacobiSym 4 5 = 1 := jacobiSym.at_four (by decide)
  rw [j0, j1, j2, j3, j4]; norm_num

private lemma b_eight : b 8 = 16 := by
  have hD : IsFundamental 8 := Or.inr ⟨2, rfl, Nat.prime_two.squarefree, Or.inl rfl⟩
  rw [b_eq_sum_range (by decide) hD]
  simp only [show ((8 : ℕ) : ℤ) = 8 by rfl, kron_eight, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-! ### Section 5: Non-fundamental discriminants `D = f^2 * D₀` and Main Theorem -/

private lemma sq_mod_four (n : ℕ) : ((n ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((n ^ 2 : ℕ) : ℤ) % 4 = 1 := by
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with h | h
  · left; obtain ⟨q, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    rw [show (2 * q) ^ 2 = 4 * q ^ 2 by ring]; push_cast; omega
  · right; obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]; push_cast; omega

private lemma kronecker_sq_eq {f n : ℕ} (hf : 0 < f) (hn : 0 < n) :
    kronecker ((f ^ 2 : ℕ) : ℤ) n = if n.Coprime f then 1 else 0 := by
  unfold kronecker
  set v := n.factorization 2
  set m := n / 2 ^ v
  have hmn : 2 ^ v * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_ne : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmn; omega
  have : NeZero m := ⟨hm_ne⟩
  have hm_odd : m % 2 = 1 := by
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega
  by_cases hf2 : f % 2 = 0
  · have hk2 : kron2 ((f ^ 2 : ℕ) : ℤ) = 0 := by
      unfold kron2
      have : ((f ^ 2 : ℕ) : ℤ) % 2 = 0 := by
        obtain ⟨q, rfl⟩ : 2 ∣ f := Nat.dvd_of_mod_eq_zero hf2
        rw [show (2 * q) ^ 2 = 2 * (2 * q ^ 2) by ring]; push_cast; omega
      rw [if_pos this]
    rw [hk2]
    by_cases hn2 : n % 2 = 0
    · have hv : 1 ≤ v := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mod_eq_zero hn2)
      have hncop : ¬ n.Coprime f := by
        intro hc
        have h2 : 2 ∣ n.gcd f := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hn2) (Nat.dvd_of_mod_eq_zero hf2)
        rw [hc.gcd_eq_one] at h2; omega
      rw [zero_pow (by omega), zero_mul, if_neg hncop]
    · have hv0 : v = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      have hm_eq : m = n := by rw [hv0, pow_zero, one_mul] at hmn; exact hmn
      rw [hv0, pow_zero, one_mul, hm_eq]
      by_cases hcop : n.Coprime f
      · rw [if_pos hcop]
        have h1 : ((f ^ 2 : ℕ) : ℤ) = (f : ℤ) ^ 2 := by push_cast; ring
        rw [h1, jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop.symm)]
      · rw [if_neg hcop, jacobiSym.eq_zero_iff]
        refine ⟨hn.ne', ?_⟩
        intro hg
        have h1 : ((f ^ 2 : ℕ) : ℤ).gcd n = (f ^ 2).gcd n := Int.gcd_natCast_natCast _ _
        rw [h1] at hg
        have : (f ^ 2).Coprime n := hg
        exact hcop (Nat.Coprime.coprime_dvd_right (dvd_pow_self f (by decide)) this.symm)
  · have hf_sq8 : f ^ 2 % 8 = 1 := by
      have : f % 8 = 1 ∨ f % 8 = 3 ∨ f % 8 = 5 ∨ f % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
    have hk2 : kron2 ((f ^ 2 : ℕ) : ℤ) = 1 := by
      unfold kron2
      have h1 : ((f ^ 2 : ℕ) : ℤ) % 2 = 1 := by omega
      have h8 : ((f ^ 2 : ℕ) : ℤ) % 8 = 1 := by omega
      simp only [h1, h8]; rfl
    rw [hk2, one_pow, one_mul]
    have hcop_iff : n.Coprime f ↔ m.Coprime f := by
      rw [← hmn]
      have h2f : (2 ^ v).Coprime f :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left v
      exact ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => h2f.mul_left h⟩
    by_cases hcop : n.Coprime f
    · rw [if_pos hcop]
      have hmf : m.Coprime f := hcop_iff.mp hcop
      have h1 : ((f ^ 2 : ℕ) : ℤ) = (f : ℤ) ^ 2 := by push_cast; ring
      rw [h1, jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hmf.symm)]
    · rw [if_neg hcop, jacobiSym.eq_zero_iff]
      refine ⟨hm_ne, ?_⟩
      intro hg
      have h1 : ((f ^ 2 : ℕ) : ℤ).gcd m = (f ^ 2).gcd m := Int.gcd_natCast_natCast _ _
      rw [h1] at hg
      have hmf : m.Coprime f :=
        Nat.Coprime.coprime_dvd_right (dvd_pow_self f (by decide)) (Nat.coprime_iff_gcd_eq_one.mpr hg).symm
      exact hcop (hcop_iff.mpr hmf)

private lemma b_sq_pos {f : ℕ} (hf : 0 < f) : 0 < b (f ^ 2) := by
  unfold b
  have hmem : (1 : ℕ) ∈ Icc 1 (f ^ 2) := mem_Icc.mpr ⟨le_rfl, one_le_pow₀ hf⟩
  have h1 : kronecker ((f ^ 2 : ℕ) : ℤ) 1 * ((1 : ℕ) : ℤ) ^ 2 = 1 := by simp [kronecker]
  have hnn : ∀ i ∈ Icc 1 (f ^ 2), 0 ≤ kronecker ((f ^ 2 : ℕ) : ℤ) i * (i : ℤ) ^ 2 := by
    intro i hi
    rw [kronecker_sq_eq hf (mem_Icc.mp hi).1]
    split_ifs <;> positivity
  have hle := single_le_sum hnn hmem
  linarith

private lemma disc_sum_props {D₀ f : ℕ} (hD₀1 : 1 < D₀) (hD₀ : IsFundamental D₀) (hf : 0 < f) :
    let D := f ^ 2 * D₀
    (∀ n : ℕ, 0 < n → kronecker (D : ℤ) (n + D) = kronecker (D : ℤ) n) ∧
    (∑ i ∈ Icc 1 D, kronecker (D : ℤ) i = 0) ∧
    (∑ i ∈ Icc 1 D, kronecker (D : ℤ) i * (i : ℤ) = 0) := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    intro D
    have hfund := isFundSigned_of_isFundamental hD₀
    have hgt : 1 < (D₀ : ℤ).natAbs := by simpa using hD₀1
    have hD0_mod := isFundSigned_mod4 hfund
    have hD_pos : 0 < D := Nat.mul_pos (pow_pos hf 2) (by omega)
    have hper : ∀ n : ℕ, 0 < n → kronecker (D : ℤ) (n + D) = kronecker (D : ℤ) n := by
      intro n hn
      have hsplit : (D : ℤ) = ((f ^ 2 : ℕ) : ℤ) * (D₀ : ℤ) := by dsimp only [D]; push_cast; ring
      have hf2_mod : ((f ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((f ^ 2 : ℕ) : ℤ) % 4 = 1 := by
        have : f % 2 = 0 ∨ f % 2 = 1 := by omega
        rcases this with h | h
        · left; obtain ⟨q, rfl⟩ : 2 ∣ f := Nat.dvd_of_mod_eq_zero h
          rw [show (2 * q) ^ 2 = 4 * q ^ 2 by ring]; push_cast; omega
        · right; obtain ⟨q, rfl⟩ : ∃ q, f = 2 * q + 1 := ⟨f / 2, by omega⟩
          rw [show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]; push_cast; omega
      rw [hsplit, kronecker_mul_left hf2_mod hD0_mod, kronecker_mul_left hf2_mod hD0_mod,
        kronecker_sq_eq hf (by omega), kronecker_sq_eq hf hn]
      have hcop_eq : (n + D).Coprime f ↔ n.Coprime f := by
        have hfd : f ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_pow_self f (by decide)) _
        obtain ⟨q, hq⟩ := hfd
        rw [hq, mul_comm f q, Nat.coprime_add_mul_right_left]
      have hk0 : kronecker (D₀ : ℤ) (n + D) = kronecker (D₀ : ℤ) n := by
        have h1 : kron (D₀ : ℤ) (n + D) = kron (D₀ : ℤ) n := by
          have hmod := kron_fund_mod hfund hgt
          rw [Int.natAbs_natCast] at hmod
          have : (n + D) % D₀ = n % D₀ := by
            dsimp only [D]; rw [mul_comm, Nat.add_mul_mod_self_left]
          rw [← hmod (n + D), this, hmod n]
        simpa [kron, hn.ne', (show n + D ≠ 0 by omega)] using h1
      simp only [hcop_eq, hk0]
    -- Show ∑_{i=1}^D χ_D(i) = 0 and ∑_{i=1}^D χ_D(i) * i = 0
    have hsym : ∀ i ∈ Icc 1 (D - 1), kronecker (D : ℤ) (D - i) = kronecker (D : ℤ) i := by
      intro i hi
      simp only [mem_Icc] at hi
      have hsplit : (D : ℤ) = ((f ^ 2 : ℕ) : ℤ) * (D₀ : ℤ) := by dsimp only [D]; push_cast; ring
      have hf2_mod : ((f ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((f ^ 2 : ℕ) : ℤ) % 4 = 1 := by
        have : f % 2 = 0 ∨ f % 2 = 1 := by omega
        rcases this with h | h
        · left; obtain ⟨q, rfl⟩ : 2 ∣ f := Nat.dvd_of_mod_eq_zero h
          rw [show (2 * q) ^ 2 = 4 * q ^ 2 by ring]; push_cast; omega
        · right; obtain ⟨q, rfl⟩ : ∃ q, f = 2 * q + 1 := ⟨f / 2, by omega⟩
          rw [show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]; push_cast; omega
      rw [hsplit, kronecker_mul_left hf2_mod hD0_mod, kronecker_mul_left hf2_mod hD0_mod,
        kronecker_sq_eq hf (by omega), kronecker_sq_eq hf (by omega)]
      have hcop_eq : (D - i).Coprime f ↔ i.Coprime f := by
        have hfd : f ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_pow_self f (by decide)) _
        constructor <;> intro hc
        · rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
          by_contra hne
          set p := (i.gcd f).minFac
          have hp := Nat.minFac_prime hne
          have hpi : p ∣ i := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
          have hpf : p ∣ f := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
          have hpD : p ∣ D := dvd_trans hpf hfd
          have hpDi : p ∣ D - i := Nat.dvd_sub hpD hpi
          have := Nat.dvd_gcd hpDi hpf
          rw [hc] at this; exact hp.not_dvd_one this
        · rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
          by_contra hne
          set p := ((D - i).gcd f).minFac
          have hp := Nat.minFac_prime hne
          have hpDi : p ∣ D - i := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
          have hpf : p ∣ f := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
          have hpD : p ∣ D := dvd_trans hpf hfd
          have hpi : p ∣ i := by
            have := Nat.dvd_sub hpD hpDi
            rwa [Nat.sub_sub_self (by omega)] at this
          have := Nat.dvd_gcd hpi hpf
          rw [hc] at this; exact hp.not_dvd_one this
      have hk0 : kronecker (D₀ : ℤ) (D - i) = kronecker (D₀ : ℤ) i := by
        have h1 : kron (D₀ : ℤ) (D - i) = kron (D₀ : ℤ) i := by
          have hm : (D - i) % D₀ = (D₀ - i % D₀) % D₀ := by
            have hD0_pos : 0 < D₀ := by omega
            have hdiv : D₀ ∣ D := by dsimp only [D]; exact dvd_mul_left _ _
            obtain ⟨q, hq⟩ := hdiv
            have hz : ((D - i : ℕ) : ℤ) % D₀ = ((D₀ - i % D₀ : ℕ) : ℤ) % D₀ := by
              have hlt_i : i % D₀ < D₀ := Nat.mod_lt i hD0_pos
              have h1' : ((D - i : ℕ) : ℤ) = (D₀ : ℤ) * q - i := by omega
              have h2' : ((D₀ - i % D₀ : ℕ) : ℤ) = (D₀ : ℤ) - (i % D₀ : ℕ) := by omega
              have hdivi : (i : ℤ) = (D₀ : ℤ) * (i / D₀ : ℕ) + (i % D₀ : ℕ) := by
                exact_mod_cast (Nat.div_add_mod i D₀).symm
              rw [h1', h2',
                show (D₀ : ℤ) * q - i =
                  (D₀ : ℤ) * (q - (i / D₀ : ℕ)) + -((i % D₀ : ℕ) : ℤ) by linarith,
                Int.mul_add_emod_self_left,
                show (D₀ : ℤ) - (i % D₀ : ℕ) =
                  (D₀ : ℤ) * 1 + -((i % D₀ : ℕ) : ℤ) by ring,
                Int.mul_add_emod_self_left]
            exact_mod_cast hz
          have hmod := kron_fund_mod hfund hgt
          rw [Int.natAbs_natCast] at hmod
          have hsub := kron_fund_sub hfund hgt (a := i % D₀)
            (by rw [Int.natAbs_natCast]; exact (Nat.mod_lt i (by omega)).le)
          rw [if_pos (by omega : (0 : ℤ) < D₀), one_mul, Int.natAbs_natCast] at hsub
          rw [← hmod (D - i), hm, hmod, hsub, hmod]
        simpa [kron, (show i ≠ 0 by omega), (show D - i ≠ 0 by omega)] using h1
      simp only [hcop_eq, hk0]
    have hD_self0 : kronecker (D : ℤ) D = 0 := by
      have hsplit : (D : ℤ) = ((f ^ 2 : ℕ) : ℤ) * (D₀ : ℤ) := by dsimp only [D]; push_cast; ring
      rw [hsplit, kronecker_mul_left (sq_mod_four f) hD0_mod]
      have hk0 : kronecker (D₀ : ℤ) D = 0 := by
        have h1 : kron (D₀ : ℤ) D = 0 := by
          rw [← kron_fund_mod hfund hgt, Int.natAbs_natCast]
          have : D % D₀ = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
          rw [this]; rfl
        simpa [kron, hD_pos.ne'] using h1
      rw [hk0, mul_zero]
    -- Prove sum0 by induction on f
    have hsum0 : ∑ i ∈ Icc 1 D, kronecker (D : ℤ) i = 0 := by
      by_cases hf1 : f = 1
      · subst hf1
        have hDeq : D = D₀ := by dsimp only [D]; ring
        have hD0_self : kronecker (D₀ : ℤ) D₀ = 0 := by rwa [hDeq] at hD_self0
        rw [hDeq]
        have hIcc : Icc 1 D₀ = insert D₀ (Ico 1 D₀) := by
          ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
        have hrange : range D₀ = insert 0 (Ico 1 D₀) := by
          ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
        have h0 := kron_fund_sum_zero hfund hgt
        rw [Int.natAbs_natCast, hrange, sum_insert (by simp)] at h0
        rw [show kron (D₀ : ℤ) 0 = 0 from rfl, zero_add] at h0
        rw [hIcc, sum_insert (by simp), hD0_self, zero_add]
        have hcongr : ∑ i ∈ Ico 1 D₀, kronecker (D₀ : ℤ) i =
            ∑ i ∈ Ico 1 D₀, kron (D₀ : ℤ) i :=
          sum_congr rfl fun i hi => by
            unfold kron; rw [if_neg (by have := (mem_Ico.mp hi).1; omega)]
        rw [hcongr, h0]
      · set p := f.minFac
        have hp : p.Prime := Nat.minFac_prime hf1
        set f' := f / p
        have hff' : p * f' = f := Nat.mul_div_cancel' (Nat.minFac_dvd f)
        have hf'_pos : 0 < f' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hff'; omega
        have hf'_lt : f' < f := by
          calc f' = 1 * f' := (one_mul _).symm
            _ < p * f' := Nat.mul_lt_mul_of_pos_right hp.one_lt hf'_pos
            _ = f := hff'
        obtain ⟨hper', hsum0', _⟩ := ih f' hf'_lt hf'_pos
        set D' := f' ^ 2 * D₀
        have hDD' : D = p ^ 2 * D' := by dsimp only [D, D']; rw [← hff']; ring
        have hD'_pos : 0 < D' := Nat.mul_pos (pow_pos hf'_pos 2) (by omega)
        have hp2_mod : ((p ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((p ^ 2 : ℕ) : ℤ) % 4 = 1 := sq_mod_four p
        have hD'_mod : (D' : ℤ) % 4 = 0 ∨ (D' : ℤ) % 4 = 1 := by
          have : (D' : ℤ) = ((f' ^ 2 : ℕ) : ℤ) * (D₀ : ℤ) := by dsimp only [D']; push_cast; ring
          rw [this]
          rcases sq_mod_four f' with h1 | h1 <;> rcases hD0_mod with h2 | h2 <;>
            · rw [Int.mul_emod, h1, h2]; decide
        have hper'_k : ∀ m n : ℕ, 0 < n → kronecker (D' : ℤ) (n + m * D') = kronecker (D' : ℤ) n := by
          intro m
          induction m with
          | zero => intro n _; simp
          | succ m ihm =>
            intro n hn
            rw [show n + (m + 1) * D' = (n + m * D') + D' by ring, hper' _ (by omega), ihm n hn]
        have hsum_mult : ∀ k : ℕ, ∑ i ∈ Icc 1 (k * D'), kronecker (D' : ℤ) i = 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have hkD' : (k + 1) * D' = k * D' + D' := by ring
            have hpart : Icc 1 ((k + 1) * D') = Icc 1 (k * D') ∪ Icc (k * D' + 1) ((k + 1) * D') := by
              ext x; simp only [mem_Icc, mem_union]; omega
            have hdisj : Disjoint (Icc 1 (k * D')) (Icc (k * D' + 1) ((k + 1) * D')) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
            rw [hpart, sum_union hdisj, ihk, zero_add]
            have hshift : ∑ i ∈ Icc (k * D' + 1) ((k + 1) * D'), kronecker (D' : ℤ) i =
                ∑ j ∈ Icc 1 D', kronecker (D' : ℤ) j := by
              refine sum_bij (fun i _ => i - k * D') ?_ ?_ ?_ ?_
              · intro i hi; simp only [mem_Icc] at hi ⊢; omega
              · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
              · intro j hj; simp only [mem_Icc] at hj; exact ⟨j + k * D', by simp; omega, by omega⟩
              · intro i hi
                simp only [mem_Icc] at hi
                conv_lhs => rw [show i = (i - k * D') + k * D' by omega]
                exact hper'_k k (i - k * D') (by omega)
            rw [hshift, hsum0']
        have hkr_p2 : ∀ i : ℕ, 0 < i →
            kronecker (D : ℤ) i = if p ∣ i then 0 else kronecker (D' : ℤ) i := by
          intro i hi
          rw [hDD', Nat.cast_mul, kronecker_mul_left hp2_mod hD'_mod, kronecker_sq_eq hp.pos hi]
          by_cases hpi : p ∣ i
          · rw [if_pos hpi, if_neg (fun hc => hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpi dvd_rfl)), zero_mul]
          · rw [if_neg hpi, if_pos (hp.coprime_iff_not_dvd.mpr hpi).symm, one_mul]
        have hsum_all := hsum_mult (p ^ 2)
        have hsum_p := hsum_mult p
        have hsplit_p : ∑ i ∈ Icc 1 D, kronecker (D' : ℤ) i =
            (∑ i ∈ (Icc 1 D).filter (fun i => p ∣ i), kronecker (D' : ℤ) i) +
            (∑ i ∈ (Icc 1 D).filter (fun i => ¬ p ∣ i), kronecker (D' : ℤ) i) :=
          (sum_filter_add_sum_filter_not _ _ _).symm
        have hsum_D : ∑ i ∈ Icc 1 D, kronecker (D : ℤ) i =
            ∑ i ∈ (Icc 1 D).filter (fun i => ¬ p ∣ i), kronecker (D' : ℤ) i := by
          rw [sum_filter]
          refine sum_congr rfl fun i hi => ?_
          rw [hkr_p2 i (mem_Icc.mp hi).1]
          split_ifs <;> simp
        have hmult_sum : ∑ i ∈ (Icc 1 D).filter (fun i => p ∣ i), kronecker (D' : ℤ) i =
            kronecker (D' : ℤ) p * ∑ j ∈ Icc 1 (p * D'), kronecker (D' : ℤ) j := by
          rw [mul_sum]
          refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [mem_filter, mem_Icc] at hi ⊢
            obtain ⟨q, rfl⟩ := hi.2
            have hq_pos : 1 ≤ q := by nlinarith
            have hq_le : q ≤ p * D' := by nlinarith [hDD']
            rw [Nat.mul_div_cancel_left q hp.pos]; exact ⟨hq_pos, hq_le⟩
          · intro i₁ hi₁ i₂ hi₂ h
            simp only [mem_filter] at hi₁ hi₂
            have h1 := Nat.mul_div_cancel' hi₁.2
            have h2 := Nat.mul_div_cancel' hi₂.2
            rw [h] at h1; linarith
          · intro j hj
            simp only [mem_Icc] at hj
            refine ⟨p * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [hp.two_le], by nlinarith [hDD']⟩,
              dvd_mul_right p j⟩, Nat.mul_div_cancel_left j hp.pos⟩
          · intro i hi
            simp only [mem_filter, mem_Icc] at hi
            obtain ⟨q, rfl⟩ := hi.2
            have hq_pos : 0 < q := by nlinarith
            rw [Nat.mul_div_cancel_left q hp.pos, kronecker_mul_right hp.pos hq_pos]
        nth_rewrite 1 [hDD'] at hsplit_p
        rw [hsum_all, hmult_sum, hsum_p, mul_zero, zero_add] at hsplit_p
        rw [hsum_D, ← hsplit_p]
    -- Deduce ∑_{i=1}^D χ_D(i) * i = 0 from symmetry + hsum0
    have hsum1 : ∑ i ∈ Icc 1 D, kronecker (D : ℤ) i * (i : ℤ) = 0 := by
      set S := ∑ i ∈ Icc 1 D, kronecker (D : ℤ) i * (i : ℤ)
      have hIcc : Icc 1 D = insert D (Icc 1 (D - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hS_eq : S = ∑ i ∈ Icc 1 (D - 1), kronecker (D : ℤ) i * (i : ℤ) := by
        dsimp only [S]; rw [hIcc, sum_insert (by simp; omega), hD_self0, zero_mul, zero_add]
      have hrev : S = ∑ i ∈ Icc 1 (D - 1), kronecker (D : ℤ) i * ((D : ℤ) - (i : ℤ)) := by
        rw [hS_eq]
        refine sum_bij (fun i _ => D - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Icc] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
        · intro j hj; simp only [mem_Icc] at hj; exact ⟨D - j, by simp; omega, by omega⟩
        · intro i hi
          rw [hsym i hi]
          have : ((D - i : ℕ) : ℤ) = (D : ℤ) - (i : ℤ) := by have := (mem_Icc.mp hi).2; omega
          rw [this]; ring
      have hadd : S + S = (D : ℤ) * ∑ i ∈ Icc 1 (D - 1), kronecker (D : ℤ) i := by
        conv_lhs => arg 1; rw [hS_eq]
        conv_lhs => arg 2; rw [hrev]
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => by ring
      have hsum0' : ∑ i ∈ Icc 1 (D - 1), kronecker (D : ℤ) i = 0 := by
        rw [hIcc, sum_insert (by simp; omega), hD_self0, zero_add] at hsum0
        exact hsum0
      rw [hsum0', mul_zero] at hadd
      omega
    exact ⟨hper, hsum0, hsum1⟩

private lemma b_mul_prime_sq {D₀ f p : ℕ} (hD₀1 : 1 < D₀) (hD₀ : IsFundamental D₀)
    (hf : 0 < f) (hp : p.Prime) :
    b (p ^ 2 * (f ^ 2 * D₀)) =
      (p : ℤ) ^ 2 * (1 - (p : ℤ) * kronecker ((f ^ 2 * D₀ : ℕ) : ℤ) p) * b (f ^ 2 * D₀) := by
  set D := f ^ 2 * D₀
  obtain ⟨hper, hsum0, hsum1⟩ := disc_sum_props hD₀1 hD₀ hf
  have hD_pos : 0 < D := Nat.mul_pos (pow_pos hf 2) (by omega)
  have hD_mod : (D : ℤ) % 4 = 0 ∨ (D : ℤ) % 4 = 1 := by
    have hD0_mod := isFundSigned_mod4 (isFundSigned_of_isFundamental hD₀)
    have : (D : ℤ) = ((f ^ 2 : ℕ) : ℤ) * (D₀ : ℤ) := by dsimp only [D]; push_cast; ring
    rw [this]
    rcases sq_mod_four f with h1 | h1 <;> rcases hD0_mod with h2 | h2 <;>
      · rw [Int.mul_emod, h1, h2]; decide
  have hp2_mod : ((p ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((p ^ 2 : ℕ) : ℤ) % 4 = 1 := sq_mod_four p
  have hper_k : ∀ m n : ℕ, 0 < n → kronecker (D : ℤ) (n + m * D) = kronecker (D : ℤ) n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ihm =>
      intro n hn
      rw [show n + (m + 1) * D = (n + m * D) + D by ring, hper _ (by omega), ihm n hn]
  -- Key shift lemma: ∑_{i=1}^{k*D} χ_D(i) * i^2 = k * b D
  have hsum_mult : ∀ k : ℕ, ∑ i ∈ Icc 1 (k * D), kronecker (D : ℤ) i * (i : ℤ) ^ 2 = (k : ℤ) * b D := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hkD : (k + 1) * D = k * D + D := by ring
      have hpart : Icc 1 ((k + 1) * D) = Icc 1 (k * D) ∪ Icc (k * D + 1) ((k + 1) * D) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (k * D)) (Icc (k * D + 1) ((k + 1) * D)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
      rw [hpart, sum_union hdisj, ihk]
      have hshift : ∑ i ∈ Icc (k * D + 1) ((k + 1) * D), kronecker (D : ℤ) i * (i : ℤ) ^ 2 = b D := by
        have hbij : ∑ i ∈ Icc (k * D + 1) ((k + 1) * D), kronecker (D : ℤ) i * (i : ℤ) ^ 2 =
            ∑ j ∈ Icc 1 D, kronecker (D : ℤ) j * ((j : ℤ) + (k : ℤ) * (D : ℤ)) ^ 2 := by
          refine sum_bij (fun i _ => i - k * D) ?_ ?_ ?_ ?_
          · intro i hi; simp only [mem_Icc] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
          · intro j hj; simp only [mem_Icc] at hj; exact ⟨j + k * D, by simp; omega, by omega⟩
          · intro i hi
            simp only [mem_Icc] at hi
            have hi_eq : i = (i - k * D) + k * D := by omega
            conv_lhs => rw [hi_eq]
            rw [hper_k k (i - k * D) (by omega)]
            push_cast; ring
        rw [hbij]
        have hexp : ∑ j ∈ Icc 1 D, kronecker (D : ℤ) j * ((j : ℤ) + (k : ℤ) * (D : ℤ)) ^ 2 =
            (∑ j ∈ Icc 1 D, kronecker (D : ℤ) j * (j : ℤ) ^ 2) +
            2 * (k : ℤ) * (D : ℤ) * (∑ j ∈ Icc 1 D, kronecker (D : ℤ) j * (j : ℤ)) +
            ((k : ℤ) * (D : ℤ)) ^ 2 * (∑ j ∈ Icc 1 D, kronecker (D : ℤ) j) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => by ring
        rw [hexp, hsum1, hsum0, mul_zero, mul_zero, add_zero, add_zero]
        rfl
      rw [hshift]; push_cast; ring
  have hkr_p2 : ∀ i : ℕ, 0 < i →
      kronecker ((p ^ 2 * D : ℕ) : ℤ) i = if p ∣ i then 0 else kronecker (D : ℤ) i := by
    intro i hi
    rw [Nat.cast_mul, kronecker_mul_left hp2_mod hD_mod, kronecker_sq_eq hp.pos hi]
    by_cases hpi : p ∣ i
    · rw [if_pos hpi, if_neg (fun hc => hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpi dvd_rfl)), zero_mul]
    · rw [if_neg hpi, if_pos (hp.coprime_iff_not_dvd.mpr hpi).symm, one_mul]
  have hsplit_p : ∑ i ∈ Icc 1 (p ^ 2 * D), kronecker (D : ℤ) i * (i : ℤ) ^ 2 =
      (∑ i ∈ (Icc 1 (p ^ 2 * D)).filter (fun i => p ∣ i), kronecker (D : ℤ) i * (i : ℤ) ^ 2) +
      (∑ i ∈ (Icc 1 (p ^ 2 * D)).filter (fun i => ¬ p ∣ i), kronecker (D : ℤ) i * (i : ℤ) ^ 2) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hb_eq : b (p ^ 2 * D) =
      ∑ i ∈ (Icc 1 (p ^ 2 * D)).filter (fun i => ¬ p ∣ i), kronecker (D : ℤ) i * (i : ℤ) ^ 2 := by
    unfold b; rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [hkr_p2 i (mem_Icc.mp hi).1]
    split_ifs <;> simp
  have hmult_sum : ∑ i ∈ (Icc 1 (p ^ 2 * D)).filter (fun i => p ∣ i), kronecker (D : ℤ) i * (i : ℤ) ^ 2 =
      (p : ℤ) ^ 2 * kronecker (D : ℤ) p * ∑ j ∈ Icc 1 (p * D), kronecker (D : ℤ) j * (j : ℤ) ^ 2 := by
    rw [mul_sum]
    refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Icc] at hi ⊢
      obtain ⟨q, rfl⟩ := hi.2
      rw [Nat.mul_div_cancel_left q hp.pos]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [mem_filter] at hi₁ hi₂
      have h1 := Nat.mul_div_cancel' hi₁.2
      have h2 := Nat.mul_div_cancel' hi₂.2
      rw [h] at h1; linarith
    · intro j hj
      simp only [mem_Icc] at hj
      refine ⟨p * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [hp.two_le], by nlinarith⟩,
        dvd_mul_right p j⟩, Nat.mul_div_cancel_left j hp.pos⟩
    · intro i hi
      simp only [mem_filter, mem_Icc] at hi
      obtain ⟨q, rfl⟩ := hi.2
      have hq_pos : 0 < q := by nlinarith
      rw [Nat.mul_div_cancel_left q hp.pos, kronecker_mul_right hp.pos hq_pos]
      push_cast; ring
  rw [hsum_mult (p ^ 2), hmult_sum, hsum_mult p] at hsplit_p
  rw [hb_eq]
  push_cast at hsplit_p ⊢
  linarith

private lemma b_mul_sq_ne_zero {D₀ f : ℕ} (hD₀1 : 1 < D₀) (hD₀ : IsFundamental D₀) (hf : 0 < f) :
    b (f ^ 2 * D₀) ≠ 0 := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases hf1 : f = 1
    · subst hf1; simp only [one_pow, one_mul]
      exact ne_of_gt (b_fund_pos hD₀1 hD₀)
    · set p := f.minFac
      have hp : p.Prime := Nat.minFac_prime hf1
      set f' := f / p
      have hff' : p * f' = f := Nat.mul_div_cancel' (Nat.minFac_dvd f)
      have hf'_pos : 0 < f' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hff'; omega
      have hf'_lt : f' < f := by
        calc f' = 1 * f' := (one_mul _).symm
          _ < p * f' := Nat.mul_lt_mul_of_pos_right hp.one_lt hf'_pos
          _ = f := hff'
      have heq : f ^ 2 * D₀ = p ^ 2 * (f' ^ 2 * D₀) := by rw [← hff']; ring
      rw [heq, b_mul_prime_sq hD₀1 hD₀ hf'_pos hp]
      have hne1 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hne2 : (1 - (p : ℤ) * kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p) ≠ 0 := by
        have hkr_abs : |kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p| ≤ 1 := by
          unfold kronecker
          have h1 : |kron2 ((f' ^ 2 * D₀ : ℕ) : ℤ)| ≤ 1 := by unfold kron2; split_ifs <;> norm_num
          have h2 : |jacobiSym ((f' ^ 2 * D₀ : ℕ) : ℤ) (p / 2 ^ p.factorization 2)| ≤ 1 := by
            rcases jacobiSym.trichotomy ((f' ^ 2 * D₀ : ℕ) : ℤ) (p / 2 ^ p.factorization 2) with h | h | h <;>
              rw [h] <;> norm_num
          rw [abs_mul, abs_pow]
          calc |kron2 _| ^ p.factorization 2 * |jacobiSym _ _|
              ≤ 1 ^ p.factorization 2 * 1 :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _) h2 (abs_nonneg _) (by positivity)
            _ = 1 := by simp
        have hkr_cases : kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p = 0 ∨
            kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p = 1 ∨
            kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p = -1 := by
          have := abs_le.mp hkr_abs; omega
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        rcases hkr_cases with h | h | h <;> rw [h] <;> omega
      exact mul_ne_zero (mul_ne_zero hne1 hne2) (ih f' hf'_lt hf'_pos)

private lemma mul_sq_dvd_b {D₀ f : ℕ} {c : ℤ} (hD₀1 : 1 < D₀) (hD₀ : IsFundamental D₀)
    (hf : 0 < f) (hc : c ∣ b D₀) : ((f : ℤ) ^ 2 * c) ∣ b (f ^ 2 * D₀) := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases hf1 : f = 1
    · subst hf1; simpa using hc
    · set p := f.minFac
      have hp : p.Prime := Nat.minFac_prime hf1
      set f' := f / p
      have hff' : p * f' = f := Nat.mul_div_cancel' (Nat.minFac_dvd f)
      have hf'_pos : 0 < f' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hff'; omega
      have hf'_lt : f' < f := by
        calc f' = 1 * f' := (one_mul _).symm
          _ < p * f' := Nat.mul_lt_mul_of_pos_right hp.one_lt hf'_pos
          _ = f := hff'
      have heq : f ^ 2 * D₀ = p ^ 2 * (f' ^ 2 * D₀) := by rw [← hff']; ring
      rw [heq, b_mul_prime_sq hD₀1 hD₀ hf'_pos hp]
      obtain ⟨t, ht⟩ := ih f' hf'_lt hf'_pos
      rw [ht]
      refine ⟨(1 - (p : ℤ) * kronecker ((f' ^ 2 * D₀ : ℕ) : ℤ) p) * t, ?_⟩
      rw [← hff']; push_cast; ring

private lemma dvd_b_eight_mul_nonpow2 {f : ℕ} (hf : 0 < f)
    (hodd_ex : ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p ∣ f) :
    (4 * ((f ^ 2 * 8 : ℕ) : ℤ)) ∣ b (f ^ 2 * 8) := by
  have h8 : IsFundamental 8 :=
    Or.inr ⟨2, rfl, Nat.prime_two.squarefree, Or.inl rfl⟩
  obtain ⟨p, hp, hp_odd, hpf⟩ := hodd_ex
  set e := f.factorization p
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hf.ne').mp hpf
  set f' := f / p ^ e
  have hff' : p ^ e * f' = f := Nat.mul_div_cancel' (Nat.ordProj_dvd f p)
  have hf'_pos : 0 < f' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hff'; omega
  have hp_ndvd_f' : ¬ p ∣ f' := Nat.not_dvd_ordCompl hp hf.ne'
  -- Step 1: 16 * f'^2 ∣ b (f'^2 * 8)
  have hstep0 : ((f' : ℤ) ^ 2 * 16) ∣ b (f' ^ 2 * 8) :=
    mul_sq_dvd_b (by decide) h8 hf'_pos (b_eight ▸ dvd_rfl)
  -- Step 2: multiplying by p^2 gives an extra factor of 2 because kronecker (f'^2 * 8) p = ±1 is odd!
  have hstep1 : (4 * ((p * f') ^ 2 * 8 : ℕ) : ℤ) ∣ b ((p * f') ^ 2 * 8) := by
    have heq : (p * f') ^ 2 * 8 = p ^ 2 * (f' ^ 2 * 8) := by ring
    rw [heq, b_mul_prime_sq (by decide) h8 hf'_pos hp]
    have hkr_odd : (kronecker ((f' ^ 2 * 8 : ℕ) : ℤ) p) % 2 = 1 := by
      rw [Nat.cast_mul, kronecker_mul_left (sq_mod_four f') (Or.inl rfl), kronecker_sq_eq hf'_pos hp.pos,
        if_pos (hp.coprime_iff_not_dvd.mpr hp_ndvd_f'), one_mul]
      have hk8 : kronecker ((8 : ℕ) : ℤ) p = kron 8 p := by simp [kron, hp.ne_zero]
      rw [hk8, kron_eight, if_neg (by omega : p % 2 ≠ 0)]
      split_ifs <;> decide
    have h2_dvd : (2 : ℤ) ∣ (1 - (p : ℤ) * kronecker ((f' ^ 2 * 8 : ℕ) : ℤ) p) := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, Int.mul_emod, hkr_odd]
      have : (p : ℤ) % 2 = 1 := by omega
      rw [this]; decide
    obtain ⟨u, hu⟩ := h2_dvd
    obtain ⟨v, hv⟩ := hstep0
    rw [hu, hv]
    refine ⟨u * v, ?_⟩
    push_cast; ring
  -- Step 3: remaining p^(e - 1) factors multiply cleanly by p^(2*(e - 1))
  have hstep_pow : ∀ k : ℕ, (4 * ((p ^ (k + 1) * f') ^ 2 * 8 : ℕ) : ℤ) ∣ b ((p ^ (k + 1) * f') ^ 2 * 8) := by
    intro k
    induction k with
    | zero => simpa using hstep1
    | succ k ihk =>
      have heq : (p ^ (k + 2) * f') ^ 2 * 8 = p ^ 2 * ((p ^ (k + 1) * f') ^ 2 * 8) := by ring
      rw [heq, b_mul_prime_sq (by decide) h8 (Nat.mul_pos (pow_pos hp.pos _) hf'_pos) hp]
      obtain ⟨t, ht⟩ := ihk
      rw [ht]
      refine ⟨(1 - (p : ℤ) * kronecker (((p ^ (k + 1) * f') ^ 2 * 8 : ℕ) : ℤ) p) * t, ?_⟩
      push_cast; ring
  have he_eq : e = (e - 1) + 1 := by omega
  have hf_eq : p ^ ((e - 1) + 1) * f' = f := by rw [← he_eq, hff']
  simpa [hf_eq] using hstep_pow (e - 1)

private lemma squarefree_decomp (n : ℕ) (hn : 0 < n) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Squarefree s ∧ n = r ^ 2 * s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨1, n, one_pos, hn, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hpp⟩ := hsq
      have hdiv : p ^ 2 ∣ n := by rwa [sq]
      set m := n / p ^ 2
      have hnm : p ^ 2 * m = n := Nat.mul_div_cancel' hdiv
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnm; omega
      have hm_lt : m < n := by
        have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
        calc m = 1 * m := (one_mul _).symm
          _ < p ^ 2 * m := Nat.mul_lt_mul_of_pos_right hp2 hm_pos
          _ = n := hnm
      obtain ⟨r, s, hr, hs, hsqs, hms⟩ := ih m hm_lt hm_pos
      exact ⟨p * r, s, Nat.mul_pos hp.pos hr, hs, hsqs, by rw [← hnm, hms]; ring⟩

private lemma isDisc_decomp {D : ℕ} (hD : IsDisc D) :
    ∃ f D₀ : ℕ, 0 < f ∧ D = f ^ 2 * D₀ ∧ (D₀ = 1 ∨ (1 < D₀ ∧ IsFundamental D₀)) := by
  obtain ⟨r, s, hr, hs, hsqs, hDs⟩ := squarefree_decomp D hD.1
  by_cases hs1 : s = 1
  · exact ⟨r, 1, hr, hs1 ▸ hDs, Or.inl rfl⟩
  · have hs_gt1 : 1 < s := by omega
    by_cases hs4 : s % 4 = 1
    · exact ⟨r, s, hr, hDs, Or.inr ⟨hs_gt1, Or.inl ⟨hs4, hsqs⟩⟩⟩
    · have hs_mod : s % 4 = 2 ∨ s % 4 = 3 := by
        have hns0 : s % 4 ≠ 0 := fun h0 => by
          have : 2 * 2 ∣ s := Nat.dvd_of_mod_eq_zero h0
          exact Nat.prime_two.not_isUnit (hsqs 2 this)
        omega
      have hr2 : r % 2 = 0 := by
        by_contra hro
        have hr_sq : r ^ 2 % 4 = 1 := by
          obtain ⟨q, rfl⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
          rw [show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]; omega
        have hD4 : D % 4 = s % 4 := by rw [hDs, Nat.mul_mod, hr_sq, one_mul, Nat.mod_mod]
        rcases hD.2 with h0 | h1 <;> omega
      obtain ⟨f, rfl⟩ : 2 ∣ r := Nat.dvd_of_mod_eq_zero hr2
      have hf : 0 < f := by omega
      exact ⟨f, 4 * s, hf, by rw [hDs]; ring, Or.inr ⟨by omega, Or.inr ⟨s, rfl, hsqs, hs_mod⟩⟩⟩

private theorem main_proof :
    (∀ D : ℕ, IsDisc D → b D ≠ 0) ∧
    (∀ D : ℕ, IsDisc D → ¬ IsSquare D → (¬ ∃ k : ℕ, D = 5 * k ^ 2) →
      (¬ ∃ t : ℕ, Odd t ∧ 1 < t ∧ D = 2 ^ t) → (4 * D : ℤ) ∣ b D) ∧
    (∀ k : ℕ, 1 ≤ k → (4 * k ^ 2 : ℤ) ∣ b (5 * k ^ 2)) ∧
    (∀ D : ℕ, 1 < D → IsFundamental D →
      HasSum (fun k : ℕ => (kronecker D (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2)
        (Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (a): b D ≠ 0
    intro D hD
    obtain ⟨f, D₀, hf, rfl, rfl | ⟨hD₀1, hD₀⟩⟩ := isDisc_decomp hD
    · rw [mul_one]; exact ne_of_gt (b_sq_pos hf)
    · exact b_mul_sq_ne_zero hD₀1 hD₀ hf
  · -- Part (b): 4 * D ∣ b D outside the three exceptional families
    intro D hD hnsq hn5 hn2
    obtain ⟨f, D₀, hf, rfl, rfl | ⟨hD₀1, hD₀⟩⟩ := isDisc_decomp hD
    · exact absurd ⟨f, by ring⟩ hnsq
    · by_cases h5 : D₀ = 5
      · subst h5; exact absurd ⟨f, by ring⟩ hn5
      · by_cases h8 : D₀ = 8
        · subst h8
          have hodd_ex : ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p ∣ f := by
            by_contra hall
            push Not at hall
            have hpow2 : f = 2 ^ f.factorization 2 := by
              set u := f / 2 ^ f.factorization 2
              have hu_eq : 2 ^ f.factorization 2 * u = f := Nat.mul_div_cancel' (Nat.ordProj_dvd f 2)
              have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu_eq; omega
              by_cases hu1 : u = 1
              · rw [hu1, mul_one] at hu_eq; exact hu_eq.symm
              · set q := u.minFac
                have hq := Nat.minFac_prime hu1
                have hq_dvd : q ∣ f := dvd_trans (Nat.minFac_dvd u) ⟨2 ^ f.factorization 2, by linarith⟩
                have hq_odd : q % 2 = 1 := by
                  rcases hq.eq_two_or_odd with h2 | hodd
                  · exfalso
                    have : 2 ∣ u := h2 ▸ Nat.minFac_dvd u
                    exact Nat.not_dvd_ordCompl Nat.prime_two hf.ne' this
                  · exact hodd
                exact absurd hq_dvd (hall q hq hq_odd)
            set s := f.factorization 2
            apply hn2
            refine ⟨2 * s + 3, ⟨s + 1, by omega⟩, by omega, ?_⟩
            rw [hpow2]
            calc (2 ^ s) ^ 2 * 8 = 2 ^ (2 * s) * 2 ^ 3 := by rw [← pow_mul]; ring
              _ = 2 ^ (2 * s + 3) := (pow_add 2 (2 * s) 3).symm
          simpa using dvd_b_eight_mul_nonpow2 hf hodd_ex
        · have h4D0 : (4 * (D₀ : ℤ)) ∣ b D₀ := four_mul_dvd_b_fund hD₀1 hD₀ h5 h8
          have hdvd := mul_sq_dvd_b hD₀1 hD₀ hf h4D0
          have heq : (4 * ((f ^ 2 * D₀ : ℕ) : ℤ)) = (f : ℤ) ^ 2 * (4 * (D₀ : ℤ)) := by push_cast; ring
          rwa [heq]
  · -- Part (c): 4 * k^2 ∣ b (5 * k^2)
    intro k hk
    have h5 : IsFundamental 5 := Or.inl ⟨by decide, (by decide : Nat.Prime 5).squarefree⟩
    have hdvd := mul_sq_dvd_b (by decide : 1 < 5) h5 hk (by rw [b_five] : (4 : ℤ) ∣ b 5)
    rw [show 5 * k ^ 2 = k ^ 2 * 5 by ring]
    simpa [mul_comm] using hdvd
  · -- Part (d): HasSum for L(2, χ_D)
    intro D hD1 hD
    exact hasSum_L2_fund hD1 hD

end OEISA329649Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329649.main :=
  OEISA329649Proof.main_proof
