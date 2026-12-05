import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2

/-!
For a repeated prime w outside the dyadic component, measure its supply in
each odd component p^e + 1. If a component supplies two copies, either its
exponent contains w or its base satisfies a fixed congruence modulo w².
Otherwise the number of distinct suppliers is exactly the exponent of w.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1

private theorem reduce_exponent {p e m d : ℕ} (h : p ^ d ≡ 1 [MOD m]) :
    p ^ e ≡ p ^ (e % d) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div e d, pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (p ^ (e % d))).mul (h.pow (e / d))

private theorem transfer {a b m : ℕ} (hab : a ≡ b [MOD m]) (hd : m ∣ a + 1) :
    m ∣ b + 1 := by
  exact ((hab.add_right 1).dvd_iff (dvd_refl m)).mp hd

private theorem reduce_prime {w p e : ℕ} (hw : w.Prime) (hc : w.Coprime p) :
    p ^ e ≡ p ^ (e % (w - 1)) [MOD w] := by
  apply reduce_exponent
  simpa [Nat.totient_prime hw] using Nat.ModEq.pow_totient hc.symm

private theorem unramified {w p e : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (hc : w.Coprime p) (he : ¬ w ∣ e) (hd : w ^ 2 ∣ p ^ e + 1) :
    p ^ (w - 1) ≡ 1 [MOD w ^ 2] := by
  let x : ZMod (w ^ 2) := p
  have hx : x ^ e + 1 = 0 := by
    simpa [x] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have horder : orderOf x ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, eq_neg_of_add_eq_zero_left hx]
    norm_num
  have hcop : (orderOf x).Coprime w := by
    apply (hw.coprime_iff_not_dvd.mpr _).symm
    intro h
    rcases hw.dvd_mul.mp (h.trans horder) with h2 | h1
    · exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h2)
    · exact he h1
  have hphi := Nat.ModEq.pow_totient (hc.symm.pow_right 2)
  rw [Nat.totient_prime_pow_succ hw 1, pow_one] at hphi
  have hz : x ^ (w * (w - 1)) = 1 := by
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hphi
  have hsmall := hcop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hz)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [x] using orderOf_dvd_iff_pow_eq_one.mp hsmall)

private theorem odd_supply {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hn2 : 2 ∣ n) (hw : w.Prime) (hw2 : w ≠ 2)
    (hnon : ¬ w ∣ 2 ^ padicValNat 2 n + 1) :
    ∑ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1).factorization w =
      n.factorization w := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, hn.2.ne'⟩
  have h := congrArg (fun m : ℕ => m.factorization w)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hw2
      ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp hd)), zero_add,
    ← Finset.sum_erase_add _ _ h2] at h
  simpa only [Nat.factorization_def n Nat.prime_two, add_comm 1,
    Nat.factorization_eq_zero_of_not_dvd hnon, add_zero] using h

private theorem coprime_of_supply {w p d : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (hd : w ∣ p ^ d + 1) : w.Coprime p := by
  apply hw.coprime_iff_not_dvd.mpr
  intro hwp
  by_cases hz : d = 0
  · simp only [hz, pow_zero] at hd
    exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp hd)
  · exact hw.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hwp hz)).mpr hd)

private theorem classify {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hwm : w ∈ S) (hn2 : 2 ∣ n) (hnon : ¬ w ∣ 2 ^ padicValNat 2 n + 1) :
    (∃ p ∈ S, p ≠ w ∧ w ∣ n.factorization p ∧
      w ∣ p ^ (n.factorization p / w % (w - 1)) + 1) ∨
    (∃ p ∈ n.primeFactors.erase 2, (p ∈ S ∨ 2 * w ^ 2 ∣ p + 1) ∧ ¬ w ∣ n.factorization p ∧
      p ^ (w - 1) ≡ 1 [MOD w ^ 2] ∧
      w ^ 2 ∣ p ^ (n.factorization p % (w - 1)) + 1) ∨
    (let P := (n.primeFactors.erase 2).filter
        (fun p => w ∣ p ^ (n.factorization p % (w - 1)) + 1)
     P.card = n.factorization w ∧ 2 ≤ P.card ∧
       ∀ p ∈ P, (p ∈ S ∨ 2 * w ∣ p + 1) ∧ ¬ w ^ 2 ∣ p ^ n.factorization p + 1) := by
  classical
  obtain ⟨hw, hw2, hwsq⟩ := (hs w).mp hwm
  have hwe := (hw.pow_dvd_iff_le_factorization hn.2.ne').mp hwsq
  let P := n.primeFactors.erase 2
  let e := n.factorization
  have singleton {p d : ℕ} (hp : p ∈ P) (hc : d.Coprime 2)
      (hd : d ∣ p ^ e p + 1) : p ∈ S ∨ 2 * d ∣ p + 1 := by
    by_cases hm : p ∈ S
    · exact Or.inl hm
    right
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
    have hpos := hpp.factorization_pos_of_dvd hn.2.ne' hpn
    have hlt : ¬ 2 ≤ e p := fun h => hm ((hs p).mpr ⟨hpp, hp2,
      (hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have he : e p = 1 := by change 0 < e p at hpos; omega
    rw [he, pow_one] at hd
    exact hc.symm.mul_dvd_of_dvd_of_dvd ((hpp.odd_of_ne_two hp2).add_one.two_dvd) hd
  have hwcop := (Nat.coprime_primes hw Nat.prime_two).mpr hw2
  by_cases hsq : ∃ p ∈ P, w ^ 2 ∣ p ^ e p + 1
  · obtain ⟨p, hp, hd⟩ := hsq
    have hd₁ := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hd
    have hc := coprime_of_supply hw hw2 hd₁
    by_cases he : w ∣ e p
    · have hpm := Finset.mem_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hepos := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpm)
      have hwle' := Nat.le_of_dvd hepos he
      have hm := (hs p).mpr ⟨hpp, Finset.ne_of_mem_erase hp,
        (hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr (hw.two_le.trans hwle')⟩
      have hne : p ≠ w := by rintro rfl; exact (hw.coprime_iff_not_dvd.mp hc) (dvd_refl _)
      have : Fact w.Prime := ⟨hw⟩
      have hdown : w ∣ p ^ (e p / w) + 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd₁
        rw [← Nat.div_mul_cancel he, pow_mul] at hh
        push_cast at hh ⊢
        simpa only [ZMod.pow_card] using hh
      have red := transfer (reduce_prime (e := e p / w) hw hc) hdown
      exact Or.inl ⟨p, hm, hne, he, red⟩
    · have hu := unramified hw hw2 hc he hd
      have red := transfer (reduce_exponent (e := e p) hu) hd
      exact Or.inr (Or.inl ⟨p, hp, singleton hp (hwcop.pow_left 2) hd, he, hu, red⟩)
  · let D := P.filter (fun p => w ∣ p ^ (e p % (w - 1)) + 1)
    have mem {p : ℕ} (hp : p ∈ P) : p ∈ D ↔ w ∣ p ^ e p + 1 := by
      rw [Finset.mem_filter, and_iff_right hp]
      constructor
      · intro h
        exact transfer (reduce_prime (e := e p) hw (coprime_of_supply hw hw2 h)).symm h
      · intro h
        exact transfer (reduce_prime hw (coprime_of_supply hw hw2 h)) h
    have count : D.card = e w := by
      calc
        D.card = ∑ p ∈ P, (if p ∈ D then 1 else 0) := by
          simp only [← Finset.sum_filter]
          have hd : P.filter (fun p => p ∈ D) = D :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
          simp [hd]
        _ = ∑ p ∈ P, (p ^ e p + 1).factorization w := by
          apply Finset.sum_congr rfl
          intro p hp
          split_ifs with hm
          · have hpos := hw.factorization_pos_of_dvd (by positivity) ((mem hp).mp hm)
            have hlt : ¬ 2 ≤ (p ^ e p + 1).factorization w := fun h => hsq
              ⟨p, hp, (hw.pow_dvd_iff_le_factorization (by positivity)).mpr h⟩
            omega
          · exact (Nat.factorization_eq_zero_of_not_dvd (mt (mem hp).mpr hm)).symm
        _ = e w := odd_supply hn hn2 hw hw2 hnon
    right
    right
    refine ⟨count, count.symm ▸ hwe, ?_⟩
    intro p hm
    have hp : p ∈ P := (Finset.mem_filter.mp hm).1
    exact ⟨singleton hp hwcop ((mem hp).mp hm), fun hd => hsq ⟨p, hp, hd⟩⟩

def H1 : Prop :=
  ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ S, p ≠ w ∧ w ∣ n.factorization p ∧
      w ∣ p ^ (n.factorization p / w % (w - 1)) + 1) → k ≤ L

def H2 : Prop :=
  ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, (p ∈ S ∨ 2 * w ^ 2 ∣ p + 1) ∧ ¬ w ∣ n.factorization p ∧
      p ^ (w - 1) ≡ 1 [MOD w ^ 2] ∧
      w ^ 2 ∣ p ^ (n.factorization p % (w - 1)) + 1) → k ≤ L

def H3 : Prop :=
  ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    (let P := (n.primeFactors.erase 2).filter
        (fun p => w ∣ p ^ (n.factorization p % (w - 1)) + 1)
     P.card = n.factorization w ∧ 2 ≤ P.card ∧
       ∀ p ∈ P, (p ∈ S ∨ 2 * w ∣ p + 1) ∧ ¬ w ^ 2 ∣ p ^ n.factorization p + 1) → k ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2.H1 := by
  classical
  intro h1 h2 h3 w
  obtain ⟨L₁, b₁⟩ := h1 w
  obtain ⟨L₂, b₂⟩ := h2 w
  obtain ⟨L₃, b₃⟩ := h3 w
  refine ⟨max L₁ (max L₂ L₃), ?_⟩
  intro n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon
  have hn2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  rcases classify hn hs hwm hn2 hnon with h | h | h
  · exact (b₁ n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon h).trans
      (le_max_left _ _)
  · exact (b₂ n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon h).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (b₃ n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon h).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1
