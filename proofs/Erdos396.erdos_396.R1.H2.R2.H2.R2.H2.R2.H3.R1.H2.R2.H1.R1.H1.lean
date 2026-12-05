import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step H1 of Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R1.H2.R2.H1.R1

Let `n = m! (t + 1) - 1`. If a prime `m < p ≤ b` divides `n - i` (`i < m`) and `p ∤ C(2n, n)`, then
`n + n` has no carry, so every base-`p` digit of `n` is small. Since `p ∤ m!`, `t ↦ n mod p ^ j`
(`j = log_p T ≥ 2 (r + 1)`) is injective on blocks of `p ^ j` consecutive `t`, so one prime gives at
most `3 m T (2/3)^j / p` such `t`. Primes with the same `j` have reciprocal sum at most `2`, so the
total is at most `18 m T (2/3)^(2r+2) ≤ 16 m T (2/3)^r`.
-/

open Finset
open scoped Classical

/-- Number of base-`p` digits among the lowest `L` that are at least `p / 2` (i.e. `p ≤ 2 d`). -/
def dzBig (p L c : ℕ) : ℕ := ((range L).filter (fun i => p ≤ 2 * ((c / p ^ i) % p))).card

theorem dzBig_succ (p L c : ℕ) :
    dzBig p (L + 1) c = dzBig p L (c / p) + (if p ≤ 2 * (c % p) then 1 else 0) := by
  unfold dzBig
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  · simp

/-- Every big digit at position `i` gives a carry at position `i + 1` when adding `m + m`, so the
number of carries (the `p`-adic valuation of `C(2m, m)`) is at least the number of big digits. -/
theorem dzBig_le_carries (p L m : ℕ) (hp : p.Prime) :
    dzBig p L m ≤ (m.centralBinom).factorization p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  have h2 : 2 * m = m + m := by ring
  rw [h2, padicValNat_choose' (p := p) (n := m) (k := m) (b := Nat.log p (m + m) + 1)
    (Nat.lt_succ_self _)]
  unfold dzBig
  apply Finset.card_le_card_of_injOn (fun i => i + 1)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    have hbig := hi.2
    have hsplit := (Nat.mod_pow_succ (x := m) (b := p) (k := i))
    have hcarry : p ^ (i + 1) ≤ 2 * (m % p ^ (i + 1)) := by
      rw [hsplit, pow_succ]
      have : p ^ i * p ≤ p ^ i * (2 * ((m / p ^ i) % p)) := Nat.mul_le_mul_left _ hbig
      nlinarith [Nat.zero_le (m % p ^ i)]
    have hle : p ^ (i + 1) ≤ m + m := by
      have := Nat.mod_le m (p ^ (i + 1))
      omega
    have hlog : i + 1 ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt hle
    show i + 1 ∈ (Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
      (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a _ b _ h
    simpa using h

/-- Number of small base-`p` digits (`2 c < p`). -/
def ktSmall (p : ℕ) : ℕ := ((range p).filter (fun c => 2 * c < p)).card

theorem ktSmall_le (p : ℕ) : 2 * ktSmall p ≤ p + 1 := by
  unfold ktSmall
  have h : ((range p).filter (fun c => 2 * c < p)) ⊆ range ((p + 1) / 2) := by
    intro c hc
    rw [mem_filter, mem_range] at hc
    rw [mem_range]
    omega
  have := card_le_card h
  rw [card_range] at this
  omega

/-- At most `ktSmall p ^ L` residues below `p ^ L` have all `L` lowest base-`p` digits small. -/
theorem kt_count (p : ℕ) (hp : 0 < p) : ∀ L : ℕ,
    ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card ≤
      ktSmall p ^ L := by
  intro L
  induction L with
  | zero =>
    simp only [pow_zero]
    calc ((range 1).filter (fun c => ∀ r < 0, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (range 1).card := card_le_card (filter_subset _ _)
      _ = 1 := card_range 1
  | succ L ih =>
    calc ((range (p ^ (L + 1))).filter (fun c => ∀ r < L + 1, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (((range p).filter (fun c => 2 * c < p)) ×ˢ
            ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p))).card := by
          apply card_le_card_of_injOn (fun c => (c % p, c / p))
          · intro c hc
            rw [mem_coe, mem_filter, mem_range] at hc
            rw [mem_coe, mem_product, mem_filter, mem_filter, mem_range, mem_range]
            refine ⟨⟨Nat.mod_lt c hp, ?_⟩, ?_, ?_⟩
            · have h0 := hc.2 0 (by omega)
              simpa using h0
            · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
              exact hc.1
            · intro r hr
              have h1 := hc.2 (r + 1) (by omega)
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              exact h1
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have h1 := Nat.div_add_mod a p
            have h2 := Nat.div_add_mod b p
            rw [h.1, h.2] at h1
            exact h1.symm.trans h2
      _ = ktSmall p * ((range (p ^ L)).filter
            (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card := by
          rw [card_product]; rfl
      _ ≤ ktSmall p * ktSmall p ^ L := Nat.mul_le_mul_left _ ih
      _ = ktSmall p ^ (L + 1) := by rw [pow_succ']

/-- Digit `r` of `n % p ^ L` agrees with digit `r` of `n` when `r < L`. -/
theorem kt_digit_mod (p n L r : ℕ) (hr : r < L) : n % p ^ L / p ^ r % p = n / p ^ r % p := by
  have hL : p ^ L = p ^ r * p ^ (L - r) := by
    rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

/-- The counting bound for any set of indices `t < T` satisfying the digit condition. -/
theorem kt_main (k M T p d : ℕ) (pp : p.Prime) (hp2 : 2 < p) (hkp : k < p) (hkM : k + 1 ≤ M)
    (hpM : ¬ p ∣ M) (hq : p ^ (d + 1) ≤ T) (S : Finset ℕ)
    (hS : ∀ t ∈ S, t < T ∧ (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
      ∀ r : ℕ, 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p) :
    (S.card : ℚ) ≤ (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) * (1 / (p : ℚ)) := by
  set q := p ^ (d + 1) with hqdef
  have hp0 : 0 < p := pp.pos
  have hq0 : 0 < q := by positivity
  have hcop : Nat.Coprime q M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pp).mpr hpM)
  set G := (range q).filter (fun c => c % p ≤ k ∧ ∀ r < d, 2 * ((c / p / p ^ r) % p) < p)
    with hG
  have hGcard : G.card ≤ (k + 1) * ktSmall p ^ d := by
    calc G.card ≤ (range (k + 1) ×ˢ ((range (p ^ d)).filter
          (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p))).card := by
          apply card_le_card_of_injOn (fun c => (c % p, c / p))
          · intro c hc
            rw [mem_coe, hG, mem_filter, mem_range] at hc
            rw [mem_coe, mem_product, mem_range, mem_filter, mem_range]
            refine ⟨show c % p < k + 1 by omega, ?_, hc.2.2⟩
            rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
            exact hc.1
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have h1 := Nat.div_add_mod a p
            have h2 := Nat.div_add_mod b p
            rw [h.1, h.2] at h1
            exact h1.symm.trans h2
      _ = (k + 1) * ((range (p ^ d)).filter
            (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p)).card := by
          rw [card_product, card_range]
      _ ≤ (k + 1) * ktSmall p ^ d := Nat.mul_le_mul_left _ (kt_count p hp0 d)
  have hScard : S.card ≤ (T / q + 1) * G.card := by
    calc S.card ≤ (range (T / q + 1) ×ˢ G).card := by
          apply card_le_card_of_injOn (fun t => (t / q, (M * (t + 1) - 1) % q))
          · intro t ht
            rw [mem_coe] at ht
            obtain ⟨htT, ⟨i, hik, hdvd⟩, hsmall⟩ := hS t ht
            rw [mem_coe, mem_product, mem_range, hG, mem_filter, mem_range]
            refine ⟨?_, Nat.mod_lt _ hq0, ?_, ?_⟩
            · have : t / q ≤ T / q := Nat.div_le_div_right htT.le
              show t / q < T / q + 1
              omega
            · rw [hqdef, Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero d))]
              have hMt : k ≤ M * (t + 1) - 1 := by
                have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
                omega
              have hmod : i ≡ M * (t + 1) - 1 [MOD p] :=
                (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
              have hmod' : i % p = (M * (t + 1) - 1) % p := hmod
              have hi : (M * (t + 1) - 1) % p = i := by
                rw [← hmod']
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · intro r hr
              rw [Nat.div_div_eq_div_mul, ← pow_succ', hqdef,
                kt_digit_mod p _ (d + 1) (r + 1) (by omega)]
              exact hsmall (r + 1)
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have hM0 : 0 < M := by omega
            have ha1 : 1 ≤ M * (a + 1) := Nat.mul_pos hM0 (Nat.succ_pos a)
            have hb1 : 1 ≤ M * (b + 1) := Nat.mul_pos hM0 (Nat.succ_pos b)
            have hmn : M * (a + 1) - 1 ≡ M * (b + 1) - 1 [MOD q] := h.2
            have hm1 : M * (a + 1) ≡ M * (b + 1) [MOD q] := by
              have h3 := hmn.add_right 1
              rwa [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] at h3
            have hab1 : a + 1 ≡ b + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop hm1
            have hab : a ≡ b [MOD q] := Nat.ModEq.add_right_cancel' 1 hab1
            have hab' : a % q = b % q := hab
            have h1 := Nat.div_add_mod a q
            have h2 := Nat.div_add_mod b q
            rw [h.1, hab'] at h1
            exact h1.symm.trans h2
      _ = (T / q + 1) * G.card := by rw [card_product, card_range]
  have hnat : S.card ≤ (T / q + 1) * ((k + 1) * ktSmall p ^ d) :=
    le_trans hScard (Nat.mul_le_mul_left _ hGcard)
  have h3s : 3 * ktSmall p ≤ 2 * p := by
    have := ktSmall_le p
    omega
  have hcast : (S.card : ℚ) ≤
      (((T / q : ℕ) : ℚ) + 1) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) := by
    exact_mod_cast hnat
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq0
  have hTq : ((T / q : ℕ) : ℚ) + 1 ≤ 2 * ((T : ℚ) / (q : ℚ)) := by
    have h1 : ((T / q : ℕ) : ℚ) ≤ (T : ℚ) / (q : ℚ) := Nat.cast_div_le
    have h2 : (1 : ℚ) ≤ (T : ℚ) / (q : ℚ) := by
      rw [le_div_iff₀ hqQ, one_mul]
      exact_mod_cast hq
    linarith
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
  have hsp : (ktSmall p : ℚ) / p ≤ 2 / 3 := by
    rw [div_le_iff₀ hpQ]
    have h4 : ((3 * ktSmall p : ℕ) : ℚ) ≤ ((2 * p : ℕ) : ℚ) := by exact_mod_cast h3s
    push_cast at h4
    linarith
  have hpow : ((ktSmall p : ℚ) / p) ^ d ≤ (2 / 3 : ℚ) ^ d :=
    pow_le_pow_left₀ (by positivity) hsp d
  calc (S.card : ℚ) ≤ (((T / q : ℕ) : ℚ) + 1) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) := hcast
    _ ≤ (2 * ((T : ℚ) / (q : ℚ))) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) :=
        mul_le_mul_of_nonneg_right hTq (by positivity)
    _ = 2 * ((k : ℚ) + 1) * (T : ℚ) * ((ktSmall p : ℚ) / p) ^ d * (1 / (p : ℚ)) := by
        have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpQ
        rw [hqdef, div_pow]
        push_cast
        field_simp
        ring
    _ ≤ 2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d * (1 / (p : ℚ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Primes with the same number of base-`p` digits of `U` have reciprocal sum at most `2`. -/
theorem fk_band (P : Finset ℕ) (U j : ℕ) (hj : 1 ≤ j)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ j ≤ U ∧ U < p ^ (j + 1)) : ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  rcases P.eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]; norm_num
  set W := P.max' hne with hW
  have hWm : W ∈ P := P.max'_mem hne
  have hle : ∀ p ∈ P, p ≤ W := fun p hp => P.le_max' p hp
  have hgap : ∀ p ∈ P, W < p * p := by
    intro p hp
    refine lt_of_not_ge (fun h => ?_)
    have hp1 := (hP p hp).1.one_lt
    have h1 : (p * p) ^ j ≤ W ^ j := Nat.pow_le_pow_left h j
    have h2 : W ^ j ≤ U := (hP W hWm).2.1
    have h3 : p ^ (j + 1) ≤ (p * p) ^ j := by
      rw [← pow_two, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := (hP p hp).2.2
    omega
  have hdis : (P : Set ℕ).PairwiseDisjoint (fun p => (range W).filter (fun a => p ∣ a + 1)) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_filter, mem_range] at ha hb
    have hmul := Nat.Prime.dvd_mul_of_dvd_ne hpq (hP p hp).1 (hP q hq).1 ha.2 hb.2
    have hle' : p * q ≤ a + 1 := Nat.le_of_dvd (Nat.succ_pos a) hmul
    rcases le_total p q with h | h
    · have h5 := Nat.mul_le_mul_left p h
      have h6 := hgap p hp
      omega
    · have h5 := Nat.mul_le_mul_right q h
      have h6 := hgap q hq
      omega
  have hcount : ∑ p ∈ P, W / p ≤ W := by
    calc ∑ p ∈ P, W / p = ∑ p ∈ P, ((range W).filter (fun a => p ∣ a + 1)).card :=
          sum_congr rfl (fun p _ => (Nat.card_multiples W p).symm)
      _ = (P.biUnion (fun p => (range W).filter (fun a => p ∣ a + 1))).card :=
          (card_biUnion hdis).symm
      _ ≤ (range W).card := card_le_card (biUnion_subset.mpr (fun p _ => filter_subset _ _))
      _ = W := card_range W
  have hW0 : 0 < W := (hP W hWm).1.pos
  have hterm : ∀ p ∈ P, (W : ℚ) / 2 * (1 / (p : ℚ)) ≤ ((W / p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : 0 < p := (hP p hp).1.pos
    have h1 : 0 < W / p := Nat.div_pos (hle p hp) hp0
    have h2 : W ≤ 2 * (p * (W / p)) := by
      have e := Nat.div_add_mod W p
      have hm := Nat.mod_lt W hp0
      have h3 : p ≤ p * (W / p) := Nat.le_mul_of_pos_right p h1
      omega
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp0
    have h4 : (W : ℚ) ≤ 2 * ((p : ℚ) * ((W / p : ℕ) : ℚ)) := by exact_mod_cast h2
    calc (W : ℚ) / 2 * (1 / (p : ℚ)) = (W : ℚ) / (2 * p) := by ring
      _ ≤ ((W / p : ℕ) : ℚ) := by
          rw [div_le_iff₀ (by positivity)]
          calc (W : ℚ) ≤ 2 * ((p : ℚ) * ((W / p : ℕ) : ℚ)) := h4
            _ = ((W / p : ℕ) : ℚ) * (2 * p) := by ring
  have hsum : (W : ℚ) / 2 * ∑ p ∈ P, (1 : ℚ) / p ≤ W := by
    rw [mul_sum]
    calc ∑ p ∈ P, (W : ℚ) / 2 * (1 / (p : ℚ)) ≤ ∑ p ∈ P, ((W / p : ℕ) : ℚ) := sum_le_sum hterm
      _ = ((∑ p ∈ P, W / p : ℕ) : ℚ) := (Nat.cast_sum P (fun p => W / p)).symm
      _ ≤ (W : ℚ) := by exact_mod_cast hcount
  have hWQ : (0 : ℚ) < W := by exact_mod_cast hW0
  refine le_of_not_gt (fun hc => ?_)
  have h5 : (W : ℚ) / 2 * 2 < (W : ℚ) / 2 * ∑ p ∈ P, (1 : ℚ) / p :=
    mul_lt_mul_of_pos_left hc (by positivity)
  linarith


/-- Without carries in `n + n` every base-`p` digit of `n` is small. -/
theorem nv_digits (p n : ℕ) (pp : p.Prime) (h : ¬ p ∣ n.centralBinom) :
    ∀ r, 2 * ((n / p ^ r) % p) < p := by
  intro r
  refine lt_of_not_ge (fun hbig => h ?_)
  have h1 : 1 ≤ dzBig p (r + 1) n :=
    card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), hbig⟩⟩
  have h2 := dzBig_le_carries p (r + 1) n pp
  exact (pp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr (le_trans h1 h2)

/-- The `t < T` that are bad for one prime `p`. -/
noncomputable def nvBad (m T p : ℕ) : Finset ℕ :=
  (range T).filter (fun t => (∃ i ≤ m - 1, p ∣ m.factorial * (t + 1) - 1 - i) ∧
    ∀ r : ℕ, 2 * (((m.factorial * (t + 1) - 1) / p ^ r) % p) < p)

/-- Membership in a filter, for whatever decidability instance the filter carries. -/
theorem nv_mem_filter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} (inst : DecidablePred p)
    (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p inst s a).mp h

theorem nv_main (m b r T : ℕ) (hm : 2 ≤ m) (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hT : b ^ (2 * (r + 1)) ≤ T) (S : Finset ℕ)
    (hS : ∀ t ∈ S, t < T ∧ ∃ i < m, ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ b ∧
      p ∣ m.factorial * (t + 1) - 1 - i ∧ ¬ p ∣ (m.factorial * (t + 1) - 1).centralBinom) :
    (S.card : ℚ) ≤ 16 * (m : ℚ) * T * (2 / 3 : ℚ) ^ r := by
  have hMm : m ≤ m.factorial := Nat.self_le_factorial m
  have hT0 : T ≠ 0 := by
    have : 0 < b ^ (2 * (r + 1)) := pow_pos (by omega) _
    omega
  set Q := (range (b + 1)).filter (fun p => p.Prime ∧ m < p) with hQ
  have hcover : S ⊆ Q.biUnion (fun p => nvBad m T p) := by
    intro t ht
    obtain ⟨htT, i, him, p, pp, hmp, hpb, hdvd, hnd⟩ := hS t ht
    refine mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · rw [hQ, mem_filter, mem_range]
      exact ⟨by omega, pp, hmp⟩
    · unfold nvBad
      rw [mem_filter, mem_range]
      exact ⟨htT, ⟨i, by omega, hdvd⟩, nv_digits p _ pp hnd⟩
  have hlog : ∀ p ∈ Q, 2 * (r + 1) ≤ Nat.log p T := by
    intro p hp
    rw [hQ, mem_filter, mem_range] at hp
    obtain ⟨hpb, pp, _⟩ := hp
    exact Nat.le_log_of_pow_le pp.one_lt
      (le_trans (Nat.pow_le_pow_left (by omega) _) hT)
  have hF : ∀ p ∈ Q, ((nvBad m T p).card : ℚ) ≤
      3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (Nat.log p T) / p := by
    intro p hp
    have hl := hlog p hp
    rw [hQ, mem_filter, mem_range] at hp
    obtain ⟨_, pp, hmp⟩ := hp
    have hpM : ¬ p ∣ m.factorial := by
      rw [pp.dvd_factorial]
      omega
    have hpow : p ^ (Nat.log p T - 1 + 1) ≤ T := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.pow_log_le_self p hT0
    have h1 := kt_main (m - 1) m.factorial T p (Nat.log p T - 1) pp (by omega) (by omega)
      (by omega) hpM hpow (nvBad m T p) (fun t ht => by
        unfold nvBad at ht
        rw [mem_filter, mem_range] at ht
        exact ⟨ht.1, ht.2.1, ht.2.2⟩)
    have hm1 : (((m - 1 : ℕ) : ℚ) + 1) = m := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hm1] at h1
    have hpQ : (0 : ℚ) < p := by exact_mod_cast pp.pos
    have e : (2 / 3 : ℚ) ^ (Nat.log p T - 1) = 3 / 2 * (2 / 3) ^ (Nat.log p T) := by
      have : Nat.log p T = (Nat.log p T - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    rw [e] at h1
    calc ((nvBad m T p).card : ℚ) ≤ 2 * (m : ℚ) * T * (3 / 2 * (2 / 3) ^ (Nat.log p T)) * (1 / p) := h1
      _ = 3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (Nat.log p T) / p := by ring
  have hmaps : ∀ p ∈ Q, Nat.log p T ∈ Ico (2 * (r + 1)) (T + 1) := by
    intro p hp
    exact mem_Ico.mpr ⟨hlog p hp, Nat.lt_succ_of_le (Nat.log_le_self p T)⟩
  have hband : ∀ j ∈ Ico (2 * (r + 1)) (T + 1),
      ∑ p ∈ Q.filter (fun p => Nat.log p T = j), (1 : ℚ) / p ≤ 2 := by
    intro j hj
    apply fk_band _ T j (by have := (mem_Ico.mp hj).1; omega)
    intro p hp
    obtain ⟨hpQ, hpj⟩ := mem_filter.mp hp
    rw [hQ, mem_filter, mem_range] at hpQ
    obtain ⟨_, pp, _⟩ := hpQ
    refine ⟨pp, ?_, ?_⟩
    · rw [← hpj]; exact Nat.pow_log_le_self p hT0
    · rw [← hpj]; exact Nat.lt_pow_succ_log_self pp.one_lt T
  have hsum : (S.card : ℚ) ≤ 18 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (2 * (r + 1)) := by
    have hc : S.card ≤ ∑ p ∈ Q, (nvBad m T p).card :=
      le_trans (card_le_card hcover) card_biUnion_le
    calc (S.card : ℚ) ≤ ∑ p ∈ Q, ((nvBad m T p).card : ℚ) := by exact_mod_cast hc
      _ ≤ ∑ p ∈ Q, 3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (Nat.log p T) / p := sum_le_sum hF
      _ = ∑ j ∈ Ico (2 * (r + 1)) (T + 1), ∑ p ∈ Q.filter (fun p => Nat.log p T = j),
            3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (Nat.log p T) / p :=
          (sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ j ∈ Ico (2 * (r + 1)) (T + 1), (3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ j) *
            ∑ p ∈ Q.filter (fun p => Nat.log p T = j), (1 : ℚ) / p := by
          apply sum_congr rfl
          intro j _
          rw [mul_sum]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
          ring
      _ ≤ ∑ j ∈ Ico (2 * (r + 1)) (T + 1), (3 * (m : ℚ) * T * (2 / 3 : ℚ) ^ j) * 2 := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hband j hj) (by positivity)
      _ = 6 * (m : ℚ) * T * ∑ j ∈ Ico (2 * (r + 1)) (T + 1), (2 / 3 : ℚ) ^ j := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
      _ ≤ 6 * (m : ℚ) * T * ((2 / 3 : ℚ) ^ (2 * (r + 1)) / (1 - 2 / 3)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
            (by positivity)
      _ = 18 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (2 * (r + 1)) := by ring
  have hpow : (2 / 3 : ℚ) ^ (2 * (r + 1)) ≤ 16 / 81 * (2 / 3) ^ r := by
    have e : (2 / 3 : ℚ) ^ (2 * (r + 1)) = (2 / 3) ^ r * (2 / 3) ^ (r + 2) := by
      rw [← pow_add]; congr 1; ring
    have h4 : (2 / 3 : ℚ) ^ (r + 2) ≤ (2 / 3) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [e]
    have h5 : (0 : ℚ) ≤ (2 / 3) ^ r := by positivity
    calc (2 / 3 : ℚ) ^ r * (2 / 3) ^ (r + 2) ≤ (2 / 3) ^ r * (2 / 3) ^ 4 :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = 16 / 81 * (2 / 3) ^ r := by norm_num; ring
  calc (S.card : ℚ) ≤ 18 * (m : ℚ) * T * (2 / 3 : ℚ) ^ (2 * (r + 1)) := hsum
    _ ≤ 18 * (m : ℚ) * T * (16 / 81 * (2 / 3) ^ r) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 16 * (m : ℚ) * T * (2 / 3 : ℚ) ^ r := by
        have h6 : (0 : ℚ) ≤ (m : ℚ) * T * (2 / 3) ^ r := by positivity
        nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1.H1 := by
  intro m b r T hm hb hr hT F
  have hQ := nv_main m b r T hm hb hr hT F (fun t ht => by
    obtain ⟨htT, hP⟩ := nv_mem_filter _ ht
    obtain ⟨i, him, p, pp, hmp, hpb, hdvd, hnd⟩ := hP
    exact ⟨mem_range.mp htT, i, him, p, pp, hmp, hpb, hdvd, hnd⟩)
  have hR : (((F.card : ℚ)) : ℝ) ≤ ((16 * (m : ℚ) * T * (2 / 3 : ℚ) ^ r : ℚ) : ℝ) := by
    exact_mod_cast hQ
  push_cast at hR
  exact hR

