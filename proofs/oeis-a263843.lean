import OMAStatements.S_oeis_a263843

namespace OMA.S_oeis_a263843

namespace Proof

open Finset

/-! ### Part 1: Elementary p-adic divisibility in ℚ -/

private def DivP (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ q * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ)

private lemma DivP.zero (p k : ℕ) (hp : p.Prime) : DivP p k 0 :=
  ⟨0, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : DivP p k₂ q) :
    DivP p k₁ q := by
  rcases hq with ⟨a, b, hpb, hb, heq⟩
  refine ⟨(p : ℤ) ^ (k₂ - k₁) * a, b, hpb, hb, ?_⟩
  rw [heq]; push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma DivP.add {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc (x + y) * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (b₂ : ℚ) + (y * (b₂ : ℚ)) * (b₁ : ℚ) := by ring
    _ = (p : ℚ) ^ k * (a₁ : ℚ) * (b₂ : ℚ) + (p : ℚ) ^ k * (a₂ : ℚ) * (b₁ : ℚ) := by
          rw [heq₁, heq₂]
    _ = (p : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma DivP.neg {p k : ℕ} {x : ℚ} (hx : DivP p k x) : DivP p k (-x) := by
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  exact ⟨-a, b, hpb, hb, by push_cast; linarith⟩

private lemma DivP.sub {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hp hy.neg

private lemma DivP.mul {p k₁ k₂ : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k₁ x) (hy : DivP p k₂ y) : DivP p (k₁ + k₂) (x * y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc x * y * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (y * (b₂ : ℚ)) := by ring
    _ = ((p : ℚ) ^ k₁ * (a₁ : ℚ)) * ((p : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
    _ = (p : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma DivP.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DivP p k (f i)) : DivP p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma DivP.int_zero (p : ℕ) (hp : p.Prime) (a : ℤ) : DivP p 0 (a : ℚ) :=
  ⟨a, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.nat_zero (p : ℕ) (hp : p.Prime) (n : ℕ) : DivP p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.of_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : ((p : ℤ) ^ k) ∣ a) : DivP p k (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by push_cast; ring⟩

private lemma DivP.of_nat_dvd {p k : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ k ∣ n) : DivP p k (n : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨(c : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by push_cast; ring⟩

private lemma DivP.to_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : DivP p k (a : ℚ)) : ((p : ℤ) ^ k) ∣ a := by
  rcases h with ⟨c, b, hpb, _, heq⟩
  have hz : a * (b : ℤ) = (p : ℤ) ^ k * c := by exact_mod_cast heq
  have hdvd : ((p : ℤ) ^ k) ∣ a * (b : ℤ) := ⟨c, hz⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have h1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    exact_mod_cast (h1.pow_left k).isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma DivP.inv_nat {p n : ℕ} (hpn : ¬ p ∣ n) (hn : 0 < n) :
    DivP p 0 ((n : ℚ)⁻¹) := by
  refine ⟨1, n, hpn, hn, ?_⟩
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hne]

private lemma DivP.div_nat_of_padic {p k e : ℕ} (hp : p.Prime) {x : ℚ} {n : ℕ}
    (hn : n ≠ 0) (hx : DivP p (k + e) x) (hvn : padicValNat p n ≤ e) :
    DivP p k (x / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hu; exact absurd hu hn
    · exact h
  have hpu : ¬ p ∣ u := by
    intro hdiv
    have hpow : p ^ (v + 1) ∣ n := by
      rcases hdiv with ⟨w, rfl⟩
      exact ⟨w, by rw [hu, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hn).mp hpow
    omega
  have hxv : DivP p (k + v) x := hx.mono (Nat.add_le_add_left hvn k)
  rcases hxv with ⟨a, b, hpb, hb, heq⟩
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hpb hpu, Nat.mul_pos hb hu0, ?_⟩
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hune : (u : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hnq : (n : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  rw [hnq]
  have h1 : x * (b : ℚ) = (p : ℚ) ^ k * (p : ℚ) ^ v * (a : ℚ) := by
    rw [heq, pow_add]
  have h2 : (x / ((p : ℚ) ^ v * (u : ℚ))) * ((b * u : ℕ) : ℚ) =
      (x * (b : ℚ)) / (p : ℚ) ^ v := by
    push_cast; field_simp
  rw [h2, h1]
  field_simp

private lemma DivP.div_int_of_padic {p k e : ℕ} (hp : p.Prime) {x : ℚ} {c : ℤ}
    (hc : c ≠ 0) (hx : DivP p (k + e) x) (hvc : padicValNat p c.natAbs ≤ e) :
    DivP p k (x / (c : ℚ)) := by
  have hna : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
  have hnat := DivP.div_nat_of_padic hp hna hx hvc
  rcases Int.natAbs_eq c with hpos | hneg
  · have hq : (c : ℚ) = (c.natAbs : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) hpos
      simpa using h
    rwa [hq]
  · have hq : (c : ℚ) = -((c.natAbs : ℚ)) := by
      have h := congrArg (Int.cast (R := ℚ)) hneg
      simpa using h
    rw [hq, div_neg]
    exact hnat.neg

private lemma DivP.of_int_natAbs_dvd {p k : ℕ} (hp : p.Prime) {c : ℤ}
    (h : p ^ k ∣ c.natAbs) : DivP p k (c : ℚ) := by
  have hz : ((p : ℤ) ^ k) ∣ c := by
    have h1 : ((p : ℤ) ^ k) ∣ (c.natAbs : ℤ) := by exact_mod_cast h
    exact h1.trans (Int.natAbs_dvd.mpr dvd_rfl)
  exact DivP.of_int_dvd hp hz

private lemma le_padicValNat_of_dvd {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ^ e ∣ n) :
    e ≤ padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hn).mp h

/-! ### Part 2: Elementary Harmonic Sums mod p^e -/

private lemma sum_inv_sq_units_divP {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    DivP p e (∑ u ∈ (Finset.range (p ^ e)).filter (fun u => ¬ p ∣ u),
      (((u : ℚ) ^ 2)⁻¹)) := by
  set M := p ^ e
  set U := (Finset.range M).filter (fun u => ¬ p ∣ u)
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : e ≠ 0)
  have hcop2 : Nat.Coprime 2 M := by
    have h1 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (by
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega)).symm
    exact h1.pow_right e
  have hmaps : Set.MapsTo (fun u => (2 * u) % M) (U : Set ℕ) (U : Set ℕ) := by
    intro u hu
    simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_range] at hu ⊢
    refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
    intro hd
    have hdiv : p ∣ 2 * u := by
      have h1 : 2 * u = M * (2 * u / M) + (2 * u) % M := (Nat.div_add_mod (2 * u) M).symm
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hd
    rcases hp.dvd_mul.mp hdiv with h2 | hu'
    · have := Nat.le_of_dvd (by decide) h2; omega
    · exact hu.2 hu'
  have hinj : Set.InjOn (fun u => (2 * u) % M) (U : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have hmod : Nat.ModEq M (2 * u₁) (2 * u₂) := heq
    have hcancel : Nat.ModEq M u₁ u₂ := Nat.ModEq.cancel_left_of_coprime hcop2.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at hcancel
    exact hcancel
  have hsurj : Set.SurjOn (fun u => (2 * u) % M) (U : Set ℕ) (U : Set ℕ) := by
    have himg : U.image (fun u => (2 * u) % M) = U :=
      Finset.eq_of_subset_of_card_le
        (fun b hb => by
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr ha)))
        (by rw [Finset.card_image_of_injOn hinj])
    intro b hb
    have hb' : b ∈ U.image (fun u => (2 * u) % M) := himg.symm ▸ Finset.mem_coe.mp hb
    rcases Finset.mem_image.mp hb' with ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  have hsum_eq : (∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) =
      ∑ u ∈ U, (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
    symm
    refine Finset.sum_nbij (fun u => (2 * u) % M) ?_ hinj hsurj fun _ _ => rfl
    intro u hu; exact hmaps hu
  set S : ℚ := ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)
  have hdiff : DivP p e ((1 / 4 : ℚ) * S - S) := by
    have h14 : (1 / 4 : ℚ) * S = ∑ u ∈ U, ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      push_cast; ring
    rw [show (1 / 4 : ℚ) * S - S =
        (∑ u ∈ U, ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹)) - ∑ u ∈ U, (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) by
      rw [h14, ← hsum_eq]]
    rw [← Finset.sum_sub_distrib]
    refine DivP.sum hp _ _ fun u hu => ?_
    have hv_mem : (2 * u) % M ∈ U := by
      have := hmaps (Finset.mem_coe.mpr hu); exact Finset.mem_coe.mp this
    simp only [U, Finset.mem_filter, Finset.mem_range] at hu hv_mem
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · exact absurd (dvd_zero p) hu.2
      · exact hpos
    have hv_pos : 0 < (2 * u) % M := by
      rcases Nat.eq_zero_or_pos ((2 * u) % M) with h0 | hpos
      · exact absurd (h0 ▸ dvd_zero p) hv_mem.2
      · exact hpos
    have h2u_ne : ((2 * u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < 2 * u by omega).ne'
    have hv_ne : (((2 * u) % M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hrew : ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) - (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) =
        (((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) *
          ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) * (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
      field_simp
    rw [hrew]
    have hdivM : ((p : ℤ) ^ e) ∣ ((((2 * u) % M : ℕ) : ℤ) - ((2 * u : ℕ) : ℤ)) := by
      have hq : 2 * u = M * (2 * u / M) + (2 * u) % M := (Nat.div_add_mod (2 * u) M).symm
      refine ⟨-(((2 * u) / M : ℕ) : ℤ), ?_⟩
      have hqz : ((2 * u : ℕ) : ℤ) = (p : ℤ) ^ e * ((2 * u / M : ℕ) : ℤ) + (((2 * u) % M : ℕ) : ℤ) := by
        exact_mod_cast hq
      linarith
    have hdivSq : ((p : ℤ) ^ e) ∣ ((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2) := by
      have hfac : (((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 =
          ((((2 * u) % M : ℕ) : ℤ) - ((2 * u : ℕ) : ℤ)) *
          ((((2 * u) % M : ℕ) : ℤ) + ((2 * u : ℕ) : ℤ)) := by ring
      rw [hfac]; exact dvd_mul_of_dvd_left hdivM _
    have hnum : DivP p e (((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) :=
      DivP.of_int_dvd hp hdivSq
    have hnd1 : ¬ p ∣ (2 * u) ^ 2 := by
      intro h
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h2 | hu'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact hu.2 hu'
    have hnd2 : ¬ p ∣ ((2 * u) % M) ^ 2 := fun h => hv_mem.2 (hp.dvd_of_dvd_pow h)
    have hinv1 : DivP p 0 ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd1 (Nat.pow_pos (by omega))
    have hinv2 : DivP p 0 (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd2 (Nat.pow_pos hv_pos)
    simpa [add_zero] using (hnum.mul hp hinv1).mul hp hinv2
  have hS_eq : S = (-4 : ℚ) * ((3 : ℚ)⁻¹) * ((1 / 4 : ℚ) * S - S) := by ring
  rw [hS_eq]
  have hp3 : ¬ p ∣ 3 := by intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have hc : DivP p 0 ((-4 : ℚ) * ((3 : ℚ)⁻¹)) := by
    have h1 : DivP p 0 (-4 : ℚ) := by simpa using DivP.int_zero p hp (-4 : ℤ)
    have h2 : DivP p 0 ((3 : ℚ)⁻¹) := by simpa using DivP.inv_nat hp3 (by decide)
    simpa using h1.mul hp h2
  simpa [zero_add] using hc.mul hp hdiff

private lemma sum_inv_sq_block_divP {p e q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    DivP p e (∑ r ∈ (Finset.range (q * p ^ e)).filter (fun r => ¬ p ∣ r),
      (((r : ℚ) ^ 2)⁻¹)) := by
  set M := p ^ e
  set U := (Finset.range M).filter (fun u => ¬ p ∣ u)
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : e ≠ 0)
  have hsplit : (∑ r ∈ (Finset.range (q * M)).filter (fun r => ¬ p ∣ r), (((r : ℚ) ^ 2)⁻¹)) =
      ∑ b ∈ Finset.range q, ∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun s => s.1 * M + s.2) ?_ ?_ ?_ ?_
    · intro ⟨b, u⟩ h
      simp only [U, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at h ⊢
      refine ⟨?_, ?_⟩
      · have : (b + 1) * M ≤ q * M := Nat.mul_le_mul_right M h.1
        nlinarith
      · intro hd
        exact h.2.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_M b)).mp hd)
    · intro ⟨b₁, u₁⟩ h₁ ⟨b₂, u₂⟩ h₂ heq
      simp only [Finset.mem_coe, U, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at h₁ h₂
      dsimp only at heq
      have hdiv := congrArg (· / M) heq
      have hmod := congrArg (· % M) heq
      rw [mul_comm b₁ M, mul_comm b₂ M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
        Nat.div_eq_of_lt h₁.2.1, Nat.div_eq_of_lt h₂.2.1, add_zero, add_zero] at hdiv
      rw [mul_comm b₁ M, mul_comm b₂ M, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h₁.2.1, Nat.mod_eq_of_lt h₂.2.1] at hmod
      exact Sigma.ext hdiv (heq_of_eq hmod)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨⟨r / M, r % M⟩, ?_, by dsimp only; rw [mul_comm, Nat.div_add_mod]⟩
      simp only [Finset.mem_coe, U, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨(Nat.div_lt_iff_lt_mul hM_pos).mpr hr.1, Nat.mod_lt r hM_pos, ?_⟩
      intro hd
      have h1 : r = M * (r / M) + r % M := (Nat.div_add_mod r M).symm
      exact hr.2 (h1 ▸ dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hd)
    · intro ⟨b, u⟩ _; rfl
  rw [hsplit]
  refine DivP.sum hp _ _ fun b _ => ?_
  have hbase := sum_inv_sq_units_divP hp hp5 he
  have hdiff : DivP p e ((∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹)) -
      ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_sub_distrib]
    refine DivP.sum hp _ _ fun u hu => ?_
    simp only [U, Finset.mem_filter, Finset.mem_range] at hu
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · exact absurd (dvd_zero p) hu.2
      · exact hpos
    have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hbu_ne : ((b * M + u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < b * M + u by omega).ne'
    have hrew : ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) - (((u : ℚ) ^ 2)⁻¹) =
        (-((p : ℚ) ^ e * (((b : ℚ) ^ 2 * (p : ℚ) ^ e + 2 * (b : ℚ) * (u : ℚ))))) *
          ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) * (((u : ℚ) ^ 2)⁻¹) := by
      simp only [M]; push_cast; field_simp; ring
    rw [hrew]
    have hpe : DivP p e ((p : ℚ) ^ e) := by simpa using DivP.of_nat_dvd (k := e) hp (dvd_refl (p ^ e))
    have hcoef : DivP p 0 ((b : ℚ) ^ 2 * (p : ℚ) ^ e + 2 * (b : ℚ) * (u : ℚ)) := by
      have h1 : DivP p 0 (((b ^ 2 * p ^ e + 2 * b * u : ℕ) : ℚ)) := DivP.nat_zero p hp _
      simpa using h1
    have hnum : DivP p e (-((p : ℚ) ^ e * ((b : ℚ) ^ 2 * (p : ℚ) ^ e + 2 * (b : ℚ) * (u : ℚ)))) := by
      simpa [add_zero] using (hpe.mul hp hcoef).neg
    have hnd1 : ¬ p ∣ (b * M + u) ^ 2 := by
      intro h
      exact hu.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_M b)).mp (hp.dvd_of_dvd_pow h))
    have hnd2 : ¬ p ∣ u ^ 2 := fun h => hu.2 (hp.dvd_of_dvd_pow h)
    have hinv1 : DivP p 0 ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd1 (Nat.pow_pos (by omega))
    have hinv2 : DivP p 0 (((u : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd2 (Nat.pow_pos hu_pos)
    simpa [add_zero] using (hnum.mul hp hinv1).mul hp hinv2
  have hbase' : DivP p e (∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) := hbase
  have hsum := hdiff.add hp hbase'
  simpa using hsum

private lemma sum_inv_mul_divP {p e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hm : p ^ e ∣ m) :
    DivP p e (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
      ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
  rcases hm with ⟨q, rfl⟩
  set S_set := (Finset.range (p ^ e * q)).filter (fun r => ¬ p ∣ r)
  have hp_dvd_m : p ∣ p ^ e * q := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
  -- Involution r -> m - r on S_set
  have hinv_sum : (∑ r ∈ S_set, ((((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹)) =
      ∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹) := by
    refine Finset.sum_nbij (fun r => p ^ e * q - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [S_set, Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact absurd (dvd_zero p) hr.2
        · exact hpos
      refine ⟨by omega, ?_⟩
      intro hd
      have h1 : p ∣ (p ^ e * q - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact hp_dvd_m
      exact hr.2 ((Nat.dvd_add_right hd).mp h1)
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      dsimp only at heq; omega
    · intro r hr
      simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range] at hr
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact absurd (dvd_zero p) hr.2
        · exact hpos
      refine ⟨p ^ e * q - r, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      intro hd
      have h1 : p ∣ (p ^ e * q - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact hp_dvd_m
      exact hr.2 ((Nat.dvd_add_right hd).mp h1)
    · intro _ _; rfl
  have hid : (2 : ℚ) * (∑ r ∈ S_set, ((r : ℚ) * ((p ^ e * q - r : ℕ) : ℚ))⁻¹) +
      (2 : ℚ) * (∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹)) =
      ((p ^ e * q : ℕ) : ℚ) ^ 2 * ∑ r ∈ S_set, (((r : ℚ) ^ 2 * ((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹) := by
    have h2 : (2 : ℚ) * (∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹)) =
        (∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹)) + ∑ r ∈ S_set, ((((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [hinv_sum]; ring
    rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [S_set, Finset.mem_filter, Finset.mem_range] at hr
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact absurd (dvd_zero p) hr.2
      · exact hpos
    have hmr_pos : 0 < p ^ e * q - r := by omega
    have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hmr_ne : ((p ^ e * q - r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hmr_pos.ne'
    have hadd : (r : ℚ) + ((p ^ e * q - r : ℕ) : ℚ) = ((p ^ e * q : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hr.1.le
    field_simp
    rw [← hadd]; ring
  have hrhs : DivP p e (((p ^ e * q : ℕ) : ℚ) ^ 2 *
      ∑ r ∈ S_set, (((r : ℚ) ^ 2 * ((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹)) := by
    have hm2 : DivP p (2 * e) (((p ^ e * q : ℕ) : ℚ) ^ 2) := by
      have h1 : DivP p e ((p ^ e * q : ℕ) : ℚ) := DivP.of_nat_dvd hp (dvd_mul_right _ _)
      have h2 := h1.mul hp h1
      rwa [← sq, ← two_mul] at h2
    have hsum0 : DivP p 0 (∑ r ∈ S_set, (((r : ℚ) ^ 2 * ((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹)) := by
      refine DivP.sum hp _ _ fun r hr => ?_
      simp only [S_set, Finset.mem_filter, Finset.mem_range] at hr
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact absurd (dvd_zero p) hr.2
        · exact hpos
      have hmr_nd : ¬ p ∣ (p ^ e * q - r) := by
        intro hd
        have h1 : p ∣ (p ^ e * q - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact hp_dvd_m
        exact hr.2 ((Nat.dvd_add_right hd).mp h1)
      have hnd : ¬ p ∣ (r ^ 2 * (p ^ e * q - r) ^ 2) := by
        intro hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact hr.2 (hp.dvd_of_dvd_pow h1)
        · exact hmr_nd (hp.dvd_of_dvd_pow h2)
      have hinv := DivP.inv_nat hnd (Nat.mul_pos (Nat.pow_pos hr_pos) (Nat.pow_pos (by omega)))
      simpa using hinv
    exact (hm2.mul hp hsum0).mono (by omega)
  have hsq : DivP p e (∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹)) := by
    simpa [S_set, mul_comm q (p ^ e)] using sum_inv_sq_block_divP (q := q) hp hp5 he
  have h2S : DivP p e ((2 : ℚ) * ∑ r ∈ S_set, ((r : ℚ) * ((p ^ e * q - r : ℕ) : ℚ))⁻¹) := by
    have hrew : (2 : ℚ) * (∑ r ∈ S_set, ((r : ℚ) * ((p ^ e * q - r : ℕ) : ℚ))⁻¹) =
        ((p ^ e * q : ℕ) : ℚ) ^ 2 * ∑ r ∈ S_set, (((r : ℚ) ^ 2 * ((p ^ e * q - r : ℕ) : ℚ) ^ 2)⁻¹) -
        (2 : ℚ) * (∑ r ∈ S_set, (((r : ℚ) ^ 2)⁻¹)) := by linarith
    rw [hrew]
    exact hrhs.sub hp (by simpa [zero_add] using (DivP.nat_zero p hp 2).mul hp hsq)
  have hp2 : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat hp2 (by decide)
  have hfin := hinv2.mul hp h2S
  have hcancel : (2 : ℚ)⁻¹ * ((2 : ℚ) * ∑ r ∈ S_set, ((r : ℚ) * ((p ^ e * q - r : ℕ) : ℚ))⁻¹) =
      ∑ r ∈ S_set, ((r : ℚ) * ((p ^ e * q - r : ℕ) : ℚ))⁻¹ := by ring
  rw [hcancel] at hfin
  simpa [zero_add] using hfin

private lemma sum_alt_inv_mul_divP {p e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hm : p ^ e ∣ m) :
    DivP p e (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
      (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
  set S_set := (Finset.range m).filter (fun r => ¬ p ∣ r)
  have hp_dvd_m : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hm
  rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hodd
  · -- m = m' + m' = 2 * m'
    have hm2 : m = 2 * m' := by omega
    have hcop2 : Nat.Coprime (p ^ e) 2 := by
      have h1 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
        intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
      exact h1.pow_left e
    have hm'_dvd : p ^ e ∣ m' := hcop2.dvd_of_dvd_mul_left (hm2 ▸ hm)
    -- Split S_set into even and odd r
    have hsplit : (∑ r ∈ S_set, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
        (2 : ℚ) * (∑ r ∈ S_set.filter (fun r => 2 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) -
        (∑ r ∈ S_set, ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not S_set (fun r => 2 ∣ r)
        (fun r => (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹)).symm
      have hpart2 := (Finset.sum_filter_add_sum_filter_not S_set (fun r => 2 ∣ r)
        (fun r => ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹)).symm
      have hev : (∑ r ∈ S_set.filter (fun r => 2 ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
          ∑ r ∈ S_set.filter (fun r => 2 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter] at hr
        rcases hr.2 with ⟨t, rfl⟩
        rw [Even.neg_one_pow ⟨t, by omega⟩, one_mul]
      have hodd' : (∑ r ∈ S_set.filter (fun r => ¬ 2 ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
          -(∑ r ∈ S_set.filter (fun r => ¬ 2 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter] at hr
        have ho : Odd r := Nat.odd_iff.mpr (by omega)
        rw [Odd.neg_one_pow ho]; ring
      rw [hpart, hev, hodd', hpart2]; ring
    have heven_eq : (2 : ℚ) * (∑ r ∈ S_set.filter (fun r => 2 ∣ r),
          ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
        (2 : ℚ)⁻¹ * ∑ k ∈ (Finset.range m').filter (fun k => ¬ p ∣ k),
          ((k : ℚ) * ((m' - k : ℕ) : ℚ))⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun k => 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨⟨by omega, ?_⟩, dvd_mul_right 2 k⟩
        intro hd
        rcases hp.dvd_mul.mp hd with h2 | hk'
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact hk.2 hk'
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro r hr
        simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range] at hr
        rcases hr.2 with ⟨k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, fun hd => hr.1.2 (dvd_mul_of_dvd_right hd 2)⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hsub : m - 2 * k = 2 * (m' - k) := by omega
        rw [hsub]; push_cast
        have hk_ne : (k : ℚ) ≠ 0 := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exact absurd (dvd_zero p) hk.2
          · exact_mod_cast hpos.ne'
        have hmk_ne : ((m' - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < m' - k by omega).ne'
        field_simp
    rw [hsplit, heven_eq]
    have hp2 : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat hp2 (by decide)
    have h1 := sum_inv_mul_divP hp hp5 he hm'_dvd
    have h2 := sum_inv_mul_divP hp hp5 he hm
    have h1' : DivP p e ((2 : ℚ)⁻¹ *
        ∑ k ∈ (Finset.range m').filter (fun k => ¬ p ∣ k),
          ((k : ℚ) * ((m' - k : ℕ) : ℚ))⁻¹) := by
      simpa [zero_add] using hinv2.mul hp h1
    exact h1'.sub hp h2
  · -- m odd: involution r -> m - r negates the sum!
    have hneg : (∑ r ∈ S_set, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
        -(∑ r ∈ S_set, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun r => m - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [S_set, Finset.mem_filter, Finset.mem_range] at hr ⊢
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · exact absurd (dvd_zero p) hr.2
          · exact hpos
        refine ⟨by omega, ?_⟩
        intro hd
        have h1 : p ∣ (m - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact hp_dvd_m
        exact hr.2 ((Nat.dvd_add_right hd).mp h1)
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        dsimp only at heq; omega
      · intro r hr
        simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range] at hr
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · exact absurd (dvd_zero p) hr.2
          · exact hpos
        refine ⟨m - r, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, S_set, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        intro hd
        have h1 : p ∣ (m - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact hp_dvd_m
        exact hr.2 ((Nat.dvd_add_right hd).mp h1)
      · intro r hr
        simp only [S_set, Finset.mem_filter, Finset.mem_range] at hr
        have hsub : m - (m - r) = r := by omega
        rw [hsub]
        have hsign : (-1 : ℚ) ^ (m - r) = -((-1 : ℚ) ^ r) := by
          have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hodd
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [Even.neg_one_pow ⟨t, ht⟩, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
          · rw [Odd.neg_one_pow ⟨t, ht⟩, Even.neg_one_pow (Nat.even_iff.mpr (by omega))]; norm_num
        rw [hsign]; ring
    have hzero : (∑ r ∈ S_set, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) = 0 := by linarith
    rw [hzero]; exact DivP.zero p e hp

private lemma miracle_sum_divP {p e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hm : p ^ e ∣ m) :
    DivP p e (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
      (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
        (((3 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) := by
  have hrew : (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
        (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
          (((3 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) =
      ((1 + 9 * (-1 : ℚ) ^ m)) *
        (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) -
      (3 * (1 + (-1 : ℚ) ^ m)) *
        (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hpow1 : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r) = (-1 : ℚ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hr.1.le]
    have hpow2 : (-1 : ℚ) ^ (m - r) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ r := by
      have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℚ) ^ (m - r) = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * (-1 : ℚ) ^ (m - r) := by
              rw [hsq, one_mul]
        _ = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r)) * (-1 : ℚ) ^ r := by ring
        _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ r := by rw [hpow1]
    have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [hpow2, div_mul_div_comm, div_eq_mul_inv]
    linear_combination 9 * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ * (-1 : ℚ) ^ m * hsq
  rw [hrew]
  have hc1 : DivP p 0 (1 + 9 * (-1 : ℚ) ^ m) := by
    simpa using DivP.int_zero p hp (1 + 9 * (-1 : ℤ) ^ m)
  have hc2 : DivP p 0 (3 * (1 + (-1 : ℚ) ^ m)) := by
    simpa using DivP.int_zero p hp (3 * (1 + (-1 : ℤ) ^ m))
  have h1 := sum_inv_mul_divP hp hp5 he hm
  have h2 := sum_alt_inv_mul_divP hp hp5 he hm
  have h1' : DivP p e ((1 + 9 * (-1 : ℚ) ^ m) *
      ∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    simpa [zero_add] using hc1.mul hp h1
  have h2' : DivP p e ((3 * (1 + (-1 : ℚ) ^ m)) *
      ∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
        (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    simpa [zero_add] using hc2.mul hp h2
  exact h1'.sub hp h2'

/-! ### Part 3: Integer Powers of PowerSeries and Universal Supercongruence -/

private noncomputable def powZ (f : PowerSeries ℚ) : ℤ → PowerSeries ℚ
  | .ofNat n => f ^ n
  | .negSucc n => (f⁻¹) ^ (n + 1)

private lemma powZ_ofNat (f : PowerSeries ℚ) (n : ℕ) : powZ f (n : ℤ) = f ^ n := rfl

private lemma powZ_zero (f : PowerSeries ℚ) : powZ f 0 = 1 := by simp [powZ]

private lemma powZ_one (f : PowerSeries ℚ) : powZ f 1 = f := by simp [powZ]

private lemma powZ_neg_one (f : PowerSeries ℚ) : powZ f (-1) = f⁻¹ := by
  change (f⁻¹) ^ 1 = f⁻¹; rw [pow_one]

private lemma powZ_neg (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (e : ℤ) :
    powZ f (-e) = (powZ f e)⁻¹ := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have hinv_inv : (f⁻¹)⁻¹ = f := by
    have hne : PowerSeries.constantCoeff f⁻¹ ≠ 0 := by
      have hc := congrArg PowerSeries.constantCoeff hmul
      rw [map_mul, map_one] at hc
      exact right_ne_zero_of_mul_eq_one hc
    have h2 := PowerSeries.mul_inv_cancel f⁻¹ hne
    calc (f⁻¹)⁻¹ = (f * f⁻¹) * (f⁻¹)⁻¹ := by rw [hmul, one_mul]
      _ = f * (f⁻¹ * (f⁻¹)⁻¹) := by ring
      _ = f := by rw [h2, mul_one]
  have hinv_pow : ∀ n : ℕ, (f ^ n)⁻¹ = (f⁻¹) ^ n := by
    intro n
    have h1 : f ^ n * (f⁻¹) ^ n = 1 := by rw [← mul_pow, hmul, one_pow]
    have hne : PowerSeries.constantCoeff (f ^ n) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero n hf
    have h2 := PowerSeries.mul_inv_cancel (f ^ n) hne
    calc (f ^ n)⁻¹ = (f ^ n)⁻¹ * (f ^ n * (f⁻¹) ^ n) := by rw [h1, mul_one]
      _ = (f ^ n * (f ^ n)⁻¹) * (f⁻¹) ^ n := by ring
      _ = (f⁻¹) ^ n := by rw [h2, one_mul]
  cases e with
  | ofNat n =>
      cases n with
      | zero => simp [powZ]
      | succ n =>
          change powZ f (Int.negSucc n) = (f ^ (n + 1))⁻¹
          rw [powZ, hinv_pow]
  | negSucc n =>
      change powZ f (Int.ofNat (n + 1)) = ((f⁻¹) ^ (n + 1))⁻¹
      rw [powZ]
      have h1 : (f⁻¹) ^ (n + 1) * f ^ (n + 1) = 1 := by rw [← mul_pow, mul_comm, hmul, one_pow]
      have hne : PowerSeries.constantCoeff ((f⁻¹) ^ (n + 1)) ≠ 0 := by
        have hc := congrArg PowerSeries.constantCoeff h1
        rw [map_mul, map_one] at hc
        exact left_ne_zero_of_mul_eq_one hc
      have h2 := PowerSeries.mul_inv_cancel ((f⁻¹) ^ (n + 1)) hne
      calc f ^ (n + 1) = ((f⁻¹) ^ (n + 1) * ((f⁻¹) ^ (n + 1))⁻¹) * f ^ (n + 1) := by
              rw [h2, one_mul]
        _ = ((f⁻¹) ^ (n + 1) * f ^ (n + 1)) * ((f⁻¹) ^ (n + 1))⁻¹ := by ring
        _ = ((f⁻¹) ^ (n + 1))⁻¹ := by rw [h1, one_mul]

private lemma powZ_add (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (a b : ℤ) :
    powZ f (a + b) = powZ f a * powZ f b := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have hcancel_nat : ∀ m n : ℕ, f ^ m * (f⁻¹) ^ n = powZ f ((m : ℤ) - (n : ℤ)) := by
    intro m n
    by_cases hmn : n ≤ m
    · have hsub : ((m : ℤ) - (n : ℤ)) = ((m - n : ℕ) : ℤ) := by omega
      rw [hsub, powZ_ofNat]
      have hsplit : f ^ m = f ^ (m - n) * f ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
      rw [hsplit, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]
    · have hlt : m < n := by omega
      have hsub : ((m : ℤ) - (n : ℤ)) = Int.negSucc (n - m - 1) := by omega
      rw [hsub, powZ, show n - m - 1 + 1 = n - m by omega]
      have hsplit : (f⁻¹) ^ n = (f⁻¹) ^ m * (f⁻¹) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hsplit, ← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change powZ f ((m + n : ℕ) : ℤ) = f ^ m * f ^ n
          rw [powZ_ofNat, pow_add]
      | negSucc n =>
          change powZ f ((m : ℤ) - ((n + 1 : ℕ) : ℤ)) = f ^ m * (f⁻¹) ^ (n + 1)
          exact (hcancel_nat m (n + 1)).symm
  | negSucc m =>
      cases b with
      | ofNat n =>
          have hrew : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
          rw [hrew, powZ, powZ, mul_comm]
          exact (hcancel_nat n (m + 1)).symm
      | negSucc n =>
          have hrew : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
          rw [hrew, powZ, powZ, powZ, ← pow_add]
          congr 1; omega

private lemma powZ_mul_int (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (a b : ℤ) :
    powZ f (a * b) = powZ (powZ f a) b := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have hne_a : PowerSeries.constantCoeff (powZ f a) ≠ 0 := by
    have h1 : powZ f a * powZ f (-a) = 1 := by rw [← powZ_add f hf, add_neg_cancel, powZ_zero]
    have hc := congrArg PowerSeries.constantCoeff h1
    rw [map_mul, map_one] at hc
    exact left_ne_zero_of_mul_eq_one hc
  have hnat : ∀ n : ℕ, powZ f (a * (n : ℤ)) = (powZ f a) ^ n := by
    intro n
    induction n with
    | zero => simp [powZ_zero]
    | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, powZ_add f hf, ih, pow_succ]
  cases b with
  | ofNat n => exact hnat n
  | negSucc n =>
      rw [powZ, ← powZ_neg f hf a,
        show a * Int.negSucc n = (-a) * ((n + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring]
      have hne_neg : PowerSeries.constantCoeff (powZ f (-a)) ≠ 0 := by
        rw [powZ_neg f hf a]
        have h1 := PowerSeries.mul_inv_cancel (powZ f a) hne_a
        have hc := congrArg PowerSeries.constantCoeff h1
        rw [map_mul, map_one] at hc
        exact right_ne_zero_of_mul_eq_one hc
      have hnat2 : ∀ m : ℕ, powZ f ((-a) * (m : ℤ)) = (powZ f (-a)) ^ m := by
        intro m
        induction m with
        | zero => simp [powZ_zero]
        | succ m ih =>
            rw [Nat.cast_succ, mul_add, mul_one, powZ_add f hf, ih, pow_succ]
      exact hnat2 (n + 1)

private lemma powZ_subst (f h : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0)
    (hh : PowerSeries.HasSubst h) (hh0 : PowerSeries.constantCoeff h = 0) (e : ℤ) :
    (powZ f e).subst h = powZ (f.subst h) e := by
  have hf_sub_ne : PowerSeries.constantCoeff (f.subst h) ≠ 0 := by
    have hc : PowerSeries.constantCoeff (f.subst h) = PowerSeries.constantCoeff f := by
      change MvPowerSeries.constantCoeff (f.subst h) = PowerSeries.constantCoeff f
      rw [PowerSeries.constantCoeff_subst hh f, finsum_eq_single _ 0]
      · simp
      · intro d hd
        rw [map_pow, show MvPowerSeries.constantCoeff h = 0 from hh0, zero_pow hd, smul_zero]
    rwa [hc]
  have hinv_subst : (f⁻¹).subst h = (f.subst h)⁻¹ := by
    have hmul : f.subst h * (f⁻¹).subst h = 1 := by
      rw [← PowerSeries.subst_mul hh, PowerSeries.mul_inv_cancel f hf]
      simpa using PowerSeries.subst_C (a := h) (1 : ℚ)
    have h2 := PowerSeries.mul_inv_cancel (f.subst h) hf_sub_ne
    calc (f⁻¹).subst h = ((f.subst h)⁻¹ * f.subst h) * (f⁻¹).subst h := by
            rw [mul_comm (f.subst h)⁻¹, h2, one_mul]
      _ = (f.subst h)⁻¹ * (f.subst h * (f⁻¹).subst h) := by ring
      _ = (f.subst h)⁻¹ := by rw [hmul, mul_one]
  cases e with
  | ofNat n => rw [powZ, powZ, PowerSeries.subst_pow hh]
  | negSucc n => rw [powZ, powZ, PowerSeries.subst_pow hh, hinv_subst]

private lemma derivative_powZ (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (e : ℤ) :
    PowerSeries.derivative ℚ (powZ f e) =
      PowerSeries.C (e : ℚ) * powZ f (e - 1) * PowerSeries.derivative ℚ f := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  cases e with
  | ofNat n =>
      cases n with
      | zero => simp [powZ]
      | succ n =>
          rw [powZ, PowerSeries.derivative_pow]
          have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hsub, powZ, Nat.add_sub_cancel]
          have hcast : ((n + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((n + 1 : ℕ) : ℚ) := by
            simp [map_natCast]
          rw [hcast]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc n =>
      rw [powZ, PowerSeries.derivative_pow, PowerSeries.derivative_inv']
      have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [hsub, powZ, Nat.add_sub_cancel]
      have hcast : ((n + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((n + 1 : ℕ) : ℚ) := by
        simp [map_natCast]
      have hneg : PowerSeries.C ((Int.negSucc n : ℤ) : ℚ) = -PowerSeries.C ((n + 1 : ℕ) : ℚ) := by
        rw [← map_neg]; congr 1
      rw [hcast, hneg]
      have hpow : (f⁻¹) ^ n * (f⁻¹) ^ 2 = (f⁻¹) ^ (n + 1 + 1) := by rw [← pow_add]
      calc PowerSeries.C ((n + 1 : ℕ) : ℚ) * (f⁻¹) ^ n * (-(f⁻¹) ^ 2 * PowerSeries.derivative ℚ f)
          = -PowerSeries.C ((n + 1 : ℕ) : ℚ) * ((f⁻¹) ^ n * (f⁻¹) ^ 2) * PowerSeries.derivative ℚ f := by
              ring
        _ = -PowerSeries.C ((n + 1 : ℕ) : ℚ) * (f⁻¹) ^ (n + 1 + 1) * PowerSeries.derivative ℚ f := by
              rw [hpow]

private lemma constantCoeff_powZ (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f = 1) (e : ℤ) :
    PowerSeries.constantCoeff (powZ f e) = 1 := by
  have hne : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hinv : PowerSeries.constantCoeff f⁻¹ = 1 := by
    have hc := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel f hne)
    rw [map_mul, map_one, hf, one_mul] at hc
    exact hc
  cases e with
  | ofNat n => rw [powZ, map_pow, hf, one_pow]
  | negSucc n => rw [powZ, map_pow, hinv, one_pow]

-- Fundamental rational function g(z) = (1 - z) / (1 + z)^3
private noncomputable def g_ps : PowerSeries ℚ :=
  (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3

private lemma constantCoeff_g_ps : PowerSeries.constantCoeff g_ps = 1 := by
  have hinv : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) = 1 := by
    have hc := congrArg PowerSeries.constantCoeff
      (PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries ℚ) (by simp))
    rw [map_mul, map_one] at hc
    simp only [map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul] at hc
    exact hc
  simp [g_ps, hinv]

private lemma g_ps_eq_map_int :
    ∃ g_int : PowerSeries ℤ, PowerSeries.constantCoeff g_int = 1 ∧
      PowerSeries.map (Int.castRingHom ℚ) g_int = g_ps := by
  let u_inv : PowerSeries ℤ := (1 + PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  refine ⟨(1 - PowerSeries.X) * u_inv ^ 3, ?_, ?_⟩
  · simp [u_inv, PowerSeries.constantCoeff_invOfUnit]
  · rw [map_mul, map_sub, map_one, PowerSeries.map_X, map_pow]
    congr 2
    have hm_int : (1 + PowerSeries.X : PowerSeries ℤ) * u_inv = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, map_add, map_one, PowerSeries.map_X] at hm_q
    have hq_inv := PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries ℚ) (by simp)
    calc PowerSeries.map (Int.castRingHom ℚ) u_inv
        = ((1 + PowerSeries.X)⁻¹ * (1 + PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u_inv := by
            rw [mul_comm (1 + PowerSeries.X)⁻¹, hq_inv, one_mul]
      _ = (1 + PowerSeries.X)⁻¹ * ((1 + PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u_inv) := by
            ring
      _ = (1 + PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]

private lemma powZ_g_ps_eq_map_int (e : ℤ) :
    ∃ f_int : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) f_int = powZ g_ps e := by
  obtain ⟨g_int, hg1, hgm⟩ := g_ps_eq_map_int
  have hinv_map : PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1) = g_ps⁻¹ := by
    have hm_int : g_int * g_int.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit g_int 1 (by simpa using hg1)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, hgm, map_one] at hm_q
    have hq_inv := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
    calc PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1)
        = (g_ps⁻¹ * g_ps) * PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1) := by
            rw [mul_comm g_ps⁻¹, hq_inv, one_mul]
      _ = g_ps⁻¹ * (g_ps * PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1)) := by ring
      _ = g_ps⁻¹ := by rw [hm_q, mul_one]
  cases e with
  | ofNat n => exact ⟨g_int ^ n, by rw [map_pow, hgm, powZ]⟩
  | negSucc n => exact ⟨(g_int.invOfUnit 1) ^ (n + 1), by rw [map_pow, hinv_map, powZ]⟩

private lemma coeff_powZ_g_int (e : ℤ) (m : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff m (powZ g_ps e) = (z : ℚ) := by
  obtain ⟨f_int, hf⟩ := powZ_g_ps_eq_map_int e
  refine ⟨PowerSeries.coeff m f_int, ?_⟩
  rw [← hf, PowerSeries.coeff_map]; rfl

private lemma coeff_deriv_powZ_g_int (e : ℤ) (m : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff m (powZ g_ps e * PowerSeries.derivative ℚ g_ps) = (z : ℚ) := by
  obtain ⟨f_int, hf⟩ := powZ_g_ps_eq_map_int e
  obtain ⟨g_int, _, hgm⟩ := g_ps_eq_map_int
  refine ⟨PowerSeries.coeff m (f_int * PowerSeries.derivative ℤ g_int), ?_⟩
  have hderiv_map : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.derivative ℤ g_int) =
      PowerSeries.derivative ℚ g_ps := by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      ← hgm, PowerSeries.coeff_map]
    simp
  have hprod := congrArg (PowerSeries.coeff m)
    (show PowerSeries.map (Int.castRingHom ℚ) (f_int * PowerSeries.derivative ℤ g_int) =
      powZ g_ps e * PowerSeries.derivative ℚ g_ps by rw [map_mul, hf, hderiv_map])
  rw [PowerSeries.coeff_map] at hprod
  exact hprod.symm

private lemma coeff_powZ_g_divP {p v m : ℕ} {e : ℤ} (hp : p.Prime)
    (hm : 1 ≤ m) (hv : p ^ v ∣ e.natAbs) :
    DivP p (v - padicValNat p m) (PowerSeries.coeff m (powZ g_ps e)) := by
  by_cases hle : v ≤ padicValNat p m
  · rw [Nat.sub_eq_zero_of_le hle]
    obtain ⟨z, hz⟩ := coeff_powZ_g_int e m
    rw [hz]; exact DivP.int_zero p hp z
  · have hlt : padicValNat p m < v := by omega
    have hcoeff_eq : PowerSeries.coeff m (powZ g_ps e) =
        ((e : ℚ) * PowerSeries.coeff (m - 1) (powZ g_ps (e - 1) * PowerSeries.derivative ℚ g_ps)) /
          (m : ℚ) := by
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show 0 < m by omega).ne'
      rw [eq_div_iff hm_ne]
      have h1 := PowerSeries.coeff_derivative (powZ g_ps e) (m - 1)
      have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel hm
      rw [Nat.sub_add_cancel hm, hcast] at h1
      rw [← h1, derivative_powZ g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero) e,
        mul_assoc, PowerSeries.coeff_C_mul]
    rw [hcoeff_eq]
    obtain ⟨z, hz⟩ := coeff_deriv_powZ_g_int (e - 1) (m - 1)
    rw [hz]
    have hnum : DivP p v ((e : ℚ) * (z : ℚ)) := by
      simpa [add_zero] using (DivP.of_int_natAbs_dvd hp hv).mul hp (DivP.int_zero p hp z)
    have hexp : v - padicValNat p m + padicValNat p m = v := Nat.sub_add_cancel hlt.le
    exact DivP.div_nat_of_padic hp (by omega) (by rwa [hexp]) (le_refl _)

private lemma log_deriv_g_ps_rat :
    PowerSeries.derivative ℚ g_ps * g_ps⁻¹ =
      -(1 - PowerSeries.X : PowerSeries ℚ)⁻¹ - 3 * (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ := by
  have hu_inv : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hm_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hg_inv : g_ps⁻¹ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3 := by
    have hmul : g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) = 1 := by
      dsimp only [g_ps]
      calc (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 3 *
              ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)
          = ((1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) *
              ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹) ^ 3 := by rw [mul_pow]; ring
        _ = 1 := by rw [hm_inv, hu_inv, one_pow, mul_one]
    have h2 := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
    calc g_ps⁻¹ = g_ps⁻¹ * (g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)) := by
            rw [hmul, mul_one]
      _ = (g_ps * g_ps⁻¹) * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) := by ring
      _ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3 := by rw [h2, one_mul]
  have hdg : PowerSeries.derivative ℚ g_ps =
      -((1 + PowerSeries.X)⁻¹) ^ 3 - 3 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 4 := by
    dsimp only [g_ps]
    rw [(PowerSeries.derivative ℚ).leibniz]
    have hd1 : PowerSeries.derivative ℚ (1 - PowerSeries.X : PowerSeries ℚ) = -1 := by
      rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub]
    have hd2 : PowerSeries.derivative ℚ (((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 3) =
        -3 * ((1 + PowerSeries.X)⁻¹) ^ 4 := by
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv']
      have hd3 : PowerSeries.derivative ℚ (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
        rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
      rw [hd3]; push_cast; ring
    rw [hd1, hd2, smul_eq_mul, smul_eq_mul]; ring
  rw [hdg, hg_inv]
  have h1 : (-((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 3) *
      ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) = -(1 - PowerSeries.X)⁻¹ := by
    calc (-((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 3) *
            ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)
        = -(1 - PowerSeries.X)⁻¹ * ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 3 := by
            rw [mul_pow]; ring
      _ = -(1 - PowerSeries.X)⁻¹ := by rw [hu_inv, one_pow, mul_one]
  have h2 : (-(3 * (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 4)) *
      ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) = -3 * (1 + PowerSeries.X)⁻¹ := by
    calc (-(3 * (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 4)) *
            ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)
        = -3 * (1 + PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
            ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 3 := by rw [mul_pow]; ring
      _ = -3 * (1 + PowerSeries.X)⁻¹ := by rw [hm_inv, hu_inv, one_pow, mul_one, mul_one]
  calc (-((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 3 -
          3 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 4) *
        ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)
      = (-((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 3) *
          ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) +
        (-(3 * (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 4)) *
          ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) := by ring
    _ = -(1 - PowerSeries.X)⁻¹ - 3 * (1 + PowerSeries.X)⁻¹ := by rw [h1, h2]; ring

private lemma log_deriv_g_ps :
    PowerSeries.derivative ℚ g_ps * g_ps⁻¹ =
      PowerSeries.mk (fun m => ((3 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ)) := by
  have hu_inv : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hm_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hLHS : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) * (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) =
      2 * PowerSeries.X - 4 := by
    rw [log_deriv_g_ps_rat]
    calc (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) *
            (-(1 - PowerSeries.X)⁻¹ - 3 * (1 + PowerSeries.X)⁻¹)
        = -(1 + PowerSeries.X) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) -
          3 * (1 - PowerSeries.X) * ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) := by ring
      _ = 2 * PowerSeries.X - 4 := by rw [hm_inv, hu_inv]; ring
  have hRHS : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) *
      PowerSeries.mk (fun m => ((3 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ)) = 2 * PowerSeries.X - 4 := by
    ext k
    rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
      show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat PowerSeries.C 4).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C]
    match k with
    | 0 => rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num
    | 1 => rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; norm_num
    | k + 2 =>
        rw [if_pos (by omega), show k + 2 - 2 = k by omega, PowerSeries.coeff_mk,
          if_neg (by omega), if_neg (by omega), mul_zero, sub_zero]
        have hpow : (-1 : ℤ) ^ (k + 2 + 1) = (-1 : ℤ) ^ (k + 1) := by
          rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]; norm_num
        rw [hpow, sub_self]
  have hne : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp at this
  exact mul_left_cancel₀ hne (hLHS.trans hRHS.symm)

private lemma coeff_mul_subst_eq_sum (P F G : PowerSeries ℚ) (hG0 : PowerSeries.constantCoeff G = 0)
    (K : ℕ) :
    PowerSeries.coeff K (P * F.subst G) =
      ∑ d ∈ Finset.range (K + 1), PowerSeries.coeff d F * PowerSeries.coeff K (P * G ^ d) := by
  have hG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  have hXdvd : PowerSeries.X ∣ G := by
    rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0; rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  -- Decompose F = trunc (K + 1) F + X ^ (K + 1) * F_rem
  let F_rem : PowerSeries ℚ := PowerSeries.mk (fun j => PowerSeries.coeff (j + (K + 1)) F)
  have hF_decomp : F = (∑ d ∈ Finset.range (K + 1), PowerSeries.C (PowerSeries.coeff d F) * PowerSeries.X ^ d) +
      PowerSeries.X ^ (K + 1) * F_rem := by
    ext m
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    have hsum : (∑ d ∈ Finset.range (K + 1),
        PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff d F) * PowerSeries.X ^ d)) =
        if m < K + 1 then PowerSeries.coeff m F else 0 := by
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs with hm
      · rw [Finset.sum_eq_single m]
        · simp
        · intro d _ hdm; simp [Ne.symm hdm]
        · intro h; exact absurd (Finset.mem_range.mpr hm) h
      · exact Finset.sum_eq_zero fun d hd => by
          rw [Finset.mem_range] at hd; simp [show m ≠ d by omega]
    rw [hsum]
    by_cases hm : m < K + 1
    · rw [if_pos hm, if_neg (by omega), add_zero]
    · rw [if_neg hm, if_pos (by omega), zero_add]
      simp only [F_rem, PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega : K + 1 ≤ m)]
  have hsubst_sum : ∀ N : ℕ, (∑ d ∈ Finset.range N,
      PowerSeries.C (PowerSeries.coeff d F) * PowerSeries.X ^ d).subst G =
      ∑ d ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff d F) * G ^ d := by
    intro N
    induction N with
    | zero => simpa using PowerSeries.subst_C (a := G) (0 : ℚ)
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, PowerSeries.subst_add hG, ih,
          PowerSeries.subst_mul hG, PowerSeries.subst_C, PowerSeries.subst_pow hG,
          PowerSeries.subst_X hG]
        rfl
  have hrem_zero : PowerSeries.coeff K (P * (PowerSeries.X ^ (K + 1) * F_rem).subst G) = 0 := by
    rw [PowerSeries.subst_mul hG, PowerSeries.subst_pow hG, PowerSeries.subst_X hG]
    have hdvd : PowerSeries.X ^ (K + 1) ∣ P * (G ^ (K + 1) * F_rem.subst G) := by
      have h1 : PowerSeries.X ^ (K + 1) ∣ G ^ (K + 1) := pow_dvd_pow_of_dvd hXdvd (K + 1)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) P
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd) K (by omega)
  conv_lhs => rw [hF_decomp, PowerSeries.subst_add hG, mul_add, map_add, hrem_zero, add_zero,
    hsubst_sum (K + 1), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc, mul_comm P (PowerSeries.C _), mul_assoc, PowerSeries.coeff_C_mul]

private lemma coeff_pow_divP {p v : ℕ} (hp : p.Prime) (L : PowerSeries ℚ)
    (hL : ∀ m, DivP p v (PowerSeries.coeff m L)) :
    ∀ d m, DivP p (d * v) (PowerSeries.coeff m (L ^ d)) := by
  intro d
  induction d with
  | zero =>
      intro m
      rw [pow_zero, zero_mul, PowerSeries.coeff_one]
      split_ifs
      · simpa using DivP.nat_zero p hp 1
      · exact DivP.zero p 0 hp
  | succ d ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      refine DivP.sum hp _ _ fun x _ => ?_
      rw [Nat.add_mul, one_mul]
      exact (ih x.1).mul hp (hL x.2)

private lemma W_supercong_ge5 {p s n k : ℕ} {c : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hc : c ≠ 0) (hs : 0 < s) (hn : 0 < n) (hk : 0 < k) :
    let N := n * p ^ (k - 1)
    let e := padicValNat p c.natAbs
    DivP p (3 * k + e)
      (PowerSeries.coeff (s * (N * p)) (powZ g_ps (c * ((N * p : ℕ) : ℤ))) -
        PowerSeries.coeff (s * N) (powZ g_ps (c * (N : ℤ)))) := by
  have : Fact p.Prime := ⟨hp⟩
  intro N e
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hN_pos : 0 < N := Nat.mul_pos hn (Nat.pow_pos hp.pos)
  have hN_dvd : p ^ (k - 1) ∣ N := dvd_mul_left _ _
  have hNp_dvd : p ^ k ∣ N * p := by
    have : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [this]; exact Nat.mul_dvd_mul_right hN_dvd p
  have hc_dvd : p ^ e ∣ c.natAbs := pow_padicValNat_dvd
  have hM_dvd : p ^ (k - 1) ∣ s * N := dvd_mul_of_dvd_right hN_dvd s
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [constantCoeff_g_ps]; exact one_ne_zero
  have hXp : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow hp.ne_zero
  have hXp0 : PowerSeries.constantCoeff (PowerSeries.X ^ p : PowerSeries ℚ) = 0 := by
    simp [hp.ne_zero]
  set P : PowerSeries ℚ := (powZ g_ps (c * (N : ℤ))).subst (PowerSeries.X ^ p : PowerSeries ℚ)
  set H : PowerSeries ℚ :=
    powZ g_ps (c * ((N * p : ℕ) : ℤ)) *
      powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ)))
  have hfactor : powZ g_ps (c * ((N * p : ℕ) : ℤ)) = P * H := by
    have hgp_ne : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) ≠ 0 := by
      rw [PowerSeries.constantCoeff_subst_X_pow hp.ne_zero]; simpa using hg_ne
    have hP_eq : P = powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (c * (N : ℤ)) :=
      powZ_subst g_ps (PowerSeries.X ^ p : PowerSeries ℚ) hg_ne hXp hXp0 (c * (N : ℤ))
    calc powZ g_ps (c * ((N * p : ℕ) : ℤ))
        = (powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (c * (N : ℤ)) *
            powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ)))) *
            powZ g_ps (c * ((N * p : ℕ) : ℤ)) := by
              rw [← powZ_add _ hgp_ne, add_neg_cancel, powZ_zero, one_mul]
      _ = P * H := by rw [hP_eq]; ring
  let L_unit : PowerSeries ℚ := PowerSeries.mk fun m =>
    if m = 0 ∨ p ∣ m then 0 else ((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)
  let L : PowerSeries ℚ := PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) * L_unit
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul]
    simp [L_unit]
  have hL_subst : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  have hnegL_subst : PowerSeries.HasSubst (-L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hL0])
  -- Compute derivative of L_unit
  have hdL_unit : PowerSeries.derivative ℚ L_unit =
      PowerSeries.derivative ℚ g_ps * g_ps⁻¹ -
        ((PowerSeries.derivative ℚ g_ps * g_ps⁻¹).subst (PowerSeries.X ^ p : PowerSeries ℚ)) *
          PowerSeries.X ^ (p - 1) := by
    ext m
    dsimp only [L_unit]
    rw [PowerSeries.coeff_derivative, map_sub, log_deriv_g_ps, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    have hsub_term : PowerSeries.coeff m
        (((PowerSeries.mk (fun k => ((3 * (-1 : ℤ) ^ (k + 1) - 1 : ℤ) : ℚ))).subst
          (PowerSeries.X ^ p : PowerSeries ℚ)) * PowerSeries.X ^ (p - 1)) =
        if p ∣ (m + 1) then ((3 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ) else 0 := by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rw [PowerSeries.coeff_subst_X_pow hp.ne_zero]
        have hdvd : p ∣ (m - (p - 1)) := by
          rcases h2 with ⟨j, hj⟩
          have hj1 : 1 ≤ j := by
            rcases Nat.eq_zero_or_pos j with rfl | hpos
            · omega
            · exact hpos
          refine ⟨j - 1, ?_⟩
          have : p * (j - 1) + p = p * j := by
            conv_rhs => rw [show j = (j - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [if_pos hdvd, PowerSeries.coeff_mk]
        have hq_eq : (m - (p - 1)) / p + 1 = (m + 1) / p := by
          rcases h2 with ⟨j, hj⟩
          have hj1 : 1 ≤ j := by
            rcases Nat.eq_zero_or_pos j with rfl | hpos
            · omega
            · exact hpos
          have hsub_eq : m - (p - 1) = p * (j - 1) := by
            have : p * (j - 1) + p = p * j := by
              conv_rhs => rw [show j = (j - 1) + 1 by omega, mul_add, mul_one]
            omega
          rw [hsub_eq, hj, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]
          omega
        rw [hq_eq]
        have hpar : ((m + 1) / p) % 2 = (m + 1) % 2 := by
          rcases h2 with ⟨j, hj⟩
          rw [hj, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod]
        have hpow_eq : (-1 : ℤ) ^ ((m + 1) / p) = (-1 : ℤ) ^ (m + 1) := by
          rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), Even.neg_one_pow ⟨t, ht⟩]
          · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Odd.neg_one_pow ⟨t, ht⟩]
        simp [hpow_eq]
      · rw [PowerSeries.coeff_subst_X_pow hp.ne_zero]
        have hndvd : ¬ p ∣ (m - (p - 1)) := by
          intro hd
          apply h2
          have : m + 1 = (m - (p - 1)) + p := by omega
          rw [this]; exact dvd_add hd (dvd_refl p)
        rw [if_neg hndvd]
      · exfalso
        rcases h2 with ⟨j, hj⟩
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · omega
          · exact hpos
        have : p ≤ p * j := Nat.le_mul_of_pos_right p hj1
        omega
      · rfl
    rw [hsub_term]
    by_cases hd : p ∣ (m + 1)
    · rw [if_pos (Or.inr hd), if_pos hd, zero_mul, sub_self]
    · rw [if_neg (by push Not; exact ⟨by omega, hd⟩), if_neg hd, sub_zero]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
  -- Verify ODE: H' = L' * H
  have hdH : PowerSeries.derivative ℚ H = PowerSeries.derivative ℚ L * H := by
    have hgp_ne : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) ≠ 0 := by
      rw [PowerSeries.constantCoeff_subst_X_pow hp.ne_zero]; simpa using hg_ne
    have hH_inv_cancel : ∀ (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (a : ℤ),
        powZ f (a - 1) = powZ f a * f⁻¹ := by
      intro f hf a
      rw [sub_eq_add_neg, powZ_add f hf, powZ_neg_one]
    have hgp_d : PowerSeries.derivative ℚ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) =
        (PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
          (PowerSeries.C (p : ℚ) * PowerSeries.X ^ (p - 1)) := by
      rw [PowerSeries.derivative_subst hXp, PowerSeries.derivative_pow, PowerSeries.derivative_X,
        mul_one]
      have hcast : ((p : ℕ) : PowerSeries ℚ) = PowerSeries.C (p : ℚ) := by simp [map_natCast]
      rw [hcast]
    have hgp_inv_subst : (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ))⁻¹ =
        g_ps⁻¹.subst (PowerSeries.X ^ p : PowerSeries ℚ) := by
      have h1 := powZ_subst g_ps (PowerSeries.X ^ p : PowerSeries ℚ) hg_ne hXp hXp0 (-1)
      simpa [powZ_neg_one] using h1.symm
    have hdL : PowerSeries.derivative ℚ L =
        PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) * PowerSeries.derivative ℚ L_unit := by
      dsimp only [L]
      rw [(PowerSeries.derivative ℚ).leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero]
    dsimp only [H]
    rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
      derivative_powZ g_ps hg_ne, derivative_powZ _ hgp_ne,
      hH_inv_cancel g_ps hg_ne, hH_inv_cancel _ hgp_ne, hgp_d, hgp_inv_subst, hdL, hdL_unit,
      PowerSeries.subst_mul hXp]
    have hc_eq : PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) * PowerSeries.C (p : ℚ) =
        -PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [← map_mul, ← map_neg]; congr 1; push_cast; ring
    calc powZ g_ps (c * ((N * p : ℕ) : ℤ)) *
          (PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) *
            (powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ))) *
              g_ps⁻¹.subst (PowerSeries.X ^ p : PowerSeries ℚ)) *
            ((PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
              (PowerSeries.C (p : ℚ) * PowerSeries.X ^ (p - 1)))) +
        powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ))) *
          (PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) *
            (powZ g_ps (c * ((N * p : ℕ) : ℤ)) * g_ps⁻¹) *
            PowerSeries.derivative ℚ g_ps)
        = (PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) *
              (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) +
            (PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) * PowerSeries.C (p : ℚ)) *
              ((PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
                g_ps⁻¹.subst (PowerSeries.X ^ p : PowerSeries ℚ) * PowerSeries.X ^ (p - 1))) *
          (powZ g_ps (c * ((N * p : ℕ) : ℤ)) *
            powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ)))) := by ring
      _ = PowerSeries.C ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) *
            (PowerSeries.derivative ℚ g_ps * g_ps⁻¹ -
              (PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
                g_ps⁻¹.subst (PowerSeries.X ^ p : PowerSeries ℚ) * PowerSeries.X ^ (p - 1)) *
            (powZ g_ps (c * ((N * p : ℕ) : ℤ)) *
              powZ (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) (-(c * (N : ℤ)))) := by rw [hc_eq]; ring
  -- Deduce H = (exp ℚ).subst L via ODE uniqueness
  have hH_exp : H = (PowerSeries.exp ℚ).subst L := by
    have hconst_exp : ∀ F : PowerSeries ℚ, PowerSeries.HasSubst F →
        PowerSeries.constantCoeff F = 0 →
        PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst F) = 1 := by
      intro F hF hF0
      change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst F) = 1
      rw [PowerSeries.constantCoeff_subst hF, finsum_eq_single _ 0]
      · simp
      · intro d hd
        rw [map_pow, show MvPowerSeries.constantCoeff F = 0 from hF0, zero_pow hd, smul_zero]
    have hH0 : PowerSeries.constantCoeff H = 1 := by
      have hgp1 : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ p : PowerSeries ℚ)) = 1 := by
        rw [PowerSeries.constantCoeff_subst_X_pow hp.ne_zero]; simpa using constantCoeff_g_ps
      simp only [H, map_mul, constantCoeff_powZ g_ps constantCoeff_g_ps,
        constantCoeff_powZ _ hgp1, mul_one]
    have hprod1 : H * (PowerSeries.exp ℚ).subst (-L) = 1 := by
      apply PowerSeries.derivative.ext
      · rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul, hdH,
          PowerSeries.derivative_subst hnegL_subst, PowerSeries.derivative_exp,
          map_neg, PowerSeries.derivative_one]
        ring
      · rw [map_mul, hH0, hconst_exp (-L) hnegL_subst (by simp [hL0]), mul_one, map_one]
    have hprod2 : (PowerSeries.exp ℚ).subst L * (PowerSeries.exp ℚ).subst (-L) = 1 := by
      apply PowerSeries.derivative.ext
      · rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
          PowerSeries.derivative_subst hL_subst, PowerSeries.derivative_subst hnegL_subst,
          PowerSeries.derivative_exp, map_neg, PowerSeries.derivative_one]
        ring
      · rw [map_mul, hconst_exp L hL_subst hL0, hconst_exp (-L) hnegL_subst (by simp [hL0]),
          mul_one, map_one]
    calc H = H * ((PowerSeries.exp ℚ).subst L * (PowerSeries.exp ℚ).subst (-L)) := by
            rw [hprod2, mul_one]
      _ = (H * (PowerSeries.exp ℚ).subst (-L)) * (PowerSeries.exp ℚ).subst L := by ring
      _ = (PowerSeries.exp ℚ).subst L := by rw [hprod1, one_mul]
  -- Expand coeff (s * (N * p)) (P * (exp ℚ).subst L)
  set M := s * N
  have hMp : s * (N * p) = M * p := by simp only [M]; ring
  rw [hMp, hfactor, hH_exp, coeff_mul_subst_eq_sum P (PowerSeries.exp ℚ) L hL0 (M * p)]
  -- Split off d = 0, d = 1, d = 2, and d >= 3
  have hMp3 : 3 ≤ M * p := by
    have hM1 : 1 ≤ M := Nat.mul_pos hs hN_pos
    nlinarith
  have hrange_split : (∑ d ∈ Finset.range (M * p + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ d)) =
      PowerSeries.coeff 0 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 0) +
      PowerSeries.coeff 1 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 1) +
      PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 2) +
      ∑ d ∈ Finset.Ico 3 (M * p + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ d) := by
    have hu : Finset.range (M * p + 1) = Finset.range 3 ∪ Finset.Ico 3 (M * p + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (M * p + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hrange_split]
  -- d = 0 cancels with the subtracted term!
  have hexp_q : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.exp ℚ) = ((m.factorial : ℚ))⁻¹ := by
    intro m; rw [PowerSeries.coeff_exp, one_div]; rfl
  have hd0 : PowerSeries.coeff 0 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 0) =
      PowerSeries.coeff M (powZ g_ps (c * (N : ℤ))) := by
    rw [hexp_q, pow_zero, mul_one]
    simp only [P, PowerSeries.coeff_subst_X_pow hp.ne_zero, dvd_mul_left, ↓reduceIte,
      Nat.mul_div_cancel _ hp.pos, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    rfl
  -- d = 1 vanishes identically!
  have hd1 : PowerSeries.coeff 1 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 1) = 0 := by
    suffices h0 : PowerSeries.coeff (M * p) (P * L) = 0 by rw [pow_one, h0, mul_zero]
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hdx : p ∣ x.1
    · have hdx2 : p ∣ x.2 := (Nat.dvd_add_right hdx).mp (hx.symm ▸ dvd_mul_left p M)
      have hL_zero : PowerSeries.coeff x.2 L = 0 := by
        simp only [L, L_unit, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hdx2, or_true,
          ↓reduceIte, mul_zero]
      rw [hL_zero, mul_zero]
    · have hP_zero : PowerSeries.coeff x.1 P = 0 := by
        simp only [P, PowerSeries.coeff_subst_X_pow hp.ne_zero, hdx, ↓reduceIte]
      rw [hP_zero, zero_mul]
  rw [hd0, hd1, add_zero]
  have hcancel_d0 : PowerSeries.coeff M (powZ g_ps (c * (N : ℤ))) +
      PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 2) +
      (∑ d ∈ Finset.Ico 3 (M * p + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ d)) -
      PowerSeries.coeff M (powZ g_ps (c * (N : ℤ))) =
      PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ 2) +
      ∑ d ∈ Finset.Ico 3 (M * p + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * p) (P * L ^ d) := by ring
  rw [hcancel_d0]
  refine DivP.add hp ?_ ?_
  · -- d = 2 term
    have hL2 : L ^ 2 = PowerSeries.C (((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) * L_unit ^ 2 := by
      dsimp only [L]; rw [mul_pow, ← map_pow]
    rw [hL2, mul_left_comm P (PowerSeries.C _), PowerSeries.coeff_C_mul, hexp_q]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    rw [← one_div]
    have hpref : DivP p (2 * k + 2 * e)
        ((1 / 2 : ℚ) * ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) := by
      have hp2 : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide) hd; omega
      have h12 : DivP p 0 (1 / 2 : ℚ) := by simpa [one_div] using DivP.inv_nat hp2 (by decide)
      have hcNp : DivP p (k + e) ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) := by
        have h1 : DivP p e (c : ℚ) := DivP.of_int_natAbs_dvd hp hc_dvd
        have h2 : DivP p k ((N * p : ℕ) : ℚ) := DivP.of_nat_dvd hp hNp_dvd
        have hm := h2.mul hp h1
        have hrew : ((N * p : ℕ) : ℚ) * (c : ℚ) = ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) := by
          push_cast; ring
        rwa [hrew] at hm
      have hsq := hcNp.mul hp hcNp
      rw [← sq] at hsq
      have hprod : DivP p (0 + (k + e + (k + e)))
          ((1 / 2 : ℚ) * ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) :=
        h12.mul hp hsq
      exact hprod.mono (by omega)
    have hconv : PowerSeries.coeff (M * p) (P * L_unit ^ 2) =
        ∑ j ∈ Finset.Icc 1 M,
          PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
            PowerSeries.coeff (j * p) (L_unit ^ 2) := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a P * PowerSeries.coeff b (L_unit ^ 2))]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M * p + 1)) (fun a => p ∣ a)]
      have hndvd_zero : (∑ a ∈ (Finset.range (M * p + 1)).filter (fun a => ¬ p ∣ a),
          PowerSeries.coeff a P * PowerSeries.coeff (M * p - a) (L_unit ^ 2)) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_filter] at ha
        simp only [P, PowerSeries.coeff_subst_X_pow hp.ne_zero, ha.2, ↓reduceIte, zero_mul]
      rw [hndvd_zero, add_zero]
      -- Biject a = (M - j) * p for j in range (M + 1), then drop j = 0 since coeff 0 (L_unit^2) = 0
      have hbij : (∑ a ∈ (Finset.range (M * p + 1)).filter (fun a => p ∣ a),
            PowerSeries.coeff a P * PowerSeries.coeff (M * p - a) (L_unit ^ 2)) =
          ∑ j ∈ Finset.range (M + 1),
            PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
              PowerSeries.coeff (j * p) (L_unit ^ 2) := by
        symm
        refine Finset.sum_nbij (fun j => (M - j) * p) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
          exact ⟨by have : (M - j) * p ≤ M * p := Nat.mul_le_mul_right p (Nat.sub_le M j); omega,
            dvd_mul_left p _⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          dsimp only at heq
          have h1 := Nat.eq_of_mul_eq_mul_right hp.pos heq
          omega
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
          rcases ha.2 with ⟨t, rfl⟩
          have ht : t ≤ M := by
            by_contra hgt
            have : (M + 1) * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
            nlinarith [hp.pos]
          refine ⟨M - t, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; rw [Nat.sub_sub_self ht, mul_comm]
        · intro j hj
          rw [Finset.mem_range] at hj
          have hsub : M * p - (M - j) * p = j * p := by
            rw [← Nat.sub_mul, Nat.sub_sub_self (by omega)]
          simp only [P, PowerSeries.coeff_subst_X_pow hp.ne_zero, dvd_mul_left, ↓reduceIte,
            Nat.mul_div_cancel _ hp.pos, hsub]
          rfl
      rw [hbij]
      have hdrop : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hdrop, Finset.sum_insert (by simp)]
      have hL2_0 : PowerSeries.coeff (0 * p) (L_unit ^ 2) = 0 := by
        rw [zero_mul, sq, PowerSeries.coeff_mul]
        simp [L_unit]
      rw [hL2_0, mul_zero, zero_add]
    rw [← mul_assoc, hconv]
    have hsum_k : DivP p k (∑ j ∈ Finset.Icc 1 M,
        PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
          PowerSeries.coeff (j * p) (L_unit ^ 2)) := by
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      -- Evaluate coeff (j * p) (L_unit ^ 2) via miracle_sum_divP
      have hL2_eq : PowerSeries.coeff (j * p) (L_unit ^ 2) =
          ∑ r ∈ (Finset.range (j * p)).filter (fun r => ¬ p ∣ r),
            (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
              (((3 * (-1 : ℤ) ^ (j * p - r) - 1 : ℤ) : ℚ) / ((j * p - r : ℕ) : ℚ)) := by
        rw [sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a L_unit * PowerSeries.coeff b L_unit)]
        rw [Finset.sum_range_succ, Nat.sub_self]
        have h0 : PowerSeries.coeff 0 L_unit = 0 := by simp [L_unit]
        rw [h0, mul_zero, add_zero]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (j * p)) (fun r => ¬ p ∣ r)]
        have hdvd0 : (∑ r ∈ (Finset.range (j * p)).filter (fun r => ¬ ¬ p ∣ r),
            PowerSeries.coeff r L_unit * PowerSeries.coeff (j * p - r) L_unit) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_filter] at hr; push Not at hr
          simp [L_unit, hr.2]
        rw [hdvd0, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hr0 : r ≠ 0 := fun h => hr.2 (h ▸ dvd_zero p)
        have hmr0 : j * p - r ≠ 0 := by omega
        have hmr_nd : ¬ p ∣ (j * p - r) := by
          intro hd
          have h1 : p ∣ (j * p - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact dvd_mul_left p j
          exact hr.2 ((Nat.dvd_add_right hd).mp h1)
        simp only [L_unit, PowerSeries.coeff_mk, hr0, hr.2, hmr0, hmr_nd, or_self, ↓reduceIte]
      set t := padicValNat p j
      have hjp_dvd : p ^ (t + 1) ∣ j * p := by
        rw [pow_succ]; exact Nat.mul_dvd_mul_right pow_padicValNat_dvd p
      have hL2_div : DivP p (t + 1) (PowerSeries.coeff (j * p) (L_unit ^ 2)) := by
        rw [hL2_eq]; exact miracle_sum_divP hp hp5 (by omega) hjp_dvd
      by_cases ht : k - 1 ≤ t
      · obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (M - j)
        rw [hz]
        exact ((DivP.int_zero p hp z).mul hp hL2_div).mono (by omega)
      · have ht_lt : t < k - 1 := by omega
        have hMj_pos : 1 ≤ M - j := by
          by_contra h0
          have hMj : j = M := by omega
          have h1 := le_padicValNat_of_dvd hp (by omega) (hMj ▸ hM_dvd)
          omega
        have hMj_val : padicValNat p (M - j) ≤ t := by
          by_contra hgt
          have h1 : p ^ (t + 1) ∣ M - j :=
            dvd_trans (Nat.pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have h2 : p ^ (t + 1) ∣ M :=
            dvd_trans (Nat.pow_dvd_pow p (by omega)) hM_dvd
          have h3 : p ^ (t + 1) ∣ j := by
            have := Nat.dvd_sub h2 h1
            rwa [Nat.sub_sub_self hj.2] at this
          have h4 := le_padicValNat_of_dvd hp (by omega) h3
          omega
        have hcN_dvd : p ^ (k - 1) ∣ (c * (N : ℤ)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact dvd_mul_of_dvd_right hN_dvd _
        have hg_div : DivP p (k - 1 - t) (PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ)))) :=
          (coeff_powZ_g_divP hp hMj_pos hcN_dvd).mono (by omega)
        exact (hg_div.mul hp hL2_div).mono (by omega)
    exact (hpref.mul hp hsum_k).mono (by omega)
  · -- d >= 3 terms
    have hL_div : ∀ m, DivP p (k + e) (PowerSeries.coeff m L) := by
      intro m
      dsimp only [L, L_unit]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      split_ifs with hm
      · rw [mul_zero]; exact DivP.zero p _ hp
      · push Not at hm
        have hcNp : DivP p (k + e) ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) := by
          have h1 : DivP p e (c : ℚ) := DivP.of_int_natAbs_dvd hp hc_dvd
          have h2 : DivP p k ((N * p : ℕ) : ℚ) := DivP.of_nat_dvd hp hNp_dvd
          have hm' := h2.mul hp h1
          have hrew : ((N * p : ℕ) : ℚ) * (c : ℚ) = ((c * ((N * p : ℕ) : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
          rwa [hrew] at hm'
        have h2m : DivP p 0 (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ)) := DivP.int_zero p hp _
        have hinv : DivP p 0 ((m : ℚ)⁻¹) := DivP.inv_nat hm.2 (Nat.pos_of_ne_zero hm.1)
        rw [div_eq_mul_inv, ← mul_assoc]
        simpa [add_zero] using (hcNp.mul hp h2m).mul hp hinv
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    rw [hexp_q, inv_mul_eq_div]
    have hPLd : DivP p (d * (k + e)) (PowerSeries.coeff (M * p) (P * L ^ d)) := by
      rw [PowerSeries.coeff_mul]
      refine DivP.sum hp _ _ fun x _ => ?_
      have hPx : DivP p 0 (PowerSeries.coeff x.1 P) := by
        simp only [P, PowerSeries.coeff_subst_X_pow hp.ne_zero]
        split_ifs
        · obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (x.1 / p)
          simpa [hz] using DivP.int_zero p hp z
        · exact DivP.zero p 0 hp
      simpa [zero_add] using hPx.mul hp (coeff_pow_divP hp L hL_div d x.2)
    have hfac_le : padicValNat p d.factorial ≤ d / 4 := by
      have hlt : d < p ^ (d + 1) :=
        lt_trans (Nat.lt_succ_self d) (Nat.lt_pow_self hp.one_lt)
      have hlog : Nat.log p d < d + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
      have h1 : padicValNat p d.factorial = ∑ i ∈ Finset.Ico 1 (d + 1), d / p ^ i :=
        padicValNat_factorial hlog
      have hgeom : ∀ m : ℕ, ((p : ℚ) - 1) * (∑ i ∈ Finset.Ico 1 (m + 1), ((p : ℚ) ^ i)⁻¹) =
          1 - ((p : ℚ) ^ m)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, ih, pow_succ]
            have hp_ne : (p : ℚ) ≠ 0 := by positivity
            have hpm_ne : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m hp_ne
            field_simp; ring
      have hq_le : ((p : ℚ) - 1) * (padicValNat p d.factorial : ℚ) ≤ (d : ℚ) := by
        rw [h1, Nat.cast_sum]
        have hsum_le : (∑ i ∈ Finset.Ico 1 (d + 1), ((d / p ^ i : ℕ) : ℚ)) ≤
            (d : ℚ) * ∑ i ∈ Finset.Ico 1 (d + 1), ((p : ℚ) ^ i)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← div_eq_mul_inv]
          simpa [Nat.cast_pow] using (Nat.cast_div_le (α := ℚ) (m := d) (n := p ^ i))
        have hp1_pos : (0 : ℚ) ≤ (p : ℚ) - 1 := by
          have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
          linarith
        calc ((p : ℚ) - 1) * (∑ i ∈ Finset.Ico 1 (d + 1), ((d / p ^ i : ℕ) : ℚ))
            ≤ ((p : ℚ) - 1) * ((d : ℚ) * ∑ i ∈ Finset.Ico 1 (d + 1), ((p : ℚ) ^ i)⁻¹) :=
              mul_le_mul_of_nonneg_left hsum_le hp1_pos
          _ = (d : ℚ) * (((p : ℚ) - 1) * ∑ i ∈ Finset.Ico 1 (d + 1), ((p : ℚ) ^ i)⁻¹) := by ring
          _ = (d : ℚ) * (1 - ((p : ℚ) ^ d)⁻¹) := by rw [hgeom d]
          _ ≤ (d : ℚ) * 1 := by
              have hnn : (0 : ℚ) ≤ ((p : ℚ) ^ d)⁻¹ := by positivity
              have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
              nlinarith
          _ = (d : ℚ) := mul_one _
      have hnat_le : (p - 1) * padicValNat p d.factorial ≤ d := by
        have hq' : (((p - 1) * padicValNat p d.factorial : ℕ) : ℚ) ≤ (d : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          exact hq_le
        exact_mod_cast hq'
      have h4 : 4 ≤ p - 1 := by omega
      have h4_le : padicValNat p d.factorial * 4 ≤ d := by nlinarith
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h4_le
    have hexp : 3 * k + e + d / 4 ≤ d * (k + e) := by
      have hv1 : 1 ≤ k + e := by omega
      have hd3 : 3 ≤ d := hd.1
      by_cases hd3eq : d = 3
      · subst hd3eq; omega
      · have hd4 : 4 ≤ d := by omega
        have hlin : d - 3 ≤ (d - 3) * (k + e) := Nat.le_mul_of_pos_right _ hv1
        have hmul : d * (k + e) = (d - 3) * (k + e) + 3 * (k + e) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hd3]
        omega
    exact DivP.div_nat_of_padic hp (Nat.factorial_ne_zero d) (hPLd.mono hexp) hfac_le

/-! ### Part 4: Formal Lagrange Inversion in PowerSeries ℚ -/

private lemma coeff_deriv_inv_pow_eq_zero (g : PowerSeries ℚ)
    (hg : PowerSeries.constantCoeff g ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.coeff d (PowerSeries.derivative ℚ (PowerSeries.X * g) * (g⁻¹) ^ (d + 1)) = 0 := by
  let S : PowerSeries ℚ := (g⁻¹) ^ d
  have hmul : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg
  have hS_ode : PowerSeries.X * PowerSeries.derivative ℚ S - PowerSeries.C (d : ℚ) * S =
      -PowerSeries.C (d : ℚ) * (PowerSeries.derivative ℚ (PowerSeries.X * g) * (g⁻¹) ^ (d + 1)) := by
    have hdS : PowerSeries.derivative ℚ S =
        -PowerSeries.C (d : ℚ) * (g⁻¹) ^ (d + 1) * PowerSeries.derivative ℚ g := by
      dsimp only [S]
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv']
      have hcast : ((d : ℕ) : PowerSeries ℚ) = PowerSeries.C (d : ℚ) := by simp [map_natCast]
      rw [hcast]
      have hpow : (g⁻¹) ^ (d - 1) * (g⁻¹) ^ 2 = (g⁻¹) ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      calc PowerSeries.C (d : ℚ) * (g⁻¹) ^ (d - 1) * (-(g⁻¹) ^ 2 * PowerSeries.derivative ℚ g)
          = -PowerSeries.C (d : ℚ) * ((g⁻¹) ^ (d - 1) * (g⁻¹) ^ 2) * PowerSeries.derivative ℚ g := by
              ring
        _ = -PowerSeries.C (d : ℚ) * (g⁻¹) ^ (d + 1) * PowerSeries.derivative ℚ g := by rw [hpow]
    have hdf : PowerSeries.derivative ℚ (PowerSeries.X * g) =
        PowerSeries.X * PowerSeries.derivative ℚ g + g := by
      rw [(PowerSeries.derivative ℚ).leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
        mul_one]
    have hgS : g * (g⁻¹) ^ (d + 1) = S := by
      dsimp only [S]; rw [pow_succ', ← mul_assoc, hmul, one_mul]
    rw [hdS, hdf]
    calc PowerSeries.X * (-PowerSeries.C (d : ℚ) * (g⁻¹) ^ (d + 1) * PowerSeries.derivative ℚ g) -
          PowerSeries.C (d : ℚ) * S
        = -PowerSeries.C (d : ℚ) * (PowerSeries.X * PowerSeries.derivative ℚ g * (g⁻¹) ^ (d + 1)) -
            PowerSeries.C (d : ℚ) * (g * (g⁻¹) ^ (d + 1)) := by rw [hgS]; ring
      _ = -PowerSeries.C (d : ℚ) *
            ((PowerSeries.X * PowerSeries.derivative ℚ g + g) * (g⁻¹) ^ (d + 1)) := by ring
  have hLHS0 : PowerSeries.coeff d
      (PowerSeries.X * PowerSeries.derivative ℚ S - PowerSeries.C (d : ℚ) * S) = 0 := by
    rw [map_sub, PowerSeries.coeff_C_mul]
    have hX : PowerSeries.coeff d (PowerSeries.X * PowerSeries.derivative ℚ S) =
        PowerSeries.coeff (d - 1) (PowerSeries.derivative ℚ S) := by
      conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul', if_pos hd]
    have hcast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast Nat.sub_add_cancel hd
    rw [hX, PowerSeries.coeff_derivative, Nat.sub_add_cancel hd, hcast]
    ring
  have hRHS0 := congrArg (PowerSeries.coeff d) hS_ode
  rw [hLHS0, neg_mul, map_neg, PowerSeries.coeff_C_mul] at hRHS0
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have : -((d : ℚ) * PowerSeries.coeff d
      (PowerSeries.derivative ℚ (PowerSeries.X * g) * (g⁻¹) ^ (d + 1))) = 0 := hRHS0.symm
  have hmul0 : (d : ℚ) * PowerSeries.coeff d
      (PowerSeries.derivative ℚ (PowerSeries.X * g) * (g⁻¹) ^ (d + 1)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).resolve_left hd_ne

private lemma lagrange_coeff_eq (g H : PowerSeries ℚ) (hg1 : PowerSeries.constantCoeff g = 1) (m : ℕ) :
    PowerSeries.coeff m H =
      PowerSeries.coeff m (H.subst (PowerSeries.X * g) *
        PowerSeries.derivative ℚ (PowerSeries.X * g) * (g⁻¹) ^ (m + 1)) := by
  let f : PowerSeries ℚ := PowerSeries.X * g
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hg_ne : PowerSeries.constantCoeff g ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hmul : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg_ne
  rw [mul_assoc, mul_comm (H.subst f), coeff_mul_subst_eq_sum _ H f hf0 m]
  rw [Finset.sum_eq_single m]
  · have hm_eq : PowerSeries.coeff m
        (PowerSeries.derivative ℚ f * (g⁻¹) ^ (m + 1) * f ^ m) = 1 := by
      have hrew : PowerSeries.derivative ℚ f * (g⁻¹) ^ (m + 1) * f ^ m =
          PowerSeries.X ^ m * (PowerSeries.derivative ℚ f * g⁻¹) := by
        dsimp only [f]; rw [mul_pow, pow_succ]
        calc PowerSeries.derivative ℚ (PowerSeries.X * g) * ((g⁻¹) ^ m * g⁻¹) *
              (PowerSeries.X ^ m * g ^ m)
            = PowerSeries.X ^ m * (PowerSeries.derivative ℚ (PowerSeries.X * g) * g⁻¹) *
                (g * g⁻¹) ^ m := by rw [mul_pow]; ring
          _ = PowerSeries.X ^ m * (PowerSeries.derivative ℚ (PowerSeries.X * g) * g⁻¹) := by
                rw [hmul, one_pow, mul_one]
      rw [hrew, PowerSeries.coeff_X_pow_mul', if_pos (le_refl m), Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      have hdf0 : PowerSeries.constantCoeff (PowerSeries.derivative ℚ f) = 1 := by
        dsimp only [f]
        rw [(PowerSeries.derivative ℚ).leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
          mul_one, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add, hg1]
      have hginv0 : PowerSeries.constantCoeff g⁻¹ = 1 := by
        have hc := congrArg PowerSeries.constantCoeff hmul
        rw [map_mul, map_one, hg1, one_mul] at hc; exact hc
      rw [hdf0, hginv0, mul_one]
    rw [hm_eq, mul_one]
  · intro k hk hkm
    rw [Finset.mem_range] at hk
    have hlt : k < m := by omega
    have hk_eq : PowerSeries.coeff m
        (PowerSeries.derivative ℚ f * (g⁻¹) ^ (m + 1) * f ^ k) = 0 := by
      have hrew : PowerSeries.derivative ℚ f * (g⁻¹) ^ (m + 1) * f ^ k =
          PowerSeries.X ^ k * (PowerSeries.derivative ℚ f * (g⁻¹) ^ (m - k + 1)) := by
        dsimp only [f]; rw [mul_pow]
        have hsplit : (g⁻¹) ^ (m + 1) = (g⁻¹) ^ k * (g⁻¹) ^ (m - k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        calc PowerSeries.derivative ℚ (PowerSeries.X * g) * ((g⁻¹) ^ k * (g⁻¹) ^ (m - k + 1)) *
              (PowerSeries.X ^ k * g ^ k)
            = PowerSeries.X ^ k * (PowerSeries.derivative ℚ (PowerSeries.X * g) *
                (g⁻¹) ^ (m - k + 1)) * (g * g⁻¹) ^ k := by rw [mul_pow]; ring
          _ = PowerSeries.X ^ k * (PowerSeries.derivative ℚ (PowerSeries.X * g) *
                (g⁻¹) ^ (m - k + 1)) := by rw [hmul, one_pow, mul_one]
      rw [hrew, PowerSeries.coeff_X_pow_mul', if_pos hlt.le]
      exact coeff_deriv_inv_pow_eq_zero g hg_ne (m - k) (by omega)
    rw [hk_eq, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma lagrange_deriv_eq (g H : PowerSeries ℚ) (hg1 : PowerSeries.constantCoeff g = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℚ) * PowerSeries.coeff m H =
      PowerSeries.coeff (m - 1)
        (PowerSeries.derivative ℚ (H.subst (PowerSeries.X * g)) * (g⁻¹) ^ m) := by
  have hf : PowerSeries.HasSubst (PowerSeries.X * g) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h1 := PowerSeries.coeff_derivative H (m - 1)
  have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [Nat.sub_add_cancel hm, hcast] at h1
  rw [mul_comm, ← h1, lagrange_coeff_eq g (PowerSeries.derivative ℚ H) hg1 (m - 1),
    Nat.sub_add_cancel hm, PowerSeries.derivative_subst hf]


/-! ### Part 5: Elementary p = 3 Analysis for g(z) = (1 - z) / (1 + z)^3 -/

private lemma sum_inv_sq_units_p3 {e : ℕ} (he : 1 ≤ e) :
    DivP 3 e ((∑ u ∈ (Finset.range (3 ^ e)).filter (fun u => ¬ 3 ∣ u),
      (((u : ℚ) ^ 2)⁻¹)) + ((3 ^ (e - 1) : ℕ) : ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  induction e with
  | zero => omega
  | succ e ih =>
      cases e with
      | zero =>
          have hset : (Finset.range (3 ^ 1)).filter (fun u => ¬ 3 ∣ u) = ({1, 2} : Finset ℕ) := by
            decide
          rw [hset]
          have hval : (∑ u ∈ ({1, 2} : Finset ℕ), (((u : ℚ) ^ 2)⁻¹)) + ((3 ^ 0 : ℕ) : ℚ) = 9 / 4 := by
            norm_num
          rw [hval]
          exact ⟨3, 4, by decide, by decide, by norm_num⟩
      | succ e' =>
          set m := e' + 1
          have hm1 : 1 ≤ m := by omega
          have hih := ih hm1
          set M := 3 ^ m
          set U := (Finset.range M).filter (fun u => ¬ 3 ∣ u)
          set U' := (Finset.range (3 ^ (m + 1))).filter (fun u => ¬ 3 ∣ u)
          have hM_pos : 0 < M := Nat.pow_pos (by decide : 0 < 3)
          have h3M : 3 ∣ M := dvd_pow_self 3 (by omega : m ≠ 0)
          have hbij : (∑ v ∈ U', (((v : ℚ) ^ 2)⁻¹)) =
              ∑ u ∈ U, ∑ t ∈ Finset.range 3, ((((u + t * M : ℕ) : ℚ) ^ 2)⁻¹) := by
            rw [Finset.sum_comm, ← Finset.sum_product']
            symm
            refine Finset.sum_nbij (fun tu : ℕ × ℕ => tu.2 + tu.1 * M) ?_ ?_ ?_ ?_
            · intro tu htu
              simp only [Finset.mem_product, Finset.mem_range, U, U',
                Finset.mem_filter] at htu ⊢
              refine ⟨?_, ?_⟩
              · have h1 : tu.1 * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
                have h2 : 3 ^ (m + 1) = 3 * M := by rw [pow_succ']
                omega
              · intro hd
                exact htu.2.2 ((Nat.dvd_add_left (dvd_mul_of_dvd_right h3M tu.1)).mp hd)
            · intro x hx y hy heq
              simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, U,
                Finset.mem_filter] at hx hy
              dsimp only at heq
              have hmod := congrArg (· % M) heq
              rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hx.2.1, Nat.mod_eq_of_lt hy.2.1] at hmod
              have hdiv := congrArg (· / M) heq
              rw [Nat.add_mul_div_right _ _ hM_pos, Nat.add_mul_div_right _ _ hM_pos,
                Nat.div_eq_of_lt hx.2.1, Nat.div_eq_of_lt hy.2.1, zero_add, zero_add] at hdiv
              exact Prod.ext hdiv hmod
            · intro v hv
              simp only [Finset.mem_coe, U', Finset.mem_filter, Finset.mem_range] at hv
              refine ⟨(v / M, v % M), ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, U,
                  Finset.mem_filter]
                refine ⟨?_, Nat.mod_lt v hM_pos, ?_⟩
                · have h3eq : 3 ^ (m + 1) = M * 3 := by rw [pow_succ]
                  exact (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
                · intro hd
                  apply hv.2
                  have hdv : v = M * (v / M) + v % M := (Nat.div_add_mod v M).symm
                  rw [hdv]; exact dvd_add (dvd_mul_of_dvd_left h3M _) hd
              · dsimp only; rw [mul_comm, add_comm]; exact Nat.div_add_mod v M
            · intro _ _; rfl
          rw [hbij]
          have hstep : DivP 3 (m + 1)
              ((∑ u ∈ U, ∑ t ∈ Finset.range 3, ((((u + t * M : ℕ) : ℚ) ^ 2)⁻¹)) -
                3 * ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine DivP.sum hp3 U _ fun u hu => ?_
            simp only [U, Finset.mem_filter, Finset.mem_range] at hu
            have hu_pos : 0 < u := by
              rcases Nat.eq_zero_or_pos u with rfl | hpos
              · exact absurd (dvd_zero 3) hu.2
              · exact hpos
            have h3_1 : ¬ 3 ∣ (u + M) := fun hd =>
              hu.2 ((Nat.dvd_add_left h3M).mp hd)
            have h3_2 : ¬ 3 ∣ (u + 2 * M) := fun hd =>
              hu.2 ((Nat.dvd_add_left (dvd_mul_of_dvd_right h3M 2)).mp hd)
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [zero_mul, add_zero, one_mul]
            have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
            have hu1_ne : ((u + M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : u + M ≠ 0)
            have hu2_ne : ((u + 2 * M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : u + 2 * M ≠ 0)
            have hrew : ((((u : ℚ) ^ 2)⁻¹) + (((u + M : ℕ) : ℚ) ^ 2)⁻¹ +
                  (((u + 2 * M : ℕ) : ℚ) ^ 2)⁻¹) - 3 * (((u : ℚ) ^ 2)⁻¹) =
                ((-(3 * (M : ℤ)) * (2 * (u : ℤ) ^ 3) -
                  ((M : ℤ) ^ 2) * (21 * (u : ℤ) ^ 2 + 24 * (u : ℤ) * (M : ℤ) + 8 * (M : ℤ) ^ 2) : ℤ) : ℚ) *
                (((u : ℚ) ^ 2)⁻¹ * (((u + M : ℕ) : ℚ) ^ 2)⁻¹ * (((u + 2 * M : ℕ) : ℚ) ^ 2)⁻¹) := by
              push_cast; field_simp; ring
            rw [hrew]
            have hdvd_num : ((3 : ℤ) ^ (m + 1)) ∣
                (-(3 * (M : ℤ)) * (2 * (u : ℤ) ^ 3) -
                  ((M : ℤ) ^ 2) * (21 * (u : ℤ) ^ 2 + 24 * (u : ℤ) * (M : ℤ) + 8 * (M : ℤ) ^ 2)) := by
              have hd1 : ((3 : ℤ) ^ (m + 1)) ∣ (-(3 * (M : ℤ)) * (2 * (u : ℤ) ^ 3)) := by
                have heq : (3 : ℤ) * (M : ℤ) = (3 : ℤ) ^ (m + 1) := by
                  have hnat : 3 * M = 3 ^ (m + 1) := by simp only [M, pow_succ']
                  exact_mod_cast hnat
                rw [heq]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _
              have hd2 : ((3 : ℤ) ^ (m + 1)) ∣ ((M : ℤ) ^ 2) := by
                have heq : (M : ℤ) ^ 2 = (3 : ℤ) ^ (2 * m) := by
                  simp only [M]; push_cast; rw [← pow_mul, mul_comm]
                rw [heq]; exact pow_dvd_pow 3 (by omega)
              exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
            have hnum : DivP 3 (m + 1) _ := DivP.of_int_dvd hp3 hdvd_num
            have hiu : DivP 3 0 (((u : ℚ) ^ 2)⁻¹) := by
              have h1 := DivP.inv_nat hu.2 hu_pos
              simpa [sq, mul_inv] using h1.mul hp3 h1
            have hi1 : DivP 3 0 ((((u + M : ℕ) : ℚ) ^ 2)⁻¹) := by
              have h1 := DivP.inv_nat h3_1 (by omega)
              simpa [sq, mul_inv] using h1.mul hp3 h1
            have hi2 : DivP 3 0 ((((u + 2 * M : ℕ) : ℚ) ^ 2)⁻¹) := by
              have h1 := DivP.inv_nat h3_2 (by omega)
              simpa [sq, mul_inv] using h1.mul hp3 h1
            have hden : DivP 3 0 (((u : ℚ) ^ 2)⁻¹ * (((u + M : ℕ) : ℚ) ^ 2)⁻¹ *
                (((u + 2 * M : ℕ) : ℚ) ^ 2)⁻¹) := by
              simpa [add_zero] using (hiu.mul hp3 hi1).mul hp3 hi2
            simpa [add_zero] using hnum.mul hp3 hden
          have hih3 : DivP 3 (m + 1)
              (3 * ((∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) + ((3 ^ (m - 1) : ℕ) : ℚ))) := by
            have h3 : DivP 3 1 (3 : ℚ) := by
              simpa using DivP.of_nat_dvd (p := 3) (k := 1) hp3 (dvd_refl 3)
            have hprod := h3.mul hp3 hih
            exact hprod.mono (by omega)
          have hcomb := hstep.add hp3 hih3
          have heq_goal : ((∑ u ∈ U, ∑ t ∈ Finset.range 3, ((((u + t * M : ℕ) : ℚ) ^ 2)⁻¹)) -
                3 * ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) +
              3 * ((∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) + ((3 ^ (m - 1) : ℕ) : ℚ)) =
              (∑ u ∈ U, ∑ t ∈ Finset.range 3, ((((u + t * M : ℕ) : ℚ) ^ 2)⁻¹)) +
                ((3 ^ (m + 1 - 1) : ℕ) : ℚ) := by
            have hpow3 : (3 : ℚ) * ((3 ^ (m - 1) : ℕ) : ℚ) = ((3 ^ (m + 1 - 1) : ℕ) : ℚ) := by
              have hnat : 3 * 3 ^ (m - 1) = 3 ^ (m + 1 - 1) := by
                rw [← pow_succ', show m - 1 + 1 = m + 1 - 1 by omega]
              exact_mod_cast hnat
            linarith
          rwa [heq_goal] at hcomb

private lemma sum_inv_sq_block_p3 {e q : ℕ} (he : 1 ≤ e) :
    DivP 3 e ((∑ r ∈ (Finset.range (q * 3 ^ e)).filter (fun r => ¬ 3 ∣ r),
      (((r : ℚ) ^ 2)⁻¹)) + ((q * 3 ^ (e - 1) : ℕ) : ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  set M := 3 ^ e
  have hM_pos : 0 < M := Nat.pow_pos (by decide : 0 < 3)
  have h3M : 3 ∣ M := dvd_pow_self 3 (by omega : e ≠ 0)
  set U := (Finset.range M).filter (fun u => ¬ 3 ∣ u)
  have hsplit : (∑ r ∈ (Finset.range (q * M)).filter (fun r => ¬ 3 ∣ r), (((r : ℚ) ^ 2)⁻¹)) =
      ∑ b ∈ Finset.range q, ∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun bu : ℕ × ℕ => bu.1 * M + bu.2) ?_ ?_ ?_ ?_
    · intro bu hbu
      simp only [Finset.mem_product, Finset.mem_range, U,
        Finset.mem_filter] at hbu ⊢
      refine ⟨?_, ?_⟩
      · have h1 : (bu.1 + 1) * M ≤ q * M := Nat.mul_le_mul_right M hbu.1
        rw [add_mul, one_mul] at h1
        omega
      · intro hd
        exact hbu.2.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h3M bu.1)).mp hd)
    · intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, U,
        Finset.mem_filter] at hx hy
      dsimp only at heq
      have hmod := congrArg (· % M) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hx.2.1, Nat.mod_eq_of_lt hy.2.1] at hmod
      have hdiv := congrArg (· / M) heq
      rw [mul_comm x.1 M, mul_comm y.1 M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
        Nat.div_eq_of_lt hx.2.1, Nat.div_eq_of_lt hy.2.1, add_zero, add_zero] at hdiv
      exact Prod.ext hdiv hmod
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r / M, r % M), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, U, Finset.mem_filter]
        refine ⟨(Nat.div_lt_iff_lt_mul hM_pos).mpr hr.1,
          Nat.mod_lt r hM_pos, ?_⟩
        intro hd
        apply hr.2
        have hdv : r = M * (r / M) + r % M := (Nat.div_add_mod r M).symm
        rw [hdv]; exact dvd_add (dvd_mul_of_dvd_left h3M _) hd
      · dsimp only; rw [mul_comm]; exact Nat.div_add_mod r M
    · intro _ _; rfl
  rw [hsplit]
  have hsum_q : ((q * 3 ^ (e - 1) : ℕ) : ℚ) = ∑ _b ∈ Finset.range q, ((3 ^ (e - 1) : ℕ) : ℚ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  rw [hsum_q, ← Finset.sum_add_distrib]
  refine DivP.sum hp3 (Finset.range q) _ fun b _ => ?_
  have hbase := sum_inv_sq_units_p3 he
  have hshift : DivP 3 e ((∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹)) -
      ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_sub_distrib]
    refine DivP.sum hp3 U _ fun u hu => ?_
    simp only [U, Finset.mem_filter, Finset.mem_range] at hu
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · exact absurd (dvd_zero 3) hu.2
      · exact hpos
    have hbu_nd : ¬ 3 ∣ (b * M + u) := fun hd =>
      hu.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h3M b)).mp hd)
    have hbu_pos : 0 < b * M + u := by omega
    have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hbu_ne : ((b * M + u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hbu_pos.ne'
    have hrew : ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) - (((u : ℚ) ^ 2)⁻¹) =
        (((u : ℤ) ^ 2 - ((b * M + u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) *
          ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) * (((u : ℚ) ^ 2)⁻¹) := by
      push_cast; field_simp
    rw [hrew]
    have hdvd : ((3 : ℤ) ^ e) ∣ ((u : ℤ) ^ 2 - ((b * M + u : ℕ) : ℤ) ^ 2) := by
      refine ⟨-((b : ℤ) * (2 * (u : ℤ) + (b : ℤ) * (M : ℤ))), ?_⟩
      simp only [M]; push_cast; ring
    have h1 : DivP 3 e _ := DivP.of_int_dvd hp3 hdvd
    have h2 : DivP 3 0 ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹) := by
      have hi := DivP.inv_nat hbu_nd hbu_pos
      simpa [sq, mul_inv] using hi.mul hp3 hi
    have h3 : DivP 3 0 (((u : ℚ) ^ 2)⁻¹) := by
      have hi := DivP.inv_nat hu.2 hu_pos
      simpa [sq, mul_inv] using hi.mul hp3 hi
    simpa [add_zero] using (h1.mul hp3 h2).mul hp3 h3
  have hsum := hshift.add hp3 hbase
  have heq_b : ((∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹)) - ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) +
      ((∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) + ((3 ^ (e - 1) : ℕ) : ℚ)) =
      (∑ u ∈ U, ((((b * M + u : ℕ) : ℚ) ^ 2)⁻¹)) + ((3 ^ (e - 1) : ℕ) : ℚ) := by ring
  rwa [heq_b] at hsum

private lemma sum_inv_mul_p3 {j : ℕ} (_hj : 1 ≤ j) :
    DivP 3 (padicValNat 3 j + 1)
      ((∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
        ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  set e := padicValNat 3 j + 1
  set m := 3 * j
  have he : 1 ≤ e := by omega
  have hje : 3 ^ (e - 1) ∣ j := by
    have : e - 1 = padicValNat 3 j := by omega
    rw [this]; exact pow_padicValNat_dvd
  rcases hje with ⟨q, hq⟩
  have hm_eq : m = q * 3 ^ e := by
    calc m = 3 * (3 ^ (e - 1) * q) := by rw [← hq]
      _ = q * (3 ^ (e - 1) * 3) := by ring
      _ = q * 3 ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
  have hqj : q * 3 ^ (e - 1) = j := by
    rw [hq, mul_comm]
  have hm_dvd : 3 ^ e ∣ m := ⟨q, by rw [hm_eq, mul_comm]⟩
  have h3m : 3 ∣ m := dvd_mul_right 3 j
  set S := (Finset.range m).filter (fun r => ¬ 3 ∣ r)
  have hsym : (∑ r ∈ S, ((((m - r : ℕ) : ℚ) ^ 2)⁻¹)) = ∑ r ∈ S, (((r : ℚ) ^ 2)⁻¹) := by
    refine Finset.sum_nbij (fun r => m - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact absurd (dvd_zero 3) hr.2
        · exact hpos
      refine ⟨by omega, fun hd => hr.2 ?_⟩
      have h1 : 3 ∣ (m - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact h3m
      exact (Nat.dvd_add_right hd).mp h1
    · intro a ha b hb heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at heq; omega
    · intro r hr
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact absurd (dvd_zero 3) hr.2
        · exact hpos
      refine ⟨m - r, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun hd => hr.2 ?_⟩
      have h1 : 3 ∣ (m - r) + r := by rw [Nat.sub_add_cancel hr.1.le]; exact h3m
      exact (Nat.dvd_add_right hd).mp h1
    · intro _ _; rfl
  have hid : (∑ r ∈ S, (2 * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ +
      (((r : ℚ) ^ 2)⁻¹) + ((((m - r : ℕ) : ℚ) ^ 2)⁻¹))) =
      ∑ r ∈ S, ((m : ℚ) ^ 2 * (((r : ℚ) ^ 2)⁻¹ * ((((m - r : ℕ) : ℚ) ^ 2)⁻¹))) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact absurd (dvd_zero 3) hr.2
      · exact hpos
    have hmr0 : 0 < m - r := by omega
    have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hmr_ne : ((m - r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hmr0.ne'
    have hadd : (r : ℚ) + ((m - r : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hr.1.le
    rw [← hadd]; field_simp; ring
  have hRHS_div : DivP 3 e (∑ r ∈ S, ((m : ℚ) ^ 2 * (((r : ℚ) ^ 2)⁻¹ * ((((m - r : ℕ) : ℚ) ^ 2)⁻¹)))) := by
    refine DivP.sum hp3 S _ fun r hr => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact absurd (dvd_zero 3) hr.2
      · exact hpos
    have hmr0 : 0 < m - r := by omega
    have hmr_nd : ¬ 3 ∣ (m - r) := fun hd => hr.2 ((Nat.dvd_add_right hd).mp (by
      rw [Nat.sub_add_cancel hr.1.le]; exact h3m))
    have hm2 : DivP 3 (2 * e) ((m : ℚ) ^ 2) := by
      have hm1 : DivP 3 e (m : ℚ) := DivP.of_nat_dvd hp3 hm_dvd
      have h := hm1.mul hp3 hm1
      rw [← sq] at h
      exact h.mono (by omega)
    have hr2 : DivP 3 0 (((r : ℚ) ^ 2)⁻¹) := by
      have h1 := DivP.inv_nat hr.2 hr0
      simpa [sq, mul_inv] using h1.mul hp3 h1
    have hmr2 : DivP 3 0 ((((m - r : ℕ) : ℚ) ^ 2)⁻¹) := by
      have h1 := DivP.inv_nat hmr_nd hmr0
      simpa [sq, mul_inv] using h1.mul hp3 h1
    have hprod := (hm2.mul hp3 (hr2.mul hp3 hmr2))
    exact hprod.mono (by omega)
  have hsq_div : DivP 3 e ((∑ r ∈ S, (((r : ℚ) ^ 2)⁻¹)) + (j : ℚ)) := by
    have h := sum_inv_sq_block_p3 (e := e) (q := q) he
    rwa [← hm_eq, hqj] at h
  have h2S : DivP 3 e (2 * ((∑ r ∈ S, ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ))) := by
    have h2eq : 2 * ((∑ r ∈ S, ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) =
        (∑ r ∈ S, ((m : ℚ) ^ 2 * (((r : ℚ) ^ 2)⁻¹ * ((((m - r : ℕ) : ℚ) ^ 2)⁻¹)))) -
          2 * ((∑ r ∈ S, (((r : ℚ) ^ 2)⁻¹)) + (j : ℚ)) := by
      rw [← hid, Finset.sum_add_distrib, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]; ring
    rw [h2eq]
    have h2sq : DivP 3 e (2 * ((∑ r ∈ S, (((r : ℚ) ^ 2)⁻¹)) + (j : ℚ))) := by
      simpa [zero_add] using (DivP.nat_zero 3 hp3 2).mul hp3 hsq_div
    exact hRHS_div.sub hp3 h2sq
  have h12 : DivP 3 0 ((2 : ℚ)⁻¹) := DivP.inv_nat (by decide : ¬ 3 ∣ 2) (by decide)
  have hfin := h12.mul hp3 h2S
  have heq : (2 : ℚ)⁻¹ * (2 * ((∑ r ∈ S, ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ))) =
      (∑ r ∈ S, ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ) := by ring
  rw [zero_add, heq] at hfin
  exact hfin

private lemma sum_alt_inv_mul_p3 {j : ℕ} (hj : 1 ≤ j) :
    DivP 3 (padicValNat 3 j + 1)
      (∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
        (-1 : ℚ) ^ r * ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  set e := padicValNat 3 j + 1
  set m := 3 * j
  have h3m : 3 ∣ m := dvd_mul_right 3 j
  rcases Nat.even_or_odd j with ⟨j', hj'⟩ | ⟨j', hj'⟩
  · -- Even j = 2 * j'
    have hj'_pos : 1 ≤ j' := by omega
    have hj_eq : j = 2 * j' := by omega
    have hm_eq : m = 2 * (3 * j') := by omega
    have hval_eq : padicValNat 3 j = padicValNat 3 j' := by
      rw [hj_eq, padicValNat.mul (by decide : 2 ≠ 0) (by omega : j' ≠ 0),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
    set m' := 3 * j'
    set S := (Finset.range (2 * m')).filter (fun r => ¬ 3 ∣ r)
    set S_even := S.filter (fun r => Even r)
    set S_odd := S.filter (fun r => ¬ Even r)
    have hsplit : (∑ r ∈ S, (-1 : ℚ) ^ r * ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) =
        (∑ r ∈ S_even, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) -
        (∑ r ∈ S_odd, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun r => Even r), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter] at hr
        rw [Even.neg_one_pow hr.2, one_mul]
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter] at hr
        rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hr.2), neg_one_mul]
    have hcomb : (∑ r ∈ S_even, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) -
        (∑ r ∈ S_odd, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) =
        2 * (∑ r ∈ S_even, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) -
        (∑ r ∈ S, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) := by
      have htot := Finset.sum_filter_add_sum_filter_not S (fun r => Even r)
        (f := fun r => ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹)
      linarith
    have heven_bij : (∑ r ∈ S_even, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) =
        (1 / 4 : ℚ) * (∑ u ∈ (Finset.range m').filter (fun u => ¬ 3 ∣ u),
          ((u : ℚ) * ((m' - u : ℕ) : ℚ))⁻¹) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun u => 2 * u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [S_even, S, Finset.mem_filter, Finset.mem_range] at hu ⊢
        refine ⟨⟨by omega, fun hd => ?_⟩, ⟨u, by omega⟩⟩
        rcases hp3.dvd_mul.mp hd with h2 | hu'
        · exact absurd h2 (by decide)
        · exact hu.2 hu'
      · intro a _ b _ heq; dsimp only at heq; omega
      · intro r hr
        simp only [Finset.mem_coe, S_even, S, Finset.mem_filter, Finset.mem_range] at hr
        rcases hr.2 with ⟨u, hu⟩
        refine ⟨u, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, fun hd => hr.1.2 (by rw [hu]; exact dvd_add hd hd)⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have hsub : 2 * m' - 2 * u = 2 * (m' - u) := by omega
        rw [hsub]; push_cast; ring
    have hrew : (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
        (1 / 2 : ℚ) * ((∑ u ∈ (Finset.range (3 * j')).filter (fun u => ¬ 3 ∣ u),
            ((u : ℚ) * ((3 * j' - u : ℕ) : ℚ))⁻¹) - (j' : ℚ)) -
        ((∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
            ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) -
        (3 / 2 : ℚ) * (j' : ℚ) := by
      have h1 : (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
          (1 / 2 : ℚ) * (∑ u ∈ (Finset.range (3 * j')).filter (fun u => ¬ 3 ∣ u),
            ((u : ℚ) * ((3 * j' - u : ℕ) : ℚ))⁻¹) -
          (∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
            ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) := by
        have hS : S = (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r) := by
          simp only [S, m', hj_eq]; congr 2; ring
        have hm2 : m = 2 * m' := hm_eq
        have hsub_eq : ∀ r, 2 * m' - r = 3 * j - r := fun r => by rw [← hm2]
        calc (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
                (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹)
            = ∑ r ∈ S, (-1 : ℚ) ^ r * ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹ := by
                simp only [S, hm2]
          _ = 2 * (∑ r ∈ S_even, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) -
                (∑ r ∈ S, ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) := by rw [hsplit, hcomb]
          _ = (1 / 2 : ℚ) * (∑ u ∈ (Finset.range (3 * j')).filter (fun u => ¬ 3 ∣ u),
                  ((u : ℚ) * ((3 * j' - u : ℕ) : ℚ))⁻¹) -
                (∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
                  ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) := by
                rw [heven_bij, hS]
                have hsum_eq : (∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
                    ((r : ℚ) * ((2 * m' - r : ℕ) : ℚ))⁻¹) =
                    ∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
                    ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹ := by
                  refine Finset.sum_congr rfl fun r _ => by rw [hsub_eq r]
                rw [hsum_eq]; ring
      rw [h1, hj_eq]; push_cast; ring
    rw [hrew]
    have h12 : DivP 3 0 (1 / 2 : ℚ) := by
      simpa [one_div] using DivP.inv_nat (by decide : ¬ 3 ∣ 2) (by decide)
    have hA : DivP 3 e ((1 / 2 : ℚ) * ((∑ u ∈ (Finset.range (3 * j')).filter (fun u => ¬ 3 ∣ u),
        ((u : ℚ) * ((3 * j' - u : ℕ) : ℚ))⁻¹) - (j' : ℚ))) := by
      have h := sum_inv_mul_p3 hj'_pos
      rw [← hval_eq] at h
      simpa [zero_add] using h12.mul hp3 h
    have hB : DivP 3 e ((∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
        ((r : ℚ) * ((3 * j - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) := sum_inv_mul_p3 hj
    have hC : DivP 3 e ((3 / 2 : ℚ) * (j' : ℚ)) := by
      have h3 : DivP 3 1 (3 : ℚ) := by
        simpa using DivP.of_nat_dvd (p := 3) (k := 1) hp3 (dvd_refl 3)
      have hj'_div : DivP 3 (padicValNat 3 j') (j' : ℚ) := DivP.of_nat_dvd hp3 pow_padicValNat_dvd
      have h32 : DivP 3 1 (3 / 2 : ℚ) := by
        have := h3.mul hp3 h12
        simpa [div_eq_mul_inv, add_zero] using this
      have hprod := h32.mul hp3 hj'_div
      rw [← hval_eq] at hprod
      exact hprod.mono (by omega)
    exact (hA.sub hp3 hB).sub hp3 hC
  · -- Odd j => Odd m => sum = 0 by r <-> m - r
    set S := (Finset.range m).filter (fun r => ¬ 3 ∣ r)
    have hneg : (∑ r ∈ S, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) =
        -(∑ r ∈ S, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun r => m - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_range] at hr ⊢
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · exact absurd (dvd_zero 3) hr.2
          · exact hpos
        refine ⟨by omega, fun hd => hr.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel hr.1.le]; exact h3m)
      · intro a ha b hb heq
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
        dsimp only at heq; omega
      · intro r hr
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · exact absurd (dvd_zero 3) hr.2
          · exact hpos
        refine ⟨m - r, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun hd => hr.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel hr.1.le]; exact h3m)
      · intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_range] at hr
        have hsub : m - (m - r) = r := by omega
        have hm_odd : Odd m := ⟨3 * j' + 1, by omega⟩
        have hpow : (-1 : ℚ) ^ (m - r) = -((-1 : ℚ) ^ r) := by
          have h1 : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r) = -1 := by
            rw [← pow_add, Nat.add_sub_of_le hr.1.le, Odd.neg_one_pow hm_odd]
          have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
          calc (-1 : ℚ) ^ (m - r) = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * (-1 : ℚ) ^ (m - r) := by
                  rw [hsq, one_mul]
            _ = (-1 : ℚ) ^ r * ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r)) := by ring
            _ = -((-1 : ℚ) ^ r) := by rw [h1]; ring
        rw [hsub, hpow]; ring
    have hzero : (∑ r ∈ S, (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) = 0 := by linarith
    rw [hzero]; exact DivP.zero 3 e hp3

private lemma miracle_sum_p3 {j : ℕ} (hj : 1 ≤ j) :
    DivP 3 (padicValNat 3 j + 1)
      ((∑ r ∈ (Finset.range (3 * j)).filter (fun r => ¬ 3 ∣ r),
        (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
          (((3 * (-1 : ℤ) ^ (3 * j - r) - 1 : ℤ) : ℚ) / ((3 * j - r : ℕ) : ℚ))) - (j : ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  set e := padicValNat 3 j + 1
  set m := 3 * j
  have hrew : (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
        (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
          (((3 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) - (j : ℚ) =
      ((∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) +
      (9 * (-1 : ℚ) ^ m) *
        (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) -
      (3 * (1 + (-1 : ℚ) ^ m)) *
        (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
          (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    have h1 : (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
          (((3 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
            (((3 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) =
        ((1 + 9 * (-1 : ℚ) ^ m)) *
          (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) -
        (3 * (1 + (-1 : ℚ) ^ m)) *
          (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
            (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hpow1 : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r) = (-1 : ℚ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hr.1.le]
      have hpow2 : (-1 : ℚ) ^ (m - r) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ r := by
        have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℚ) ^ (m - r) = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * (-1 : ℚ) ^ (m - r) := by
                rw [hsq, one_mul]
          _ = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (m - r)) * (-1 : ℚ) ^ r := by ring
          _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ r := by rw [hpow1]
      have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
      push_cast
      rw [hpow2, div_mul_div_comm, div_eq_mul_inv]
      linear_combination 9 * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ * (-1 : ℚ) ^ m * hsq
    rw [h1]; ring
  rw [hrew]
  have hA := sum_inv_mul_p3 hj
  have hS_div : DivP 3 (padicValNat 3 j)
      (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    have hj_div : DivP 3 (padicValNat 3 j) (j : ℚ) := DivP.of_nat_dvd hp3 pow_padicValNat_dvd
    have hsum := (hA.mono (by omega : padicValNat 3 j ≤ e)).add hp3 hj_div
    have heq : ((∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
        ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) - (j : ℚ)) + (j : ℚ) =
        ∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ := by ring
    rwa [heq] at hsum
  have h9 : DivP 3 2 (9 * (-1 : ℚ) ^ m) := by
    have hd : ((3 : ℤ) ^ 2) ∣ (9 * (-1 : ℤ) ^ m) := dvd_mul_right 9 _
    simpa using DivP.of_int_dvd hp3 hd
  have hB : DivP 3 e ((9 * (-1 : ℚ) ^ m) *
      (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹)) :=
    (h9.mul hp3 hS_div).mono (by omega)
  have hC : DivP 3 e ((3 * (1 + (-1 : ℚ) ^ m)) *
      (∑ r ∈ (Finset.range m).filter (fun r => ¬ 3 ∣ r),
        (-1 : ℚ) ^ r * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹)) := by
    have hc : DivP 3 0 (3 * (1 + (-1 : ℚ) ^ m)) := by
      simpa using DivP.int_zero 3 hp3 (3 * (1 + (-1 : ℤ) ^ m))
    simpa [zero_add] using hc.mul hp3 (sum_alt_inv_mul_p3 hj)
  exact (hA.add hp3 hB).sub hp3 hC

private lemma L_unit_cube_mod3 {j : ℕ} (hj : 1 ≤ j) :
    let L3 : PowerSeries ℚ := PowerSeries.mk fun m =>
      if m = 0 ∨ 3 ∣ m then 0 else ((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)
    DivP 3 1 (PowerSeries.coeff (3 * j) (L3 ^ 3) + (j : ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  intro L3
  let v : PowerSeries ℚ := PowerSeries.mk fun m =>
    if 3 ∣ m then 0 else if m % 3 = 1 then -1 else 1
  have hL3_0 : ∀ m, DivP 3 0 (PowerSeries.coeff m L3) := by
    intro m
    simp only [L3, PowerSeries.coeff_mk]
    split_ifs with hm
    · exact DivP.zero 3 0 hp3
    · push Not at hm
      have hnum : DivP 3 0 (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ)) := DivP.int_zero 3 hp3 _
      have hinv : DivP 3 0 ((m : ℚ)⁻¹) := DivP.inv_nat hm.2 (Nat.pos_of_ne_zero hm.1)
      rw [div_eq_mul_inv]
      simpa using hnum.mul hp3 hinv
  have hv_0 : ∀ m, DivP 3 0 (PowerSeries.coeff m v) := by
    intro m
    simp only [v, PowerSeries.coeff_mk]
    split_ifs
    · exact DivP.zero 3 0 hp3
    · simpa using DivP.int_zero 3 hp3 (-1)
    · simpa using DivP.int_zero 3 hp3 1
  have hdiff_1 : ∀ m, DivP 3 1 (PowerSeries.coeff m (L3 - v)) := by
    intro m
    rw [map_sub]
    simp only [L3, v, PowerSeries.coeff_mk]
    by_cases h3m : 3 ∣ m
    · rw [if_pos (Or.inr h3m), if_pos h3m, sub_self]; exact DivP.zero 3 1 hp3
    · have hm0 : m ≠ 0 := fun h => h3m (h ▸ dvd_zero 3)
      rw [if_neg (by push Not; exact ⟨hm0, h3m⟩), if_neg h3m]
      have hinv : DivP 3 0 ((m : ℚ)⁻¹) := DivP.inv_nat h3m (Nat.pos_of_ne_zero hm0)
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
      by_cases hm1 : m % 3 = 1
      · rw [if_pos hm1]
        have hrew : (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)) - (-1) =
            ((3 * (-1 : ℤ) ^ m + ((m : ℤ) - 1) : ℤ) : ℚ) * (m : ℚ)⁻¹ := by
          push_cast; field_simp; ring
        rw [hrew]
        have hdvd : ((3 : ℤ) ^ 1) ∣ (3 * (-1 : ℤ) ^ m + ((m : ℤ) - 1)) := by
          rw [pow_one]
          exact dvd_add (dvd_mul_right 3 _) (by omega)
        simpa [add_zero] using (DivP.of_int_dvd hp3 hdvd).mul hp3 hinv
      · rw [if_neg hm1]
        have hm2 : m % 3 = 2 := by omega
        have hrew : (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)) - 1 =
            ((3 * (-1 : ℤ) ^ m - ((m : ℤ) + 1) : ℤ) : ℚ) * (m : ℚ)⁻¹ := by
          push_cast; field_simp; ring
        rw [hrew]
        have hdvd : ((3 : ℤ) ^ 1) ∣ (3 * (-1 : ℤ) ^ m - ((m : ℤ) + 1)) := by
          rw [pow_one]
          exact dvd_sub (dvd_mul_right 3 _) (by omega)
        simpa [add_zero] using (DivP.of_int_dvd hp3 hdvd).mul hp3 hinv
  have hmul_div0 : ∀ (F G : PowerSeries ℚ), (∀ m, DivP 3 0 (PowerSeries.coeff m F)) →
      (∀ m, DivP 3 0 (PowerSeries.coeff m G)) → ∀ m, DivP 3 0 (PowerSeries.coeff m (F * G)) := by
    intro F G hF hG m
    rw [PowerSeries.coeff_mul]
    refine DivP.sum hp3 _ _ fun x _ => ?_
    simpa using (hF x.1).mul hp3 (hG x.2)
  have hcube_diff : DivP 3 1 (PowerSeries.coeff (3 * j) (L3 ^ 3) - PowerSeries.coeff (3 * j) (v ^ 3)) := by
    rw [← map_sub, show L3 ^ 3 - v ^ 3 = (L3 - v) * (L3 ^ 2 + L3 * v + v ^ 2) by ring,
      PowerSeries.coeff_mul]
    have hQ : ∀ m, DivP 3 0 (PowerSeries.coeff m (L3 ^ 2 + L3 * v + v ^ 2)) := by
      intro m
      rw [map_add, map_add, sq, sq]
      exact ((hmul_div0 L3 L3 hL3_0 hL3_0 m).add hp3 (hmul_div0 L3 v hL3_0 hv_0 m)).add hp3
        (hmul_div0 v v hv_0 hv_0 m)
    refine DivP.sum hp3 _ _ fun x _ => ?_
    simpa [add_zero] using (hdiff_1 x.1).mul hp3 (hQ x.2)
  -- Express v = -X * (1 - X) * (1 - X^3)^(-1)
  have hv_eq : (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) * v =
      -PowerSeries.X * (1 - PowerSeries.X) := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    have hRHS_eq : (-PowerSeries.X * (1 - PowerSeries.X) : PowerSeries ℚ) =
        -PowerSeries.X + PowerSeries.X ^ 2 := by ring
    rw [hRHS_eq, map_add, map_neg, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    match k with
    | 0 => simp [v]
    | 1 => simp [v]
    | 2 => simp [v]
    | k + 3 =>
        rw [if_pos (by omega), show k + 3 - 3 = k by omega, if_neg (by omega), if_neg (by omega),
          neg_zero, add_zero]
        simp only [v, PowerSeries.coeff_mk]
        have hd3 : (3 ∣ k + 3) ↔ (3 ∣ k) := by omega
        have hm3 : (k + 3) % 3 = k % 3 := by omega
        simp [hd3, hm3]
  have hu3_inv : (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) * (1 - PowerSeries.X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hv_rat : v = -PowerSeries.X * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)⁻¹ := by
    calc v = ((1 - PowerSeries.X ^ 3)⁻¹ * (1 - PowerSeries.X ^ 3)) * v := by
            rw [mul_comm (1 - PowerSeries.X ^ 3)⁻¹, hu3_inv, one_mul]
      _ = (1 - PowerSeries.X ^ 3)⁻¹ * ((1 - PowerSeries.X ^ 3) * v) := by ring
      _ = -PowerSeries.X * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)⁻¹ := by
            rw [hv_eq]; ring
  have hv3_decomp : v ^ 3 =
      -PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 2 +
      PowerSeries.C (3 : ℚ) * (PowerSeries.X ^ 4 * (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3) := by
    rw [hv_rat]
    have h3c : (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) := (map_ofNat PowerSeries.C 3).symm
    have hcube : (1 - PowerSeries.X : PowerSeries ℚ) ^ 3 =
        (1 - PowerSeries.X ^ 3) - 3 * PowerSeries.X * (1 - PowerSeries.X) := by ring
    calc (-PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X ^ 3)⁻¹) ^ 3
        = -PowerSeries.X ^ 3 * (1 - PowerSeries.X) ^ 3 * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3 := by ring
      _ = -PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 3) - 3 * PowerSeries.X * (1 - PowerSeries.X)) *
            ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3 := by rw [hcube]
      _ = -PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) *
            ((1 - PowerSeries.X ^ 3)⁻¹) ^ 2 +
          3 * (PowerSeries.X ^ 4 * (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3) := by ring
      _ = -PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 2 +
          PowerSeries.C (3 : ℚ) * (PowerSeries.X ^ 4 * (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3) := by
            rw [hu3_inv, mul_one, ← h3c]
  have hinv3_sq : ((1 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹) ^ 2 =
      PowerSeries.mk fun k => if 3 ∣ k then ((k / 3 + 1 : ℕ) : ℚ) else 0 := by
    set S : PowerSeries ℚ := PowerSeries.mk fun k => if 3 ∣ k then ((k / 3 + 1 : ℕ) : ℚ) else 0
    have hmul : (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) ^ 2 * S = 1 := by
      have hexp : (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) ^ 2 =
          1 - PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.X ^ 6 := by
        rw [map_ofNat]; ring
      ext k
      rw [hexp, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
      match k with
      | 0 => simp [S]
      | 1 => simp [S]
      | 2 => simp [S]
      | 3 => simp [S]; norm_num
      | 4 => simp [S]
      | 5 => simp [S]
      | k + 6 =>
          rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
            show k + 6 - 3 = k + 3 by omega, show k + 6 - 6 = k by omega]
          simp only [S, PowerSeries.coeff_mk]
          by_cases h3k : 3 ∣ k
          · have h1 : 3 ∣ k + 6 := by omega
            have h2 : 3 ∣ k + 3 := by omega
            rw [if_pos h1, if_pos h2, if_pos h3k]
            rcases h3k with ⟨t, rfl⟩
            have ha : (3 * t + 6) / 3 = t + 2 := by omega
            have hb : (3 * t + 3) / 3 = t + 1 := by omega
            have hc : (3 * t) / 3 = t := by omega
            rw [ha, hb, hc]; push_cast; ring
          · have h1 : ¬ 3 ∣ k + 6 := by omega
            have h2 : ¬ 3 ∣ k + 3 := by omega
            rw [if_neg h1, if_neg h2, if_neg h3k]; ring
    calc ((1 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹) ^ 2
        = ((1 - PowerSeries.X ^ 3)⁻¹) ^ 2 * ((1 - PowerSeries.X ^ 3) ^ 2 * S) := by rw [hmul, mul_one]
      _ = ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) ^ 2 * S := by rw [mul_pow]; ring
      _ = S := by rw [hu3_inv, one_pow, one_mul]
  have hv3_main : PowerSeries.coeff (3 * j) (-PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 2) =
      -(j : ℚ) := by
    rw [neg_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_pos (by omega : 3 ≤ 3 * j),
      hinv3_sq, PowerSeries.coeff_mk, if_pos (by omega : 3 ∣ 3 * j - 3)]
    have hdiv : (3 * j - 3) / 3 + 1 = j := by omega
    rw [hdiv]
  have hv3_rem_int : ∃ z : ℤ, PowerSeries.coeff (3 * j)
      (PowerSeries.X ^ 4 * (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3) = (z : ℚ) := by
    let u3_int : PowerSeries ℤ := (1 - PowerSeries.X ^ 3 : PowerSeries ℤ).invOfUnit 1
    have hu3_map : PowerSeries.map (Int.castRingHom ℚ) u3_int = (1 - PowerSeries.X ^ 3)⁻¹ := by
      have hm_int : (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) * u3_int = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (by simp)
      have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
      rw [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] at hm_q
      calc PowerSeries.map (Int.castRingHom ℚ) u3_int
          = ((1 - PowerSeries.X ^ 3)⁻¹ * (1 - PowerSeries.X ^ 3)) *
              PowerSeries.map (Int.castRingHom ℚ) u3_int := by
                rw [mul_comm (1 - PowerSeries.X ^ 3)⁻¹, hu3_inv, one_mul]
        _ = (1 - PowerSeries.X ^ 3)⁻¹ *
              ((1 - PowerSeries.X ^ 3) * PowerSeries.map (Int.castRingHom ℚ) u3_int) := by ring
        _ = (1 - PowerSeries.X ^ 3)⁻¹ := by rw [hm_q, mul_one]
    let R_int : PowerSeries ℤ := PowerSeries.X ^ 4 * (1 - PowerSeries.X) * u3_int ^ 3
    refine ⟨PowerSeries.coeff (3 * j) R_int, ?_⟩
    have hmap : PowerSeries.map (Int.castRingHom ℚ) R_int =
        PowerSeries.X ^ 4 * (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 3)⁻¹) ^ 3 := by
      simp only [R_int, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, hu3_map]
    rw [← hmap, PowerSeries.coeff_map]; rfl
  have hv3_mod3 : DivP 3 1 (PowerSeries.coeff (3 * j) (v ^ 3) + (j : ℚ)) := by
    rw [hv3_decomp, map_add, hv3_main, PowerSeries.coeff_C_mul]
    obtain ⟨z, hz⟩ := hv3_rem_int
    rw [hz]
    have hsimp : -(j : ℚ) + 3 * (z : ℚ) + (j : ℚ) = ((3 * z : ℤ) : ℚ) := by push_cast; ring
    rw [hsimp]
    exact DivP.of_int_dvd hp3 (by rw [pow_one]; exact dvd_mul_right 3 z)
  have hfin := hcube_diff.add hp3 hv3_mod3
  have heq : (PowerSeries.coeff (3 * j) (L3 ^ 3) - PowerSeries.coeff (3 * j) (v ^ 3)) +
      (PowerSeries.coeff (3 * j) (v ^ 3) + (j : ℚ)) =
      PowerSeries.coeff (3 * j) (L3 ^ 3) + (j : ℚ) := by ring
  rwa [heq] at hfin

private lemma coeff_X_mul_inv_one_sub_sq (F : PowerSeries ℚ) (M : ℕ) :
    PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 * F) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) F * (j : ℚ) := by
  have hu_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hseries : PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 =
      PowerSeries.mk fun j => (j : ℚ) := by
    set S : PowerSeries ℚ := PowerSeries.mk fun j => (j : ℚ)
    have hmul : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * S = PowerSeries.X := by
      have hexp : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
          1 - PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 := by
        rw [map_ofNat]; ring
      ext k
      rw [hexp, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X]
      conv_lhs => arg 1; arg 2; arg 2; arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul']
      match k with
      | 0 => simp [S]
      | 1 => simp [S]
      | k + 2 =>
          rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
            show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
          simp only [S, PowerSeries.coeff_mk]
          push_cast; ring
    calc PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2
        = ((1 - PowerSeries.X) ^ 2 * S) * ((1 - PowerSeries.X)⁻¹) ^ 2 := by rw [hmul]
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 * S := by rw [mul_pow]; ring
      _ = S := by rw [hu_inv, one_pow, one_mul]
  rw [mul_comm, hseries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b (PowerSeries.mk fun j => (j : ℚ)))]
  have hrev : (∑ a ∈ Finset.range (M + 1),
        PowerSeries.coeff a F * PowerSeries.coeff (M - a) (PowerSeries.mk fun j => (j : ℚ))) =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff (M - j) F * (j : ℚ) := by
    refine Finset.sum_nbij (fun a => M - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
    · intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at heq; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨M - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [PowerSeries.coeff_mk, show M - (M - a) = a by omega]
  rw [hrev]
  have hdrop : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hdrop, Finset.sum_insert (by simp)]
  simp

private lemma deriv_g_over_one_sub_X (c : ℤ) {M N : ℕ} (hM : 1 ≤ M) :
    ((1 - c * (N : ℤ) : ℤ) : ℚ) *
      PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
        powZ g_ps (c * (N : ℤ))) =
    (M : ℚ) * PowerSeries.coeff M ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ))) +
    ((3 * c * (N : ℤ) : ℤ) : ℚ) *
      PowerSeries.coeff M (PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
        (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ))) := by
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [constantCoeff_g_ps]; exact one_ne_zero
  set u1 : PowerSeries ℚ := (1 - PowerSeries.X : PowerSeries ℚ)⁻¹
  set u2 : PowerSeries ℚ := (1 + PowerSeries.X : PowerSeries ℚ)⁻¹
  have hdu1 : PowerSeries.derivative ℚ u1 = u1 ^ 2 := by
    dsimp only [u1]
    rw [PowerSeries.derivative_inv', map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
    ring
  have hode : PowerSeries.derivative ℚ (u1 * powZ g_ps (c * (N : ℤ))) =
      PowerSeries.C ((1 - c * (N : ℤ) : ℤ) : ℚ) * (u1 ^ 2 * powZ g_ps (c * (N : ℤ))) -
      PowerSeries.C ((3 * c * (N : ℤ) : ℤ) : ℚ) * (u1 * u2 * powZ g_ps (c * (N : ℤ))) := by
    rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul, hdu1,
      derivative_powZ g_ps hg_ne]
    have hpow : powZ g_ps (c * (N : ℤ) - 1) = powZ g_ps (c * (N : ℤ)) * g_ps⁻¹ := by
      rw [sub_eq_add_neg, powZ_add g_ps hg_ne, powZ_neg_one]
    have hrew : u1 * (PowerSeries.C ((c * (N : ℤ) : ℤ) : ℚ) * powZ g_ps (c * (N : ℤ) - 1) *
          PowerSeries.derivative ℚ g_ps) =
        PowerSeries.C ((c * (N : ℤ) : ℤ) : ℚ) * u1 * powZ g_ps (c * (N : ℤ)) *
          (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) := by
      rw [hpow]; ring
    rw [hrew, log_deriv_g_ps_rat]
    have hc1 : PowerSeries.C ((1 - c * (N : ℤ) : ℤ) : ℚ) =
        1 - PowerSeries.C ((c * (N : ℤ) : ℤ) : ℚ) := by
      rw [← map_one PowerSeries.C, ← map_sub]; congr 1; push_cast; ring
    have hc3 : PowerSeries.C ((3 * c * (N : ℤ) : ℤ) : ℚ) =
        3 * PowerSeries.C ((c * (N : ℤ) : ℤ) : ℚ) := by
      rw [show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) from (map_ofNat PowerSeries.C 3).symm,
        ← map_mul]; congr 1; push_cast; ring
    rw [hc1, hc3]; dsimp only [u1, u2]; ring
  have hXode := congrArg (fun F => PowerSeries.coeff M (PowerSeries.X * F)) hode
  have hLHS_X : PowerSeries.coeff M (PowerSeries.X * PowerSeries.derivative ℚ (u1 * powZ g_ps (c * (N : ℤ)))) =
      (M : ℚ) * PowerSeries.coeff M (u1 * powZ g_ps (c * (N : ℤ))) := by
    conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
    rw [PowerSeries.coeff_X_pow_mul', if_pos hM, PowerSeries.coeff_derivative,
      Nat.sub_add_cancel hM]
    have hcast : ((M - 1 : ℕ) : ℚ) + 1 = (M : ℚ) := by exact_mod_cast Nat.sub_add_cancel hM
    rw [hcast]; ring
  rw [hLHS_X, mul_sub, map_sub] at hXode
  have hr1 : PowerSeries.X * (PowerSeries.C ((1 - c * (N : ℤ) : ℤ) : ℚ) *
      (u1 ^ 2 * powZ g_ps (c * (N : ℤ)))) =
      PowerSeries.C ((1 - c * (N : ℤ) : ℤ) : ℚ) *
        (PowerSeries.X * u1 ^ 2 * powZ g_ps (c * (N : ℤ))) := by ring
  have hr2 : PowerSeries.X * (PowerSeries.C ((3 * c * (N : ℤ) : ℤ) : ℚ) *
      (u1 * u2 * powZ g_ps (c * (N : ℤ)))) =
      PowerSeries.C ((3 * c * (N : ℤ) : ℤ) : ℚ) *
        (PowerSeries.X * u1 * u2 * powZ g_ps (c * (N : ℤ))) := by ring
  rw [hr1, hr2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hXode
  linarith

private lemma coeff_inv_one_sub_mul_powZ_g_int (e : ℤ) (m : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps e) = (z : ℚ) := by
  obtain ⟨f_int, hf⟩ := powZ_g_ps_eq_map_int e
  let u1_int : PowerSeries ℤ := (1 - PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  have hu1_map : PowerSeries.map (Int.castRingHom ℚ) u1_int = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ := by
    have hm_int : (1 - PowerSeries.X : PowerSeries ℤ) * u1_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, map_sub, map_one, PowerSeries.map_X] at hm_q
    have hq := PowerSeries.mul_inv_cancel (1 - PowerSeries.X : PowerSeries ℚ) (by simp)
    calc PowerSeries.map (Int.castRingHom ℚ) u1_int
        = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u1_int := by
            rw [mul_comm (1 - PowerSeries.X)⁻¹, hq, one_mul]
      _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u1_int) := by
            ring
      _ = (1 - PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]
  refine ⟨PowerSeries.coeff m (u1_int * f_int), ?_⟩
  have hprod : PowerSeries.map (Int.castRingHom ℚ) (u1_int * f_int) =
      (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps e := by
    rw [map_mul, hu1_map, hf]
  rw [← hprod, PowerSeries.coeff_map]; rfl

private lemma coeff_X_u1_u2_mul_powZ_g_int (e : ℤ) (m : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff m (PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
      (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps e) = (z : ℚ) := by
  obtain ⟨f_int, hf⟩ := powZ_g_ps_eq_map_int e
  let u1_int : PowerSeries ℤ := (1 - PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  let u2_int : PowerSeries ℤ := (1 + PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  have hu1_map : PowerSeries.map (Int.castRingHom ℚ) u1_int = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ := by
    have hm_int : (1 - PowerSeries.X : PowerSeries ℤ) * u1_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, map_sub, map_one, PowerSeries.map_X] at hm_q
    have hq := PowerSeries.mul_inv_cancel (1 - PowerSeries.X : PowerSeries ℚ) (by simp)
    calc PowerSeries.map (Int.castRingHom ℚ) u1_int
        = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u1_int := by
            rw [mul_comm (1 - PowerSeries.X)⁻¹, hq, one_mul]
      _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u1_int) := by
            ring
      _ = (1 - PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]
  have hu2_map : PowerSeries.map (Int.castRingHom ℚ) u2_int = (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ := by
    have hm_int : (1 + PowerSeries.X : PowerSeries ℤ) * u2_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, map_add, map_one, PowerSeries.map_X] at hm_q
    have hq := PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries ℚ) (by simp)
    calc PowerSeries.map (Int.castRingHom ℚ) u2_int
        = ((1 + PowerSeries.X)⁻¹ * (1 + PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u2_int := by
            rw [mul_comm (1 + PowerSeries.X)⁻¹, hq, one_mul]
      _ = (1 + PowerSeries.X)⁻¹ * ((1 + PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u2_int) := by
            ring
      _ = (1 + PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]
  refine ⟨PowerSeries.coeff m (PowerSeries.X * u1_int * u2_int * f_int), ?_⟩
  have hprod : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.X * u1_int * u2_int * f_int) =
      PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
        (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps e := by
    simp only [map_mul, PowerSeries.map_X, hu1_map, hu2_map, hf]
  rw [← hprod, PowerSeries.coeff_map]; rfl

-- Helper for integer powers in PowerSeries (ZMod 3)
private noncomputable def powZ3 (f : PowerSeries (ZMod 3)) : ℤ → PowerSeries (ZMod 3)
  | .ofNat n => f ^ n
  | .negSucc n => (f⁻¹) ^ (n + 1)

private lemma powZ3_add (f : PowerSeries (ZMod 3)) (hf : PowerSeries.constantCoeff f ≠ 0) (a b : ℤ) :
    powZ3 f (a + b) = powZ3 f a * powZ3 f b := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have hcancel : ∀ m k : ℕ, f ^ m * (f⁻¹) ^ k =
      if k ≤ m then f ^ (m - k) else (f⁻¹) ^ (k - m) := by
    intro m k
    split_ifs with h
    · have hm : m = (m - k) + k := by omega
      conv_lhs => rw [hm, pow_add]
      calc f ^ (m - k) * f ^ k * f⁻¹ ^ k
          = f ^ (m - k) * (f * f⁻¹) ^ k := by rw [mul_pow]; ring
        _ = f ^ (m - k) := by rw [hmul, one_pow, mul_one]
    · have hk : k = (k - m) + m := by omega
      conv_lhs => rw [hk, pow_add]
      calc f ^ m * (f⁻¹ ^ (k - m) * f⁻¹ ^ m)
          = f⁻¹ ^ (k - m) * (f * f⁻¹) ^ m := by rw [mul_pow]; ring
        _ = f⁻¹ ^ (k - m) := by rw [hmul, one_pow, mul_one]
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          have heq : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
          rw [heq, powZ3, powZ3, powZ3, pow_add]
      | negSucc n =>
          have h := hcancel m (n + 1)
          by_cases hle : n + 1 ≤ m
          · rw [if_pos hle] at h
            have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
              simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq, powZ3, powZ3, powZ3]; exact h.symm
          · rw [if_neg hle] at h
            have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
              simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq, powZ3, powZ3, powZ3, show n - m + 1 = n + 1 - m by omega]
            exact h.symm
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h := hcancel n (m + 1)
          by_cases hle : m + 1 ≤ n
          · rw [if_pos hle] at h
            have heq : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
              simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq, powZ3, powZ3, powZ3, mul_comm]; exact h.symm
          · rw [if_neg hle] at h
            have heq : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
              simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq, powZ3, powZ3, powZ3, show m - n + 1 = m + 1 - n by omega, mul_comm]
            exact h.symm
      | negSucc n =>
          have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
          rw [heq, powZ3, powZ3, powZ3, ← pow_add]; congr 1; omega

private lemma powZ3_subst (f h : PowerSeries (ZMod 3)) (hf : PowerSeries.constantCoeff f ≠ 0)
    (hh : PowerSeries.HasSubst h) (hh0 : PowerSeries.constantCoeff h = 0) (e : ℤ) :
    (powZ3 f e).subst h = powZ3 (f.subst h) e := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf_sub_ne : PowerSeries.constantCoeff (f.subst h) ≠ 0 := by
    have hc : PowerSeries.constantCoeff (f.subst h) = PowerSeries.constantCoeff f := by
      change MvPowerSeries.constantCoeff (f.subst h) = PowerSeries.constantCoeff f
      rw [PowerSeries.constantCoeff_subst hh f, finsum_eq_single _ 0]
      · simp only [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        rw [map_one, smul_eq_mul, mul_one]
      · intro d hd
        rw [map_pow, show MvPowerSeries.constantCoeff h = 0 from hh0, zero_pow hd, smul_zero]
    rwa [hc]
  have hinv_subst : (f⁻¹).subst h = (f.subst h)⁻¹ := by
    have hmul : f.subst h * (f⁻¹).subst h = 1 := by
      rw [← PowerSeries.subst_mul hh, PowerSeries.mul_inv_cancel f hf]
      simpa using PowerSeries.subst_C (a := h) (1 : ZMod 3)
    have h2 := PowerSeries.mul_inv_cancel (f.subst h) hf_sub_ne
    calc (f⁻¹).subst h = ((f.subst h)⁻¹ * f.subst h) * (f⁻¹).subst h := by
            rw [mul_comm (f.subst h)⁻¹, h2, one_mul]
      _ = (f.subst h)⁻¹ * (f.subst h * (f⁻¹).subst h) := by ring
      _ = (f.subst h)⁻¹ := by rw [hmul, mul_one]
  cases e with
  | ofNat n => rw [powZ3, powZ3, PowerSeries.subst_pow hh]
  | negSucc n => rw [powZ3, powZ3, PowerSeries.subst_pow hh, hinv_subst]

private lemma frob3_add (a b : PowerSeries (ZMod 3)) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    rw [show (3 : PowerSeries (ZMod 3)) = PowerSeries.C (3 : ZMod 3) from
      (map_ofNat PowerSeries.C 3).symm, this, map_zero]
  calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h3, zero_mul, add_zero]

private lemma frob3_one_sub_X_pow (t : ℕ) :
    (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ (3 ^ t) = 1 - PowerSeries.X ^ (3 ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ, pow_mul, ih, sub_eq_add_neg, frob3_add, one_pow]
      have hneg : (-PowerSeries.X ^ (3 ^ t) : PowerSeries (ZMod 3)) ^ 3 =
          -(PowerSeries.X ^ (3 ^ t * 3)) := by
        rw [pow_mul]; ring
      rw [hneg, ← sub_eq_add_neg]

private lemma frob3_one_add_X_pow (t : ℕ) :
    (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (3 ^ t) = 1 + PowerSeries.X ^ (3 ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ, pow_mul, ih, frob3_add, one_pow, ← pow_mul]

private lemma powZ3_mul_nat (f : PowerSeries (ZMod 3)) (hf : PowerSeries.constantCoeff f ≠ 0)
    (e : ℤ) (m : ℕ) :
    powZ3 f (e * (m : ℤ)) = powZ3 (f ^ m) e := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfm_ne : PowerSeries.constantCoeff (f ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero m hf
  have hinv_m : (f ^ m)⁻¹ = (f⁻¹) ^ m := by
    have h1 := PowerSeries.mul_inv_cancel f hf
    have h2 := PowerSeries.mul_inv_cancel (f ^ m) hfm_ne
    have hp : f ^ m * (f⁻¹) ^ m = 1 := by rw [← mul_pow, h1, one_pow]
    calc (f ^ m)⁻¹ = ((f⁻¹) ^ m * f ^ m) * (f ^ m)⁻¹ := by
            rw [mul_comm _ (f ^ m), hp, one_mul]
      _ = (f⁻¹) ^ m * (f ^ m * (f ^ m)⁻¹) := by ring
      _ = (f⁻¹) ^ m := by rw [h2, mul_one]
  cases e with
  | ofNat n =>
      have h : Int.ofNat n * (m : ℤ) = Int.ofNat (m * n) := by
        simp only [Int.ofNat_eq_natCast]; push_cast; ring
      rw [h, powZ3, powZ3, pow_mul]
  | negSucc n =>
      cases m with
      | zero => simp [powZ3]
      | succ m' =>
          have h1 : 1 ≤ (m' + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
          have h : Int.negSucc n * ((m' + 1 : ℕ) : ℤ) = Int.negSucc ((m' + 1) * (n + 1) - 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq]
            have hz : (((m' + 1) * (n + 1) - 1 : ℕ) : ℤ) + 1 =
                ((m' + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.sub_add_cancel h1
            push_cast at hz ⊢; linarith
          rw [h, powZ3, powZ3, hinv_m, ← pow_mul, Nat.sub_add_cancel h1]

private lemma lucas_mod3 {c : ℤ} {r n k : ℕ}
    (hc3 : ¬ 3 ∣ c.natAbs) (hn3 : ¬ 3 ∣ n) (_hr : 1 ≤ r) (hk : 1 ≤ k) :
    let N := n * 3 ^ (k - 1)
    DivP 3 1 (((c + (r : ℤ) : ℤ) : ℚ) * (r : ℚ) *
      PowerSeries.coeff (r * N) ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ)))) := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  intro N
  obtain ⟨f_int, hf_int⟩ := powZ_g_ps_eq_map_int (c * (N : ℤ))
  let u1_int : PowerSeries ℤ := (1 - PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  let u2_int : PowerSeries ℤ := (1 + PowerSeries.X : PowerSeries ℤ).invOfUnit 1
  have hu1_q : PowerSeries.map (Int.castRingHom ℚ) u1_int = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ := by
    have hm_int : (1 - PowerSeries.X : PowerSeries ℤ) * u1_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, map_sub, map_one, PowerSeries.map_X] at hm_q
    have hq := PowerSeries.mul_inv_cancel (1 - PowerSeries.X : PowerSeries ℚ) (by simp)
    calc PowerSeries.map (Int.castRingHom ℚ) u1_int
        = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u1_int := by
            rw [mul_comm (1 - PowerSeries.X)⁻¹, hq, one_mul]
      _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u1_int) := by
            ring
      _ = (1 - PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]
  set F_int : PowerSeries ℤ := u1_int * f_int
  have hF_q : PowerSeries.map (Int.castRingHom ℚ) F_int =
      (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ)) := by
    rw [map_mul, hu1_q, hf_int]
  set z_c : ℤ := PowerSeries.coeff (r * N) F_int
  have hz_eq : PowerSeries.coeff (r * N) ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ))) =
      (z_c : ℚ) := by
    rw [← hF_q, PowerSeries.coeff_map]; rfl
  rw [hz_eq]
  suffices hmod : ((c + (r : ℤ) : ℤ) : ZMod 3) * (r : ZMod 3) * (z_c : ZMod 3) = 0 by
    have hcast_z : (((c + (r : ℤ)) * (r : ℤ) * z_c : ℤ) : ZMod 3) = 0 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]; exact hmod
    have hdvd : (3 : ℤ) ∣ ((c + (r : ℤ)) * (r : ℤ) * z_c) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hcast_z
    have hdvd1 : ((3 : ℤ) ^ 1) ∣ ((c + (r : ℤ)) * (r : ℤ) * z_c) := by rwa [pow_one]
    have hdiv := DivP.of_int_dvd hp3 hdvd1
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast] at hdiv
    exact hdiv
  -- Identify PowerSeries.map (Int.castRingHom (ZMod 3)) F_int
  set φ := Int.castRingHom (ZMod 3)
  have hu1_3 : PowerSeries.map φ u1_int = (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ := by
    have hm_int : (1 - PowerSeries.X : PowerSeries ℤ) * u1_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_3 := congrArg (PowerSeries.map φ) hm_int
    rw [map_mul, map_sub, map_one, PowerSeries.map_X] at hm_3
    have h3 := PowerSeries.mul_inv_cancel (1 - PowerSeries.X : PowerSeries (ZMod 3)) (by simp)
    calc PowerSeries.map φ u1_int
        = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * PowerSeries.map φ u1_int := by
            rw [mul_comm (1 - PowerSeries.X)⁻¹, h3, one_mul]
      _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * PowerSeries.map φ u1_int) := by ring
      _ = (1 - PowerSeries.X)⁻¹ := by rw [hm_3, mul_one]
  have hu2_3 : PowerSeries.map φ u2_int = (1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹ := by
    have hm_int : (1 + PowerSeries.X : PowerSeries ℤ) * u2_int = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hm_3 := congrArg (PowerSeries.map φ) hm_int
    rw [map_mul, map_add, map_one, PowerSeries.map_X] at hm_3
    have h3 := PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries (ZMod 3)) (by simp)
    calc PowerSeries.map φ u2_int
        = ((1 + PowerSeries.X)⁻¹ * (1 + PowerSeries.X)) * PowerSeries.map φ u2_int := by
            rw [mul_comm (1 + PowerSeries.X)⁻¹, h3, one_mul]
      _ = (1 + PowerSeries.X)⁻¹ * ((1 + PowerSeries.X) * PowerSeries.map φ u2_int) := by ring
      _ = (1 + PowerSeries.X)⁻¹ := by rw [hm_3, mul_one]
  -- Also express f_int via g_int = (1 - X) * u2_int^3
  let g_int : PowerSeries ℤ := (1 - PowerSeries.X) * u2_int ^ 3
  have hg_q : PowerSeries.map (Int.castRingHom ℚ) g_int = g_ps := by
    have hu2_q : PowerSeries.map (Int.castRingHom ℚ) u2_int = (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ := by
      have hm_int : (1 + PowerSeries.X : PowerSeries ℤ) * u2_int = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (by simp)
      have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
      rw [map_mul, map_add, map_one, PowerSeries.map_X] at hm_q
      have hq := PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries ℚ) (by simp)
      calc PowerSeries.map (Int.castRingHom ℚ) u2_int
          = ((1 + PowerSeries.X)⁻¹ * (1 + PowerSeries.X)) * PowerSeries.map (Int.castRingHom ℚ) u2_int := by
              rw [mul_comm (1 + PowerSeries.X)⁻¹, hq, one_mul]
        _ = (1 + PowerSeries.X)⁻¹ * ((1 + PowerSeries.X) * PowerSeries.map (Int.castRingHom ℚ) u2_int) := by
              ring
        _ = (1 + PowerSeries.X)⁻¹ := by rw [hm_q, mul_one]
    simp only [g_int, g_ps, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, hu2_q]
  set g3 : PowerSeries (ZMod 3) := (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3
  have hg_3 : PowerSeries.map φ g_int = g3 := by
    simp only [g_int, g3, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, hu2_3]
  have hf_3 : PowerSeries.map φ f_int = powZ3 g3 (c * (N : ℤ)) := by
    -- Show f_int = powZ_int g_int (c * N) via injectivity of PowerSeries.map (Int.castRingHom ℚ)
    have hginv_q : PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1) = g_ps⁻¹ := by
      have hm_int : g_int * g_int.invOfUnit 1 = 1 :=
        PowerSeries.mul_invOfUnit g_int 1 (by simp [g_int, u2_int, PowerSeries.constantCoeff_invOfUnit])
      have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
      rw [map_mul, hg_q, map_one] at hm_q
      have hq := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
      calc PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1)
          = (g_ps⁻¹ * g_ps) * PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1) := by
              rw [mul_comm g_ps⁻¹, hq, one_mul]
        _ = g_ps⁻¹ * (g_ps * PowerSeries.map (Int.castRingHom ℚ) (g_int.invOfUnit 1)) := by ring
        _ = g_ps⁻¹ := by rw [hm_q, mul_one]
    have hg3_ne : PowerSeries.constantCoeff g3 ≠ 0 := by
      have hu20 : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹) = 1 := by
        have hc := congrArg PowerSeries.constantCoeff
          (PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries (ZMod 3)) (by simp))
        simp only [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul] at hc
        exact hc
      simp [g3, hu20]
    have hginv_3 : PowerSeries.map φ (g_int.invOfUnit 1) = g3⁻¹ := by
      have hm_int : g_int * g_int.invOfUnit 1 = 1 :=
        PowerSeries.mul_invOfUnit g_int 1 (by simp [g_int, u2_int, PowerSeries.constantCoeff_invOfUnit])
      have hm_3 := congrArg (PowerSeries.map φ) hm_int
      rw [map_mul, hg_3, map_one] at hm_3
      have h3 := PowerSeries.mul_inv_cancel g3 hg3_ne
      calc PowerSeries.map φ (g_int.invOfUnit 1)
          = (g3⁻¹ * g3) * PowerSeries.map φ (g_int.invOfUnit 1) := by
              rw [mul_comm g3⁻¹, h3, one_mul]
        _ = g3⁻¹ * (g3 * PowerSeries.map φ (g_int.invOfUnit 1)) := by ring
        _ = g3⁻¹ := by rw [hm_3, mul_one]
    have hinj : Function.Injective (PowerSeries.map (Int.castRingHom ℚ)) := by
      intro x y hxy
      ext m
      have hc := congrArg (PowerSeries.coeff m) hxy
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
      simp only [Int.coe_castRingHom] at hc
      exact_mod_cast hc
    cases he : c * (N : ℤ) with
    | ofNat m =>
        have hfeq : f_int = g_int ^ m := hinj (by rw [hf_int, he, powZ, map_pow, hg_q])
        rw [hfeq, map_pow, hg_3, powZ3]
    | negSucc m =>
        have hfeq : f_int = (g_int.invOfUnit 1) ^ (m + 1) :=
          hinj (by rw [hf_int, he, powZ, map_pow, hginv_q])
        rw [hfeq, map_pow, hginv_3, powZ3]
  have hz_3 : (z_c : ZMod 3) =
      PowerSeries.coeff (r * N) ((1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ * powZ3 g3 (c * (N : ℤ))) := by
    have hc := congrArg (PowerSeries.coeff (r * N))
      (show PowerSeries.map φ F_int =
        (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ * powZ3 g3 (c * (N : ℤ)) by
          rw [map_mul, hu1_3, hf_3])
    rw [PowerSeries.coeff_map] at hc
    exact hc
  rw [hz_3]
  -- Simplify (1 - X)^(-1) * powZ3 g3 (c * N) in PowerSeries (ZMod 3)
  set q := 3 ^ (k - 1)
  have hq_pos : 0 < q := Nat.pow_pos (by decide : 0 < 3)
  have hXq : PowerSeries.HasSubst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) :=
    PowerSeries.HasSubst.X_pow hq_pos.ne'
  have hXq0 : PowerSeries.constantCoeff (PowerSeries.X ^ q : PowerSeries (ZMod 3)) = 0 := by
    simp [hq_pos.ne']
  have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have hX30 : PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) = 0 := by
    simp
  have h1sub_ne : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (ZMod 3)) ≠ 0 := by simp
  have h1add_ne : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries (ZMod 3)) ≠ 0 := by simp
  have h1add3_ne : PowerSeries.constantCoeff (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) ≠ 0 := by simp
  have hg3_eq : g3 = (1 - PowerSeries.X) * (1 + PowerSeries.X ^ 3)⁻¹ := by
    dsimp only [g3]
    congr 1
    have hcub : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ 3 = 1 + PowerSeries.X ^ 3 := by
      simpa using frob3_one_add_X_pow 1
    have h1 := PowerSeries.mul_inv_cancel (1 + PowerSeries.X : PowerSeries (ZMod 3)) h1add_ne
    have h2 := PowerSeries.mul_inv_cancel (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) h1add3_ne
    have hp : (1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹) ^ 3 = 1 := by
      rw [← hcub, ← mul_pow, h1, one_pow]
    calc ((1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹) ^ 3
        = ((1 + PowerSeries.X ^ 3)⁻¹ * (1 + PowerSeries.X ^ 3)) *
            ((1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹) ^ 3 := by
              rw [mul_comm (1 + PowerSeries.X ^ 3)⁻¹, h2, one_mul]
      _ = (1 + PowerSeries.X ^ 3)⁻¹ *
            ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X : PowerSeries (ZMod 3))⁻¹) ^ 3) := by ring
      _ = (1 + PowerSeries.X ^ 3)⁻¹ := by rw [hp, mul_one]
  -- Split powZ3 (a * b) e = powZ3 a e * powZ3 b e
  have powZ3_mul : ∀ (a b : PowerSeries (ZMod 3)),
      PowerSeries.constantCoeff a ≠ 0 → PowerSeries.constantCoeff b ≠ 0 → ∀ e : ℤ,
      powZ3 (a * b) e = powZ3 a e * powZ3 b e := by
    intro a b ha hb e
    have hab : PowerSeries.constantCoeff (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
    have hinv_ab : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
      have h1 := PowerSeries.mul_inv_cancel a ha
      have h2 := PowerSeries.mul_inv_cancel b hb
      have h3 := PowerSeries.mul_inv_cancel (a * b) hab
      have hp : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
        calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      calc (a * b)⁻¹ = ((a⁻¹ * b⁻¹) * (a * b)) * (a * b)⁻¹ := by rw [mul_comm _ (a * b), hp, one_mul]
        _ = (a⁻¹ * b⁻¹) * ((a * b) * (a * b)⁻¹) := by ring
        _ = a⁻¹ * b⁻¹ := by rw [h3, mul_one]
    cases e with
    | ofNat m => rw [powZ3, powZ3, powZ3, mul_pow]
    | negSucc m => rw [powZ3, powZ3, powZ3, hinv_ab, mul_pow]
  have powZ3_inv : ∀ (a : PowerSeries (ZMod 3)), PowerSeries.constantCoeff a ≠ 0 → ∀ e : ℤ,
      powZ3 a⁻¹ e = powZ3 a (-e) := by
    intro a ha e
    have hai : PowerSeries.constantCoeff a⁻¹ ≠ 0 := by
      have hc := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel a ha)
      rw [map_mul, map_one] at hc; exact right_ne_zero_of_mul_eq_one hc
    have ha_inv_inv : (a⁻¹)⁻¹ = a := by
      have h1 := PowerSeries.mul_inv_cancel a ha
      have h2 := PowerSeries.mul_inv_cancel a⁻¹ hai
      calc (a⁻¹)⁻¹ = (a * a⁻¹) * (a⁻¹)⁻¹ := by rw [h1, one_mul]
        _ = a * (a⁻¹ * (a⁻¹)⁻¹) := by ring
        _ = a := by rw [h2, mul_one]
    cases e with
    | ofNat m =>
        cases m with
        | zero => simp [powZ3]
        | succ m =>
            have : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
            rw [this, powZ3, powZ3]
    | negSucc m =>
        have : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
        rw [this, powZ3, powZ3, ha_inv_inv]
  have h1sub_q : (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ q =
      (1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) := by
    rw [frob3_one_sub_X_pow (k - 1)]
    have hsub1 : (1 : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) = 1 := by
      simpa using PowerSeries.subst_C (a := (PowerSeries.X ^ q : PowerSeries (ZMod 3))) (1 : ZMod 3)
    have hsubX : (PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) =
        PowerSeries.X ^ q := PowerSeries.subst_X hXq
    have hsub_s : (1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) =
        1 - PowerSeries.X ^ q := by
      rw [eq_sub_iff_add_eq]
      conv_lhs => arg 2; rw [← hsubX]
      rw [← PowerSeries.subst_add hXq, sub_add_cancel, hsub1]
    exact hsub_s.symm
  have h1add3_q : (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) ^ q =
      (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) := by
    have hpow : (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) ^ q = 1 + (PowerSeries.X ^ q) ^ 3 := by
      have h1 : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (3 ^ k) =
          1 + PowerSeries.X ^ (3 ^ k) := frob3_one_add_X_pow k
      have h3k : 3 ^ k = 3 * q := by
        simp only [q]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hcub : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ 3 = 1 + PowerSeries.X ^ 3 := by
        simpa using frob3_one_add_X_pow 1
      rw [h3k, pow_mul, hcub] at h1
      rw [h1, ← pow_mul, mul_comm q 3]
    rw [hpow]
    have hsub1 : (1 : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) = 1 := by
      simpa using PowerSeries.subst_C (a := (PowerSeries.X ^ q : PowerSeries (ZMod 3))) (1 : ZMod 3)
    rw [PowerSeries.subst_add hXq, hsub1, PowerSeries.subst_pow hXq, PowerSeries.subst_X hXq]
  have hu1_geom : (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ =
      (∑ j ∈ Finset.range q, (PowerSeries.X : PowerSeries (ZMod 3)) ^ j) *
        ((1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) := by
    have hgeom : (1 - PowerSeries.X : PowerSeries (ZMod 3)) *
        (∑ j ∈ Finset.range q, (PowerSeries.X : PowerSeries (ZMod 3)) ^ j) = 1 - PowerSeries.X ^ q := by
      have h := geom_sum_mul (PowerSeries.X : PowerSeries (ZMod 3)) q
      calc (1 - PowerSeries.X : PowerSeries (ZMod 3)) * ∑ j ∈ Finset.range q, PowerSeries.X ^ j
          = -((∑ j ∈ Finset.range q, PowerSeries.X ^ j) * (PowerSeries.X - 1)) := by ring
        _ = -(PowerSeries.X ^ q - 1) := by rw [h]
        _ = 1 - PowerSeries.X ^ q := by ring
    have hsub_inv : ((1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) =
        (1 - PowerSeries.X ^ q)⁻¹ := by
      have h := powZ3_subst (1 - PowerSeries.X) (PowerSeries.X ^ q) h1sub_ne hXq hXq0 (-1)
      have hm1 : powZ3 (1 - PowerSeries.X : PowerSeries (ZMod 3)) (-1) = (1 - PowerSeries.X)⁻¹ := by
        change powZ3 _ (Int.negSucc 0) = _; simp [powZ3]
      have hm2 : powZ3 ((1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3))) (-1) =
          ((1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)))⁻¹ := by
        change powZ3 _ (Int.negSucc 0) = _; simp [powZ3]
      rw [hm1, hm2, ← h1sub_q, frob3_one_sub_X_pow (k - 1)] at h
      exact h
    rw [hsub_inv]
    have h1 := PowerSeries.mul_inv_cancel (1 - PowerSeries.X : PowerSeries (ZMod 3)) h1sub_ne
    have h2 := PowerSeries.mul_inv_cancel (1 - PowerSeries.X ^ q : PowerSeries (ZMod 3))
      (by simp [hq_pos.ne'])
    calc (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹
        = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ q)⁻¹) := by
            rw [h2, mul_one]
      _ = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) *
            (∑ j ∈ Finset.range q, PowerSeries.X ^ j) * (1 - PowerSeries.X ^ q)⁻¹ := by
              rw [← hgeom]; ring
      _ = (∑ j ∈ Finset.range q, PowerSeries.X ^ j) * (1 - PowerSeries.X ^ q)⁻¹ := by
              rw [mul_comm _ (1 - PowerSeries.X), h1, one_mul]
  -- Write (1 - X)^(-1) * powZ3 g3 (c * N) = (sum_{j<q} X^j) * H3.subst (X^q)
  set H3 : PowerSeries (ZMod 3) :=
    powZ3 (1 - PowerSeries.X) (c * (n : ℤ) - 1) * powZ3 (1 + PowerSeries.X ^ 3) (-(c * (n : ℤ)))
  have hprod_q : (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ * powZ3 g3 (c * (N : ℤ)) =
      (∑ j ∈ Finset.range q, (PowerSeries.X : PowerSeries (ZMod 3)) ^ j) *
        H3.subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) := by
    have h1add3_inv_ne : PowerSeries.constantCoeff ((1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3))⁻¹) ≠ 0 := by
      have hc := congrArg PowerSeries.constantCoeff
        (PowerSeries.mul_inv_cancel (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) h1add3_ne)
      rw [map_mul, map_one] at hc; exact right_ne_zero_of_mul_eq_one hc
    have hpow_g : powZ3 g3 (c * (N : ℤ)) =
        (powZ3 (1 - PowerSeries.X) (c * (n : ℤ)) *
          powZ3 (1 + PowerSeries.X ^ 3) (-(c * (n : ℤ)))).subst (PowerSeries.X ^ q : PowerSeries (ZMod 3)) := by
      rw [hg3_eq, powZ3_mul _ _ h1sub_ne h1add3_inv_ne, powZ3_inv _ h1add3_ne,
        show c * (N : ℤ) = (c * (n : ℤ)) * (q : ℤ) by simp only [N, q]; push_cast; ring,
        show -((c * (n : ℤ)) * (q : ℤ)) = (-(c * (n : ℤ))) * (q : ℤ) by ring,
        powZ3_mul_nat _ h1sub_ne, powZ3_mul_nat _ h1add3_ne, h1sub_q, h1add3_q,
        ← powZ3_subst _ _ h1sub_ne hXq hXq0, ← powZ3_subst _ _ h1add3_ne hXq hXq0,
        PowerSeries.subst_mul hXq]
    rw [hu1_geom, hpow_g, mul_assoc, ← PowerSeries.subst_mul hXq]
    congr 2
    have hm1 : (1 - PowerSeries.X : PowerSeries (ZMod 3))⁻¹ = powZ3 (1 - PowerSeries.X) (-1) := by
      change _ = powZ3 _ (Int.negSucc 0); simp [powZ3]
    rw [hm1, ← mul_assoc, ← powZ3_add _ h1sub_ne, show (-1 : ℤ) + c * (n : ℤ) = c * (n : ℤ) - 1 by ring]
  rw [hprod_q]
  have hcoeff_q : PowerSeries.coeff (r * N)
      ((∑ j ∈ Finset.range q, (PowerSeries.X : PowerSeries (ZMod 3)) ^ j) *
        H3.subst (PowerSeries.X ^ q : PowerSeries (ZMod 3))) =
      PowerSeries.coeff (r * n) H3 := by
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul, PowerSeries.coeff_subst_X_pow hq_pos.ne']
      have hdvd_q : q ∣ r * N := ⟨r * n, by simp only [N, q]; ring⟩
      rw [if_pos hdvd_q, show r * N / q = r * n by
        rw [show r * N = r * n * q by simp only [N, q]; ring, Nat.mul_div_cancel _ hq_pos]]
      rfl
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_subst_X_pow hq_pos.ne']
        have hndvd : ¬ q ∣ (r * N - j) := by
          intro hd
          have h1 : q ∣ (r * N - j) + j := by
            rw [Nat.sub_add_cancel hle]; exact ⟨r * n, by simp only [N, q]; ring⟩
          have hqj : q ∣ j := (Nat.dvd_add_right hd).mp h1
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hqj
          omega
        rw [if_neg hndvd]
      · rfl
    · intro h0; exact absurd (Finset.mem_range.mpr hq_pos) h0
  rw [hcoeff_q]
  -- Now evaluate coeff (r * n) H3 using c * n - 1 = 3 * q0 + a1
  by_cases hr3 : 3 ∣ r
  · have : (r : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff r 3).mpr hr3
    rw [this, mul_zero, zero_mul]
  · set q0 : ℤ := (c * (n : ℤ) - 1) / 3
    set a1 : ℕ := ((c * (n : ℤ) - 1) % 3).toNat
    have ha1_lt : a1 < 3 := by
      have h1 : 0 ≤ (c * (n : ℤ) - 1) % 3 := Int.emod_nonneg _ (by decide)
      have h2 : (c * (n : ℤ) - 1) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      omega
    have hdiv_eq : c * (n : ℤ) - 1 = (a1 : ℤ) + q0 * 3 := by
      have h1 : 0 ≤ (c * (n : ℤ) - 1) % 3 := Int.emod_nonneg _ (by decide)
      have h2 := Int.emod_add_mul_ediv (c * (n : ℤ) - 1) 3
      have h3 : (a1 : ℤ) = (c * (n : ℤ) - 1) % 3 := Int.toNat_of_nonneg h1
      linarith
    have h1sub_3 : (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ 3 =
        (1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) := by
      have h1 := frob3_one_sub_X_pow 1
      simp only [pow_one] at h1
      rw [h1]
      have hsub1 : (1 : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) = 1 := by
        simpa using PowerSeries.subst_C (a := (PowerSeries.X ^ 3 : PowerSeries (ZMod 3))) (1 : ZMod 3)
      have hsubX : (PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) =
          PowerSeries.X ^ 3 := PowerSeries.subst_X hX3
      have hsub_s : (1 - PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) =
          1 - PowerSeries.X ^ 3 := by
        rw [eq_sub_iff_add_eq]
        conv_lhs => arg 2; rw [← hsubX]
        rw [← PowerSeries.subst_add hX3, sub_add_cancel, hsub1]
      exact hsub_s.symm
    have h1add_3 : (1 + PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) =
        (1 + PowerSeries.X : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) := by
      have hsub1 : (1 : PowerSeries (ZMod 3)).subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) = 1 := by
        simpa using PowerSeries.subst_C (a := (PowerSeries.X ^ 3 : PowerSeries (ZMod 3))) (1 : ZMod 3)
      rw [PowerSeries.subst_add hX3, hsub1, PowerSeries.subst_X hX3]
    set K3 : PowerSeries (ZMod 3) :=
      powZ3 (1 - PowerSeries.X) q0 * powZ3 (1 + PowerSeries.X) (-(c * (n : ℤ)))
    have hH3_eq : H3 = (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ a1 *
        K3.subst (PowerSeries.X ^ 3 : PowerSeries (ZMod 3)) := by
      dsimp only [H3, K3]
      have hpow_nat : powZ3 (1 - PowerSeries.X : PowerSeries (ZMod 3)) (a1 : ℤ) =
          (1 - PowerSeries.X) ^ a1 := rfl
      have hq3 : powZ3 (1 - PowerSeries.X : PowerSeries (ZMod 3)) (q0 * 3) =
          powZ3 ((1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) q0 :=
        powZ3_mul_nat _ h1sub_ne q0 3
      rw [hdiv_eq, powZ3_add _ h1sub_ne, hpow_nat, hq3, h1sub_3,
        ← powZ3_subst _ _ h1sub_ne hX3 hX30, h1add_3, ← powZ3_subst _ _ h1add_ne hX3 hX30,
        mul_assoc, ← PowerSeries.subst_mul hX3]
    rw [hH3_eq]
    have hcn_nd : ¬ ((3 : ℤ) ∣ c * (n : ℤ)) := by
      intro hd
      have hna : 3 ∣ (c * (n : ℤ)).natAbs := Int.natCast_dvd.mp hd
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
      rcases hp3.dvd_mul.mp hna with hc' | hn'
      · exact hc3 hc'
      · exact hn3 hn'
    have hrn_nd : ¬ (3 ∣ r * n) := by
      intro hd
      rcases hp3.dvd_mul.mp hd with hr' | hn'
      · exact hr3 hr'
      · exact hn3 hn'
    have hcn_mod : (c * (n : ℤ)) % 3 = 1 ∨ (c * (n : ℤ)) % 3 = 2 := by
      have h0 : (c * (n : ℤ)) % 3 ≠ 0 := fun h => hcn_nd (Int.dvd_of_emod_eq_zero h)
      have hge : 0 ≤ (c * (n : ℤ)) % 3 := Int.emod_nonneg _ (by decide)
      have hlt : (c * (n : ℤ)) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      omega
    rcases hcn_mod with hcn1 | hcn2
    · -- (c * n) % 3 = 1 => a1 = 0
      have ha1_0 : a1 = 0 := by omega
      rw [ha1_0, pow_zero, one_mul, PowerSeries.coeff_subst_X_pow (by decide), if_neg hrn_nd, mul_zero]
    · -- (c * n) % 3 = 2 => a1 = 1
      have ha1_1 : a1 = 1 := by omega
      rw [ha1_1, pow_one]
      have hrn_mod : (r * n) % 3 = 1 ∨ (r * n) % 3 = 2 := by omega
      rcases hrn_mod with hrn1 | hrn2
      · -- (r * n) % 3 = 1 => 3 | (c + r)
        have hcr_n : (3 : ℤ) ∣ (c + (r : ℤ)) * (n : ℤ) := by
          have : ((c + (r : ℤ)) * (n : ℤ)) % 3 = 0 := by
            have h1 : (c + (r : ℤ)) * (n : ℤ) = c * (n : ℤ) + ((r * n : ℕ) : ℤ) := by
              push_cast; ring
            rw [h1]; omega
          exact Int.dvd_of_emod_eq_zero this
        have hcr_3 : (3 : ℤ) ∣ (c + (r : ℤ)) := by
          have hna : 3 ∣ ((c + (r : ℤ)) * (n : ℤ)).natAbs := Int.natCast_dvd.mp hcr_n
          rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
          rcases hp3.dvd_mul.mp hna with h1 | h2
          · exact Int.natCast_dvd.mpr h1
          · exact absurd h2 hn3
        have h0 : ((c + (r : ℤ) : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hcr_3
        rw [h0, zero_mul, zero_mul]
      · -- (r * n) % 3 = 2 => coeff (r * n) ((1 - X) * K3.subst (X^3)) = 0
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_subst_X_pow (by decide), if_neg hrn_nd]
        conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries (ZMod 3))]
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · rw [PowerSeries.coeff_subst_X_pow (by decide), if_neg (by omega : ¬ 3 ∣ (r * n - 1)),
            sub_zero, mul_zero]
        · rw [sub_zero, mul_zero]

private lemma W_supercong_p3 {r n k : ℕ} {c : ℤ} (_hc : c ≠ 0)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let N := n * 3 ^ (k - 1)
    let e := padicValNat 3 c.natAbs
    DivP 3 (3 * k + e)
      (((c + (r : ℤ) : ℤ) : ℚ) *
        (PowerSeries.coeff (r * (N * 3)) (powZ g_ps (c * ((N * 3 : ℕ) : ℤ))) -
          PowerSeries.coeff (r * N) (powZ g_ps (c * (N : ℤ))))) := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  intro N e
  have hN_pos : 0 < N := Nat.mul_pos hn (Nat.pow_pos hp3.pos)
  have hN_dvd : 3 ^ (k - 1) ∣ N := dvd_mul_left _ _
  have hN3_dvd : 3 ^ k ∣ N * 3 := by
    have : 3 ^ k = 3 ^ (k - 1) * 3 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [this]; exact Nat.mul_dvd_mul_right hN_dvd 3
  have hc_dvd : 3 ^ e ∣ c.natAbs := pow_padicValNat_dvd
  have hM_dvd : 3 ^ (k - 1) ∣ r * N := dvd_mul_of_dvd_right hN_dvd r
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [constantCoeff_g_ps]; exact one_ne_zero
  have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have hX30 : PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries ℚ) = 0 := by simp
  set P : PowerSeries ℚ := (powZ g_ps (c * (N : ℤ))).subst (PowerSeries.X ^ 3 : PowerSeries ℚ)
  set H : PowerSeries ℚ :=
    powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) *
      powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ)))
  have hfactor : powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) = P * H := by
    have hgp_ne : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) ≠ 0 := by
      rw [PowerSeries.constantCoeff_subst_X_pow (by decide)]; simpa using hg_ne
    have hP_eq : P = powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (c * (N : ℤ)) :=
      powZ_subst g_ps (PowerSeries.X ^ 3 : PowerSeries ℚ) hg_ne hX3 hX30 (c * (N : ℤ))
    calc powZ g_ps (c * ((N * 3 : ℕ) : ℤ))
        = (powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (c * (N : ℤ)) *
            powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ)))) *
            powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) := by
              rw [← powZ_add _ hgp_ne, add_neg_cancel, powZ_zero, one_mul]
      _ = P * H := by rw [hP_eq]; ring
  let L_unit : PowerSeries ℚ := PowerSeries.mk fun m =>
    if m = 0 ∨ 3 ∣ m then 0 else ((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)
  let L : PowerSeries ℚ := PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) * L_unit
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul]
    simp [L_unit]
  have hL_subst : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  have hnegL_subst : PowerSeries.HasSubst (-L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hL0])
  have hdL_unit : PowerSeries.derivative ℚ L_unit =
      PowerSeries.derivative ℚ g_ps * g_ps⁻¹ -
        ((PowerSeries.derivative ℚ g_ps * g_ps⁻¹).subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) *
          PowerSeries.X ^ 2 := by
    ext m
    dsimp only [L_unit]
    rw [PowerSeries.coeff_derivative, map_sub, log_deriv_g_ps, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    have hsub_term : PowerSeries.coeff m
        (((PowerSeries.mk (fun k => ((3 * (-1 : ℤ) ^ (k + 1) - 1 : ℤ) : ℚ))).subst
          (PowerSeries.X ^ 3 : PowerSeries ℚ)) * PowerSeries.X ^ 2) =
        if 3 ∣ (m + 1) then ((3 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ) else 0 := by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rw [PowerSeries.coeff_subst_X_pow (by decide)]
        have hdvd : 3 ∣ (m - 2) := by omega
        rw [if_pos hdvd, PowerSeries.coeff_mk]
        have hq_eq : (m - 2) / 3 + 1 = (m + 1) / 3 := by omega
        rw [hq_eq]
        have hpar : ((m + 1) / 3) % 2 = (m + 1) % 2 := by omega
        have hpow_eq : (-1 : ℤ) ^ ((m + 1) / 3) = (-1 : ℤ) ^ (m + 1) := by
          rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), Even.neg_one_pow ⟨t, ht⟩]
          · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Odd.neg_one_pow ⟨t, ht⟩]
        simp [hpow_eq]
      · rw [PowerSeries.coeff_subst_X_pow (by decide)]
        rw [if_neg (by omega : ¬ 3 ∣ (m - 2))]
      · omega
      · rfl
    rw [hsub_term]
    by_cases hd : 3 ∣ (m + 1)
    · rw [if_pos (Or.inr hd), if_pos hd, zero_mul, sub_self]
    · rw [if_neg (by push Not; exact ⟨by omega, hd⟩), if_neg hd, sub_zero]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
  have hdH : PowerSeries.derivative ℚ H = PowerSeries.derivative ℚ L * H := by
    have hgp_ne : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) ≠ 0 := by
      rw [PowerSeries.constantCoeff_subst_X_pow (by decide)]; simpa using hg_ne
    have hH_inv_cancel : ∀ (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) (a : ℤ),
        powZ f (a - 1) = powZ f a * f⁻¹ := fun f hf a => by
      rw [sub_eq_add_neg, powZ_add f hf, powZ_neg_one]
    have hgp_d : PowerSeries.derivative ℚ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) =
        (PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ 3 : PowerSeries ℚ) *
          (PowerSeries.C (3 : ℚ) * PowerSeries.X ^ 2) := by
      rw [PowerSeries.derivative_subst hX3, PowerSeries.derivative_pow, PowerSeries.derivative_X,
        mul_one]
      have hcast : ((3 : ℕ) : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) := by
        rw [Nat.cast_ofNat]; exact (map_ofNat PowerSeries.C 3).symm
      rw [hcast]
    have hgp_inv_subst : (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ))⁻¹ =
        g_ps⁻¹.subst (PowerSeries.X ^ 3 : PowerSeries ℚ) := by
      have h1 := powZ_subst g_ps (PowerSeries.X ^ 3 : PowerSeries ℚ) hg_ne hX3 hX30 (-1)
      simpa [powZ_neg_one] using h1.symm
    have hdL : PowerSeries.derivative ℚ L =
        PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) * PowerSeries.derivative ℚ L_unit := by
      dsimp only [L]
      rw [(PowerSeries.derivative ℚ).leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero]
    dsimp only [H]
    rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
      derivative_powZ g_ps hg_ne, derivative_powZ _ hgp_ne,
      hH_inv_cancel g_ps hg_ne, hH_inv_cancel _ hgp_ne, hgp_d, hgp_inv_subst, hdL, hdL_unit,
      PowerSeries.subst_mul hX3]
    have hc_eq : PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) * PowerSeries.C (3 : ℚ) =
        -PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [← map_mul, ← map_neg]; congr 1; push_cast; ring
    calc powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) *
          (PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) *
            (powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ))) *
              g_ps⁻¹.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) *
            ((PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ 3 : PowerSeries ℚ) *
              (PowerSeries.C (3 : ℚ) * PowerSeries.X ^ 2))) +
        powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ))) *
          (PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) *
            (powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) * g_ps⁻¹) *
            PowerSeries.derivative ℚ g_ps)
        = (PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) *
              (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) +
            (PowerSeries.C ((-(c * (N : ℤ)) : ℤ) : ℚ) * PowerSeries.C (3 : ℚ)) *
              ((PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ 3 : PowerSeries ℚ) *
                g_ps⁻¹.subst (PowerSeries.X ^ 3 : PowerSeries ℚ) * PowerSeries.X ^ 2)) *
          (powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) *
            powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ)))) := by ring
      _ = PowerSeries.C ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) *
            (PowerSeries.derivative ℚ g_ps * g_ps⁻¹ -
              (PowerSeries.derivative ℚ g_ps).subst (PowerSeries.X ^ 3 : PowerSeries ℚ) *
                g_ps⁻¹.subst (PowerSeries.X ^ 3 : PowerSeries ℚ) * PowerSeries.X ^ 2) *
            (powZ g_ps (c * ((N * 3 : ℕ) : ℤ)) *
              powZ (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) (-(c * (N : ℤ)))) := by
                rw [hc_eq]; ring
  have hH_exp : H = (PowerSeries.exp ℚ).subst L := by
    have hconst_exp : ∀ F : PowerSeries ℚ, PowerSeries.HasSubst F →
        PowerSeries.constantCoeff F = 0 →
        PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst F) = 1 := by
      intro F hF hF0
      change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst F) = 1
      rw [PowerSeries.constantCoeff_subst hF, finsum_eq_single _ 0]
      · simp
      · intro d hd
        rw [map_pow, show MvPowerSeries.constantCoeff F = 0 from hF0, zero_pow hd, smul_zero]
    have hH0 : PowerSeries.constantCoeff H = 1 := by
      have hgp1 : PowerSeries.constantCoeff (g_ps.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) = 1 := by
        rw [PowerSeries.constantCoeff_subst_X_pow (by decide)]; simpa using constantCoeff_g_ps
      simp only [H, map_mul, constantCoeff_powZ g_ps constantCoeff_g_ps,
        constantCoeff_powZ _ hgp1, mul_one]
    have hprod1 : H * (PowerSeries.exp ℚ).subst (-L) = 1 := by
      apply PowerSeries.derivative.ext
      · rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul, hdH,
          PowerSeries.derivative_subst hnegL_subst, PowerSeries.derivative_exp,
          map_neg, PowerSeries.derivative_one]; ring
      · rw [map_mul, hH0, hconst_exp (-L) hnegL_subst (by simp [hL0]), mul_one, map_one]
    have hprod2 : (PowerSeries.exp ℚ).subst L * (PowerSeries.exp ℚ).subst (-L) = 1 := by
      apply PowerSeries.derivative.ext
      · rw [(PowerSeries.derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
          PowerSeries.derivative_subst hL_subst, PowerSeries.derivative_subst hnegL_subst,
          PowerSeries.derivative_exp, map_neg, PowerSeries.derivative_one]; ring
      · rw [map_mul, hconst_exp L hL_subst hL0, hconst_exp (-L) hnegL_subst (by simp [hL0]),
          mul_one, map_one]
    calc H = H * ((PowerSeries.exp ℚ).subst L * (PowerSeries.exp ℚ).subst (-L)) := by
            rw [hprod2, mul_one]
      _ = (H * (PowerSeries.exp ℚ).subst (-L)) * (PowerSeries.exp ℚ).subst L := by ring
      _ = (PowerSeries.exp ℚ).subst L := by rw [hprod1, one_mul]
  set M := r * N
  have hM3 : r * (N * 3) = M * 3 := by simp only [M]; ring
  have hM1 : 1 ≤ M := Nat.mul_pos hr hN_pos
  rw [hM3, hfactor, hH_exp, coeff_mul_subst_eq_sum P (PowerSeries.exp ℚ) L hL0 (M * 3)]
  have hexp_q : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.exp ℚ) = ((m.factorial : ℚ))⁻¹ := by
    intro m; rw [PowerSeries.coeff_exp, one_div]; rfl
  have hrange_split : (∑ d ∈ Finset.range (M * 3 + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ d)) =
      PowerSeries.coeff 0 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 0) +
      PowerSeries.coeff 1 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 1) +
      PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 2) +
      PowerSeries.coeff 3 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 3) +
      ∑ d ∈ Finset.Ico 4 (M * 3 + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ d) := by
    have h4le : 4 ≤ M * 3 + 1 := by omega
    have hu : Finset.range (M * 3 + 1) = Finset.range 4 ∪ Finset.Ico 4 (M * 3 + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 (M * 3 + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [hrange_split]
  have hd0 : PowerSeries.coeff 0 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 0) =
      PowerSeries.coeff M (powZ g_ps (c * (N : ℤ))) := by
    rw [hexp_q, pow_zero, mul_one]
    simp only [P, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0), dvd_mul_left, ↓reduceIte,
      Nat.mul_div_cancel _ hp3.pos, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    rfl
  have hd1 : PowerSeries.coeff 1 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 1) = 0 := by
    suffices h0 : PowerSeries.coeff (M * 3) (P * L) = 0 by rw [pow_one, h0, mul_zero]
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hdx : 3 ∣ x.1
    · have hdx2 : 3 ∣ x.2 := (Nat.dvd_add_right hdx).mp (hx.symm ▸ dvd_mul_left 3 M)
      have hL_zero : PowerSeries.coeff x.2 L = 0 := by
        simp only [L, L_unit, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hdx2, or_true,
          ↓reduceIte, mul_zero]
      rw [hL_zero, mul_zero]
    · have hP_zero : PowerSeries.coeff x.1 P = 0 := by
        simp only [P, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0), hdx, ↓reduceIte]
      rw [hP_zero, zero_mul]
  rw [hd0, hd1, add_zero]
  have hcancel_d0 : ((c + (r : ℤ) : ℤ) : ℚ) *
      (PowerSeries.coeff M (powZ g_ps (c * (N : ℤ))) +
        PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 2) +
        PowerSeries.coeff 3 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 3) +
        (∑ d ∈ Finset.Ico 4 (M * 3 + 1),
          PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ d)) -
        PowerSeries.coeff M (powZ g_ps (c * (N : ℤ)))) =
      ((c + (r : ℤ) : ℤ) : ℚ) *
        (PowerSeries.coeff 2 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 2) +
          PowerSeries.coeff 3 (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ 3)) +
      ((c + (r : ℤ) : ℤ) : ℚ) *
        ∑ d ∈ Finset.Ico 4 (M * 3 + 1),
          PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ d) := by ring
  rw [hcancel_d0]
  have hcN3 : DivP 3 (k + e) ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) := by
    have h1 : DivP 3 e (c : ℚ) := DivP.of_int_natAbs_dvd hp3 hc_dvd
    have h2 : DivP 3 k ((N * 3 : ℕ) : ℚ) := DivP.of_nat_dvd hp3 hN3_dvd
    have hm := h2.mul hp3 h1
    have hrew : ((N * 3 : ℕ) : ℚ) * (c : ℚ) = ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast; ring
    rwa [hrew] at hm
  have hconv_any : ∀ Q : PowerSeries ℚ, PowerSeries.coeff 0 Q = 0 →
      PowerSeries.coeff (M * 3) (P * Q) =
        ∑ j ∈ Finset.Icc 1 M,
          PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) * PowerSeries.coeff (j * 3) Q := by
    intro Q hQ0
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a P * PowerSeries.coeff b Q),
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (M * 3 + 1)) (fun a => 3 ∣ a)]
    have hndvd_zero : (∑ a ∈ (Finset.range (M * 3 + 1)).filter (fun a => ¬ 3 ∣ a),
        PowerSeries.coeff a P * PowerSeries.coeff (M * 3 - a) Q) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      simp only [P, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0), ha.2, ↓reduceIte, zero_mul]
    rw [hndvd_zero, add_zero]
    have hbij : (∑ a ∈ (Finset.range (M * 3 + 1)).filter (fun a => 3 ∣ a),
          PowerSeries.coeff a P * PowerSeries.coeff (M * 3 - a) Q) =
        ∑ j ∈ Finset.range (M + 1),
          PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) * PowerSeries.coeff (j * 3) Q := by
      symm
      refine Finset.sum_nbij (fun j => (M - j) * 3) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
        exact ⟨by omega, dvd_mul_left 3 _⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only at heq; omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
        rcases ha.2 with ⟨t, rfl⟩
        refine ⟨M - t, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
          by dsimp only; omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hsub : M * 3 - (M - j) * 3 = j * 3 := by omega
        simp only [P, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0), dvd_mul_left, ↓reduceIte,
          Nat.mul_div_cancel _ hp3.pos, hsub]
        rfl
    rw [hbij]
    have hdrop : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hdrop, Finset.sum_insert (by simp), zero_mul, hQ0, mul_zero, zero_add]
  have hLu2_0 : PowerSeries.coeff 0 (L_unit ^ 2) = 0 := by
    rw [sq, PowerSeries.coeff_mul]; simp [L_unit]
  have hLu3_0 : PowerSeries.coeff 0 (L_unit ^ 3) = 0 := by
    rw [pow_succ, PowerSeries.coeff_mul]; simp [L_unit]
  have hLu2_eq : ∀ j, PowerSeries.coeff (j * 3) (L_unit ^ 2) =
      ∑ a ∈ (Finset.range (3 * j)).filter (fun a => ¬ 3 ∣ a),
        (((3 * (-1 : ℤ) ^ a - 1 : ℤ) : ℚ) / (a : ℚ)) *
          (((3 * (-1 : ℤ) ^ (3 * j - a) - 1 : ℤ) : ℚ) / ((3 * j - a : ℕ) : ℚ)) := by
    intro j
    rw [mul_comm j 3, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a L_unit * PowerSeries.coeff b L_unit),
      Finset.sum_range_succ, Nat.sub_self]
    have h0 : PowerSeries.coeff 0 L_unit = 0 := by simp [L_unit]
    rw [h0, mul_zero, add_zero,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (3 * j)) (fun a => ¬ 3 ∣ a)]
    have hdvd0 : (∑ a ∈ (Finset.range (3 * j)).filter (fun a => ¬ ¬ 3 ∣ a),
        PowerSeries.coeff a L_unit * PowerSeries.coeff (3 * j - a) L_unit) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha; push Not at ha
      simp [L_unit, ha.2]
    rw [hdvd0, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha0 : a ≠ 0 := fun h => ha.2 (h ▸ dvd_zero 3)
    have hma0 : 3 * j - a ≠ 0 := by omega
    have hma_nd : ¬ 3 ∣ (3 * j - a) := fun hd =>
      ha.2 ((Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel ha.1.le]; exact dvd_mul_right 3 j))
    simp only [L_unit, PowerSeries.coeff_mk, ha0, ha.2, hma0, hma_nd, or_self, ↓reduceIte]
  have h12 : DivP 3 0 (1 / 2 : ℚ) := by
    simpa [one_div] using DivP.inv_nat (by decide : ¬ 3 ∣ 2) (by decide)
  have hpref2 : DivP 3 (2 * k + 2 * e)
      ((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) := by
    have hsq := hcN3.mul hp3 hcN3
    rw [← sq] at hsq
    exact (h12.mul hp3 hsq).mono (by omega)
  -- Common lemma: DivP 3 k on ((c + r) * (1 - c * N) * coeff M (X * (1-X)^(-2) * powZ g (c*N)))
  -- when e = 0, and DivP 3 (k - 1) unconditionally (even without (c+r)!)
  have hmain_div : DivP 3 (k + 2 * e)
      (((c + (r : ℤ) : ℤ) : ℚ) * ((1 - c * (N : ℤ) : ℤ) : ℚ) *
        PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
          powZ g_ps (c * (N : ℤ)))) ∨
      (1 ≤ e ∧ DivP 3 (k - 1)
        (((c + (r : ℤ) : ℤ) : ℚ) * ((1 - c * (N : ℤ) : ℤ) : ℚ) *
          PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
            powZ g_ps (c * (N : ℤ))))) := by
    rw [mul_assoc, deriv_g_over_one_sub_X c hM1, mul_add]
    obtain ⟨z1, hz1⟩ := coeff_inv_one_sub_mul_powZ_g_int (c * (N : ℤ)) M
    obtain ⟨z2, hz2⟩ := coeff_X_u1_u2_mul_powZ_g_int (c * (N : ℤ)) M
    have hterm2 : DivP 3 (k + e) (((c + (r : ℤ) : ℤ) : ℚ) *
        (((3 * c * (N : ℤ) : ℤ) : ℚ) * PowerSeries.coeff M
          (PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
            (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ * powZ g_ps (c * (N : ℤ))))) := by
      rw [hz2]
      have h3cN : ((3 * c * (N : ℤ) : ℤ) : ℚ) = ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      rw [h3cN]
      have h1 := (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 (hcN3.mul hp3 (DivP.int_zero 3 hp3 z2))
      exact h1.mono (by omega)
    by_cases he0 : e = 0
    · left
      rw [he0, mul_zero, add_zero]
      refine DivP.add hp3 ?_ (hterm2.mono (by omega))
      by_cases hn3 : 3 ∣ n
      · -- 3 | n => 3^k | N => 3^k | M
        have hNk : 3 ^ k ∣ N := by
          rcases hn3 with ⟨n', rfl⟩
          refine ⟨n', ?_⟩
          simp only [N]
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          ring
        have hMk : DivP 3 k (M : ℚ) := DivP.of_nat_dvd hp3 (dvd_mul_of_dvd_right hNk r)
        rw [hz1]
        have h1 := (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 (hMk.mul hp3 (DivP.int_zero 3 hp3 z1))
        exact h1.mono (by omega)
      · -- ¬ 3 | n and ¬ 3 | c.natAbs => use lucas_mod3!
        have hc3 : ¬ 3 ∣ c.natAbs := by
          intro hd
          have h1 := le_padicValNat_of_dvd hp3 (Int.natAbs_ne_zero.mpr _hc) (by rw [pow_one]; exact hd)
          omega
        have hluc := lucas_mod3 hc3 hn3 hr hk
        have hNd : DivP 3 (k - 1) (N : ℚ) := DivP.of_nat_dvd hp3 hN_dvd
        have hrew : ((c + (r : ℤ) : ℤ) : ℚ) *
            ((M : ℚ) * PowerSeries.coeff M ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
              powZ g_ps (c * (N : ℤ)))) =
            (N : ℚ) * (((c + (r : ℤ) : ℤ) : ℚ) * (r : ℚ) *
              PowerSeries.coeff (r * N) ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ *
                powZ g_ps (c * (N : ℤ)))) := by
          simp only [M]; push_cast; ring
        rw [hrew]
        exact (hNd.mul hp3 hluc).mono (by omega)
    · right
      refine ⟨by omega, DivP.add hp3 ?_ (hterm2.mono (by omega))⟩
      rw [hz1]
      have hMd : DivP 3 (k - 1) (M : ℚ) := DivP.of_nat_dvd hp3 hM_dvd
      have h1 := (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 (hMd.mul hp3 (DivP.int_zero 3 hp3 z1))
      exact h1.mono (by omega)
  refine DivP.add hp3 ?_ ?_
  · -- Combined d = 2 and d = 3 terms
    have hL2 : L ^ 2 = PowerSeries.C (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) * L_unit ^ 2 := by
      dsimp only [L]; rw [mul_pow, ← map_pow]
    have hL3 : L ^ 3 = PowerSeries.C (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3) * L_unit ^ 3 := by
      dsimp only [L]; rw [mul_pow, ← map_pow]
    rw [hL2, hL3, mul_left_comm P (PowerSeries.C _), mul_left_comm P (PowerSeries.C _),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hexp_q, hexp_q,
      hconv_any (L_unit ^ 2) hLu2_0, hconv_any (L_unit ^ 3) hLu3_0]
    simp only [Nat.factorial_two, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat]
    by_cases hk1 : k = 1
    · -- Case k = 1: combine d = 2 and d = 3 modulo 3^(3 + e)
      subst hk1
      have hcomb23 : ((c + (r : ℤ) : ℤ) : ℚ) *
          ((2 : ℚ)⁻¹ * (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 *
              ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                PowerSeries.coeff (j * 3) (L_unit ^ 2)) +
            (6 : ℚ)⁻¹ * (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3 *
              ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                PowerSeries.coeff (j * 3) (L_unit ^ 3))) =
          ((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) *
            (((c + (r : ℤ) : ℤ) : ℚ) * ((1 - c * (N : ℤ) : ℤ) : ℚ) *
                PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
                  powZ g_ps (c * (N : ℤ))) +
              ((c + (r : ℤ) : ℤ) : ℚ) *
                ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                  ((PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ)) +
                    ((c * (N : ℤ) : ℤ) : ℚ) * (PowerSeries.coeff (j * 3) (L_unit ^ 3) + (j : ℚ)))) := by
        rw [coeff_X_mul_inv_one_sub_sq]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [hcomb23]
      have herr : DivP 3 1 (((c + (r : ℤ) : ℤ) : ℚ) *
          ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
            ((PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ)) +
              ((c * (N : ℤ) : ℤ) : ℚ) * (PowerSeries.coeff (j * 3) (L_unit ^ 3) + (j : ℚ)))) := by
        have hsum : DivP 3 1 (∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
            ((PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ)) +
              ((c * (N : ℤ) : ℤ) : ℚ) * (PowerSeries.coeff (j * 3) (L_unit ^ 3) + (j : ℚ)))) := by
          refine DivP.sum hp3 _ _ fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (M - j)
          rw [hz]
          have h2d : DivP 3 1 (PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ)) := by
            rw [hLu2_eq j]; exact (miracle_sum_p3 hj.1).mono (by omega)
          have h3d : DivP 3 1 (PowerSeries.coeff (j * 3) (L_unit ^ 3) + (j : ℚ)) := by
            rw [mul_comm j 3]; exact L_unit_cube_mod3 hj.1
          have h3m : DivP 3 1 (((c * (N : ℤ) : ℤ) : ℚ) *
              (PowerSeries.coeff (j * 3) (L_unit ^ 3) + (j : ℚ))) := by
            simpa [zero_add] using (DivP.int_zero 3 hp3 (c * (N : ℤ))).mul hp3 h3d
          simpa [zero_add] using (DivP.int_zero 3 hp3 z).mul hp3 (h2d.add hp3 h3m)
        simpa [zero_add] using (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 hsum
      rcases hmain_div with hm_ok | ⟨he1, hm_ok⟩
      · have htot := hpref2.mul hp3 ((hm_ok.mono (by omega : 1 ≤ 1 + 2 * e)).add hp3 herr)
        exact htot.mono (by omega)
      · have htot := hpref2.mul hp3 (hm_ok.add hp3 (herr.mono (by omega : 0 ≤ 1)))
        exact htot.mono (by omega)
    · -- Case 2 <= k: handle d = 2 and d = 3 separately!
      have hk2 : 2 ≤ k := by omega
      rw [mul_add]
      refine DivP.add hp3 ?_ ?_
      · -- d = 2 term for k >= 2
        have h2split : ((c + (r : ℤ) : ℤ) : ℚ) *
            ((2 : ℚ)⁻¹ * (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 *
              ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                PowerSeries.coeff (j * 3) (L_unit ^ 2))) =
            ((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) *
              (((c + (r : ℤ) : ℤ) : ℚ) *
                PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
                  powZ g_ps (c * (N : ℤ)))) +
            ((c + (r : ℤ) : ℤ) : ℚ) *
              (((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) *
                ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                  (PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ))) := by
          rw [coeff_X_mul_inv_one_sub_sq]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2split]
        refine DivP.add hp3 ?_ ?_
        · -- Main part: divide by (1 - c * N), which is coprime to 3 since 3 | N!
          have h3N : 3 ∣ N := dvd_trans (dvd_pow_self 3 (by omega : k - 1 ≠ 0)) hN_dvd
          have h1cN_nd : ¬ 3 ∣ (1 - c * (N : ℤ)).natAbs := by
            intro hd
            have h1 : (3 : ℤ) ∣ (1 - c * (N : ℤ)) := Int.natCast_dvd.mpr hd
            have h2 : (3 : ℤ) ∣ (c * (N : ℤ)) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h3N) c
            have h3 : (3 : ℤ) ∣ 1 := by
              have := dvd_add h1 h2; rwa [sub_add_cancel] at this
            omega
          have h1cN_ne : (1 - c * (N : ℤ) : ℤ) ≠ 0 := fun h => h1cN_nd (h ▸ dvd_zero 3)
          have h1cN_val : padicValNat 3 (1 - c * (N : ℤ)).natAbs = 0 :=
            padicValNat.eq_zero_of_not_dvd h1cN_nd
          have hdiv_rew : ((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) *
              (((c + (r : ℤ) : ℤ) : ℚ) *
                PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
                  powZ g_ps (c * (N : ℤ)))) =
              (((1 / 2 : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2) *
                (((c + (r : ℤ) : ℤ) : ℚ) * ((1 - c * (N : ℤ) : ℤ) : ℚ) *
                  PowerSeries.coeff M (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2 *
                    powZ g_ps (c * (N : ℤ))))) /
              ((1 - c * (N : ℤ) : ℤ) : ℚ) := by
            have hne_q : ((1 - c * (N : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h1cN_ne
            field_simp
          rw [hdiv_rew]
          refine DivP.div_int_of_padic hp3 h1cN_ne ?_ (by omega : padicValNat 3 (1 - c * (N : ℤ)).natAbs ≤ 0)
          rcases hmain_div with hm_ok | ⟨he1, hm_ok⟩
          · exact (hpref2.mul hp3 hm_ok).mono (by omega)
          · exact (hpref2.mul hp3 hm_ok).mono (by omega)
        · -- Error part of d = 2: same as p >= 5!
          have herr_k : DivP 3 k (∑ j ∈ Finset.Icc 1 M,
              PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                (PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ))) := by
            refine DivP.sum hp3 _ _ fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            set t := padicValNat 3 j
            have hL2_div : DivP 3 (t + 1) (PowerSeries.coeff (j * 3) (L_unit ^ 2) - (j : ℚ)) := by
              rw [hLu2_eq j]; exact miracle_sum_p3 hj.1
            by_cases ht : k - 1 ≤ t
            · obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (M - j)
              rw [hz]
              exact ((DivP.int_zero 3 hp3 z).mul hp3 hL2_div).mono (by omega)
            · have ht_lt : t < k - 1 := by omega
              have hMj_pos : 1 ≤ M - j := by
                by_contra h0
                have hMj : j = M := by omega
                have h1 := le_padicValNat_of_dvd hp3 (by omega) (hMj ▸ hM_dvd)
                omega
              have hMj_val : padicValNat 3 (M - j) ≤ t := by
                by_contra hgt
                have h1 : 3 ^ (t + 1) ∣ M - j :=
                  dvd_trans (Nat.pow_dvd_pow 3 (by omega)) pow_padicValNat_dvd
                have h2 : 3 ^ (t + 1) ∣ M :=
                  dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hM_dvd
                have h3 : 3 ^ (t + 1) ∣ j := by
                  have := Nat.dvd_sub h2 h1
                  rwa [Nat.sub_sub_self hj.2] at this
                have h4 := le_padicValNat_of_dvd hp3 (by omega) h3
                omega
              have hcN_dvd : 3 ^ (k - 1) ∣ (c * (N : ℤ)).natAbs := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact dvd_mul_of_dvd_right hN_dvd _
              have hg_div : DivP 3 (k - 1 - t) (PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ)))) :=
                (coeff_powZ_g_divP hp3 hMj_pos hcN_dvd).mono (by omega)
              exact (hg_div.mul hp3 hL2_div).mono (by omega)
          have hprod := (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 (hpref2.mul hp3 herr_k)
          exact hprod.mono (by omega)
      · -- d = 3 term for k >= 2: prefactor has 3k + 3e - 1, every j term has DivP 3 1!
        have hpref3 : DivP 3 (3 * k + 3 * e - 1)
            ((6 : ℚ)⁻¹ * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3) := by
          have hcub : DivP 3 (3 * k + 3 * e) (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3) := by
            have h := (hcN3.mul hp3 hcN3).mul hp3 hcN3
            rw [show ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) *
              ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) = ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3 by ring] at h
            exact h.mono (by omega)
          rw [inv_mul_eq_div]
          have hv6 : padicValNat 3 6 = 1 := by
            rw [show (6 : ℕ) = 3 * 2 by rfl, padicValNat.mul (by decide) (by decide),
              padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]
          exact DivP.div_nat_of_padic hp3 (by decide : (6 : ℕ) ≠ 0)
            (hcub.mono (by omega : (3 * k + 3 * e - 1) + 1 ≤ 3 * k + 3 * e)) (by rw [hv6])
        have hsum3 : DivP 3 1 (∑ j ∈ Finset.Icc 1 M,
            PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
              PowerSeries.coeff (j * 3) (L_unit ^ 3)) := by
          refine DivP.sum hp3 _ _ fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          by_cases h3j : 3 ∣ j
          · obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (M - j)
            rw [hz]
            have hLu3 : DivP 3 1 (PowerSeries.coeff (j * 3) (L_unit ^ 3)) := by
              have h1 := L_unit_cube_mod3 hj.1
              have h2 : DivP 3 1 (j : ℚ) := DivP.of_nat_dvd hp3 (by simpa using h3j)
              have h3 := h1.sub hp3 h2
              rw [add_sub_cancel_right, mul_comm 3 j] at h3
              exact h3
            simpa [zero_add] using (DivP.int_zero 3 hp3 z).mul hp3 hLu3
          · have hMj_pos : 1 ≤ M - j := by
              by_contra h0
              have hMj : j = M := by omega
              exact h3j (dvd_trans (dvd_pow_self 3 (by omega : k - 1 ≠ 0)) (hMj ▸ hM_dvd))
            have hMj_nd : ¬ 3 ∣ (M - j) := by
              intro hd
              apply h3j
              have h3M : 3 ∣ M := dvd_trans (dvd_pow_self 3 (by omega : k - 1 ≠ 0)) hM_dvd
              have h1 : 3 ∣ (M - j) + j := by rw [Nat.sub_add_cancel hj.2]; exact h3M
              exact (Nat.dvd_add_right hd).mp h1
            have hMj_val : padicValNat 3 (M - j) = 0 := padicValNat.eq_zero_of_not_dvd hMj_nd
            have hcN_dvd : 3 ^ (k - 1) ∣ (c * (N : ℤ)).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact dvd_mul_of_dvd_right hN_dvd _
            have hg_div : DivP 3 1 (PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ)))) :=
              (coeff_powZ_g_divP hp3 hMj_pos hcN_dvd).mono (by omega)
            have hLu3_0 : DivP 3 0 (PowerSeries.coeff (j * 3) (L_unit ^ 3)) := by
              have hL0' : ∀ m, DivP 3 0 (PowerSeries.coeff m L_unit) := by
                intro m
                simp only [L_unit, PowerSeries.coeff_mk]
                split_ifs with hm
                · exact DivP.zero 3 0 hp3
                · push Not at hm
                  rw [div_eq_mul_inv]
                  have h1 : DivP 3 0 (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ)) := DivP.int_zero 3 hp3 _
                  simpa using h1.mul hp3 (DivP.inv_nat hm.2 (Nat.pos_of_ne_zero hm.1))
              simpa using coeff_pow_divP hp3 L_unit hL0' 3 (j * 3)
            simpa [add_zero] using hg_div.mul hp3 hLu3_0
        have hrew3 : ((c + (r : ℤ) : ℤ) : ℚ) *
            ((6 : ℚ)⁻¹ * (((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3 *
              ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                PowerSeries.coeff (j * 3) (L_unit ^ 3))) =
            ((c + (r : ℤ) : ℤ) : ℚ) *
              (((6 : ℚ)⁻¹ * ((c * ((N * 3 : ℕ) : ℤ) : ℤ) : ℚ) ^ 3) *
                ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (powZ g_ps (c * (N : ℤ))) *
                  PowerSeries.coeff (j * 3) (L_unit ^ 3)) := by ring
        rw [hrew3]
        have hprod := (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 (hpref3.mul hp3 hsum3)
        exact hprod.mono (by omega)
  · -- d >= 4 terms: v_3(d!) <= (d - 1) / 2, so d*(k+e) - (d-1)/2 >= 3k + e!
    have hL_div : ∀ m, DivP 3 (k + e) (PowerSeries.coeff m L) := by
      intro m
      dsimp only [L, L_unit]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      split_ifs with hm
      · rw [mul_zero]; exact DivP.zero 3 _ hp3
      · push Not at hm
        have h2m : DivP 3 0 (((3 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ)) := DivP.int_zero 3 hp3 _
        have hinv : DivP 3 0 ((m : ℚ)⁻¹) := DivP.inv_nat hm.2 (Nat.pos_of_ne_zero hm.1)
        rw [div_eq_mul_inv, ← mul_assoc]
        simpa [add_zero] using (hcN3.mul hp3 h2m).mul hp3 hinv
    have hsum4 : DivP 3 (3 * k + e) (∑ d ∈ Finset.Ico 4 (M * 3 + 1),
        PowerSeries.coeff d (PowerSeries.exp ℚ) * PowerSeries.coeff (M * 3) (P * L ^ d)) := by
      refine DivP.sum hp3 _ _ fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      rw [hexp_q, inv_mul_eq_div]
      have hPLd : DivP 3 (d * (k + e)) (PowerSeries.coeff (M * 3) (P * L ^ d)) := by
        rw [PowerSeries.coeff_mul]
        refine DivP.sum hp3 _ _ fun x _ => ?_
        have hPx : DivP 3 0 (PowerSeries.coeff x.1 P) := by
          simp only [P, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0)]
          split_ifs
          · obtain ⟨z, hz⟩ := coeff_powZ_g_int (c * (N : ℤ)) (x.1 / 3)
            simpa [hz] using DivP.int_zero 3 hp3 z
          · exact DivP.zero 3 0 hp3
        simpa [zero_add] using hPx.mul hp3 (coeff_pow_divP hp3 L hL_div d x.2)
      have hfac_le : padicValNat 3 d.factorial ≤ (d - 1) / 2 := by
        have hlt : d < 3 ^ (d + 1) := lt_trans (Nat.lt_succ_self d) (Nat.lt_pow_self (by decide))
        have hlog : Nat.log 3 d < d + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
        have h1 : padicValNat 3 d.factorial = ∑ i ∈ Finset.Ico 1 (d + 1), d / 3 ^ i :=
          padicValNat_factorial hlog
        have hgeom : ∀ m : ℕ, (2 : ℚ) * (∑ i ∈ Finset.Ico 1 (m + 1), ((3 : ℚ) ^ i)⁻¹) =
            1 - ((3 : ℚ) ^ m)⁻¹ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, ih, pow_succ]
              have h3m_ne : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
              field_simp; ring
        have hq_lt : (2 : ℚ) * (padicValNat 3 d.factorial : ℚ) < (d : ℚ) := by
          rw [h1, Nat.cast_sum]
          have hsum_le : (∑ i ∈ Finset.Ico 1 (d + 1), ((d / 3 ^ i : ℕ) : ℚ)) ≤
              (d : ℚ) * ∑ i ∈ Finset.Ico 1 (d + 1), ((3 : ℚ) ^ i)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← div_eq_mul_inv]
            simpa [Nat.cast_pow] using (Nat.cast_div_le (α := ℚ) (m := d) (n := 3 ^ i))
          calc (2 : ℚ) * (∑ i ∈ Finset.Ico 1 (d + 1), ((d / 3 ^ i : ℕ) : ℚ))
              ≤ (2 : ℚ) * ((d : ℚ) * ∑ i ∈ Finset.Ico 1 (d + 1), ((3 : ℚ) ^ i)⁻¹) :=
                mul_le_mul_of_nonneg_left hsum_le (by norm_num)
            _ = (d : ℚ) * ((2 : ℚ) * ∑ i ∈ Finset.Ico 1 (d + 1), ((3 : ℚ) ^ i)⁻¹) := by ring
            _ = (d : ℚ) * (1 - ((3 : ℚ) ^ d)⁻¹) := by rw [hgeom d]
            _ < (d : ℚ) * 1 := by
                have hpos : (0 : ℚ) < ((3 : ℚ) ^ d)⁻¹ := by positivity
                have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
                nlinarith
            _ = (d : ℚ) := mul_one _
        have hnat_lt : 2 * padicValNat 3 d.factorial < d := by exact_mod_cast hq_lt
        have h2_le : padicValNat 3 d.factorial * 2 ≤ d - 1 := by omega
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2_le
      have hexp : 3 * k + e + (d - 1) / 2 ≤ d * (k + e) := by
        have hv1 : 1 ≤ k + e := by omega
        have hd4 : 4 ≤ d := hd.1
        have hlin : d - 3 ≤ (d - 3) * (k + e) := Nat.le_mul_of_pos_right _ hv1
        have hmul : d * (k + e) = (d - 3) * (k + e) + 3 * (k + e) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ d)]
        omega
      exact DivP.div_nat_of_padic hp3 (Nat.factorial_ne_zero d) (hPLd.mono hexp) hfac_le
    simpa [zero_add] using (DivP.int_zero 3 hp3 (c + (r : ℤ))).mul hp3 hsum4

/-! ### Part 6: Parametrization and Integrality of A, and Main Proof -/

private noncomputable def x_ps : PowerSeries ℚ := PowerSeries.X * g_ps

private lemma A_eq_rearranged (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3) :
    A = 1 + PowerSeries.X * (3 * A + 3 * PowerSeries.X * A ^ 2 +
      PowerSeries.X ^ 2 * A ^ 3 + A ^ 2) := by
  linear_combination hA

private lemma constantCoeff_A_eq_one (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3) :
    PowerSeries.constantCoeff A = 1 := by
  have hc := congrArg PowerSeries.constantCoeff hA
  simp at hc
  exact hc

private lemma A_coeff_int (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3) :
    ∀ n, ∃ z : ℤ, PowerSeries.coeff n A = (z : ℚ) := by
  have hrec := A_eq_rearranged A hA
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hprod_int : ∀ (F G : PowerSeries ℚ) (m : ℕ),
          (∀ j ≤ m, ∃ z : ℤ, PowerSeries.coeff j F = (z : ℚ)) →
          (∀ j ≤ m, ∃ z : ℤ, PowerSeries.coeff j G = (z : ℚ)) →
          ∃ z : ℤ, PowerSeries.coeff m (F * G) = (z : ℚ) := by
        intro F G m hF hG
        rw [PowerSeries.coeff_mul]
        have hsum : ∀ s : Finset (ℕ × ℕ),
            (∀ x ∈ s, ∃ z : ℤ, PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G = (z : ℚ)) →
            ∃ z : ℤ, (∑ x ∈ s, PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) = (z : ℚ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | insert a s ha ihs =>
              intro hall
              obtain ⟨z1, hz1⟩ := hall a (Finset.mem_insert_self a s)
              obtain ⟨z2, hz2⟩ := ihs fun x hx => hall x (Finset.mem_insert_of_mem hx)
              exact ⟨z1 + z2, by rw [Finset.sum_insert ha, hz1, hz2]; push_cast; rfl⟩
        refine hsum _ fun x hx => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        obtain ⟨z1, hz1⟩ := hF x.1 (by omega)
        obtain ⟨z2, hz2⟩ := hG x.2 (by omega)
        exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; rfl⟩
      cases n with
      | zero =>
          exact ⟨1, by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_A_eq_one A hA]; rfl⟩
      | succ n =>
          have h1 := congrArg (PowerSeries.coeff (n + 1)) hrec
          rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add] at h1
          have hX : PowerSeries.coeff (n + 1) (PowerSeries.X * (3 * A + 3 * PowerSeries.X * A ^ 2 +
              PowerSeries.X ^ 2 * A ^ 3 + A ^ 2)) =
              PowerSeries.coeff n (3 * A + 3 * PowerSeries.X * A ^ 2 +
                PowerSeries.X ^ 2 * A ^ 3 + A ^ 2) := by
            conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
            rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
          rw [h1, hX, map_add, map_add, map_add]
          have hA_le : ∀ j ≤ n, ∃ z : ℤ, PowerSeries.coeff j A = (z : ℚ) :=
            fun j hj => ih j (by omega)
          have hA2_le : ∀ j ≤ n, ∃ z : ℤ, PowerSeries.coeff j (A ^ 2) = (z : ℚ) := by
            intro j hj; rw [sq]; exact hprod_int A A j (fun i hi => hA_le i (by omega))
              (fun i hi => hA_le i (by omega))
          have hA3_le : ∀ j ≤ n, ∃ z : ℤ, PowerSeries.coeff j (A ^ 3) = (z : ℚ) := by
            intro j hj; rw [pow_succ]; exact hprod_int (A ^ 2) A j
              (fun i hi => hA2_le i (by omega)) (fun i hi => hA_le i (by omega))
          have ht1 : ∃ z : ℤ, PowerSeries.coeff n (3 * A) = (z : ℚ) := by
            obtain ⟨z, hz⟩ := hA_le n (le_refl n)
            rw [show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) from (map_ofNat PowerSeries.C 3).symm,
              PowerSeries.coeff_C_mul, hz]
            exact ⟨3 * z, by push_cast; rfl⟩
          have ht2 : ∃ z : ℤ, PowerSeries.coeff n (3 * PowerSeries.X * A ^ 2) = (z : ℚ) := by
            have hX2 : PowerSeries.coeff n (3 * PowerSeries.X * A ^ 2) =
                3 * (if 1 ≤ n then PowerSeries.coeff (n - 1) (A ^ 2) else 0) := by
              rw [show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) from (map_ofNat PowerSeries.C 3).symm,
                mul_assoc, PowerSeries.coeff_C_mul]
              conv_lhs => arg 2; arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
              rw [PowerSeries.coeff_X_pow_mul']
            rw [hX2]
            split_ifs with hle
            · obtain ⟨z, hz⟩ := hA2_le (n - 1) (by omega)
              rw [hz]; exact ⟨3 * z, by push_cast; rfl⟩
            · exact ⟨0, by simp⟩
          have ht3 : ∃ z : ℤ, PowerSeries.coeff n (PowerSeries.X ^ 2 * A ^ 3) = (z : ℚ) := by
            rw [PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · exact hA3_le (n - 2) (by omega)
            · exact ⟨0, by simp⟩
          have ht4 : ∃ z : ℤ, PowerSeries.coeff n (A ^ 2) = (z : ℚ) := hA2_le n (le_refl n)
          obtain ⟨z1, hz1⟩ := ht1
          obtain ⟨z2, hz2⟩ := ht2
          obtain ⟨z3, hz3⟩ := ht3
          obtain ⟨z4, hz4⟩ := ht4
          exact ⟨z1 + z2 + z3 + z4, by rw [hz1, hz2, hz3, hz4]; push_cast; ring⟩

private lemma b_is_int (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3)
    (r : ℕ) (s : ℤ) (m : ℕ) :
    ∃ z : ℤ, b A r s m = (z : ℚ) := by
  have hint := A_coeff_int A hA
  let A_int : PowerSeries ℤ := PowerSeries.mk fun k => Classical.choose (hint k)
  have hA_map : PowerSeries.map (Int.castRingHom ℚ) A_int = A := by
    ext k
    rw [PowerSeries.coeff_map]
    dsimp only [A_int]
    rw [PowerSeries.coeff_mk]
    exact (Classical.choose_spec (hint k)).symm
  have hA_int1 : PowerSeries.constantCoeff A_int = 1 := by
    have hc := congrArg PowerSeries.constantCoeff hA_map
    rw [constantCoeff_A_eq_one A hA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    simp only [Int.coe_castRingHom] at hc
    exact_mod_cast hc
  have hAinv_map : PowerSeries.map (Int.castRingHom ℚ) (A_int.invOfUnit 1) = A⁻¹ := by
    have hm_int : A_int * A_int.invOfUnit 1 = 1 :=
      PowerSeries.mul_invOfUnit A_int 1 (by simpa using hA_int1)
    have hm_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm_int
    rw [map_mul, hA_map, map_one] at hm_q
    have hq := PowerSeries.mul_inv_cancel A (by rw [constantCoeff_A_eq_one A hA]; exact one_ne_zero)
    calc PowerSeries.map (Int.castRingHom ℚ) (A_int.invOfUnit 1)
        = (A⁻¹ * A) * PowerSeries.map (Int.castRingHom ℚ) (A_int.invOfUnit 1) := by
            rw [mul_comm A⁻¹, hq, one_mul]
      _ = A⁻¹ * (A * PowerSeries.map (Int.castRingHom ℚ) (A_int.invOfUnit 1)) := by ring
      _ = A⁻¹ := by rw [hm_q, mul_one]
  unfold b zpowMul
  split_ifs with hs
  · refine ⟨PowerSeries.coeff (r * m) (A_int ^ (s.toNat * m)), ?_⟩
    have hm : PowerSeries.map (Int.castRingHom ℚ) (A_int ^ (s.toNat * m)) = A ^ (s.toNat * m) := by
      rw [map_pow, hA_map]
    rw [← hm, PowerSeries.coeff_map]; rfl
  · refine ⟨PowerSeries.coeff (r * m) ((A_int.invOfUnit 1) ^ (s.natAbs * m)), ?_⟩
    have hm : PowerSeries.map (Int.castRingHom ℚ) ((A_int.invOfUnit 1) ^ (s.natAbs * m)) =
        A⁻¹ ^ (s.natAbs * m) := by
      rw [map_pow, hAinv_map]
    rw [← hm, PowerSeries.coeff_map]; rfl

private lemma A_subst_x_ps (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3) :
    A.subst x_ps = g_ps⁻¹ := by
  have hx0 : PowerSeries.constantCoeff x_ps = 0 := by simp [x_ps]
  have hx : PowerSeries.HasSubst x_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [constantCoeff_g_ps]; exact one_ne_zero
  have hg_inv := PowerSeries.mul_inv_cancel g_ps hg_ne
  have hu_inv : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hm_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  set U := A.subst x_ps
  have heqU : U = 1 + PowerSeries.X * (3 * g_ps * U + 3 * PowerSeries.X * g_ps ^ 2 * U ^ 2 +
      PowerSeries.X ^ 2 * g_ps ^ 3 * U ^ 3 + g_ps * U ^ 2) := by
    have h1 := congrArg (PowerSeries.subst x_ps) (A_eq_rearranged A hA)
    have hsub1 : (1 : PowerSeries ℚ).subst x_ps = 1 := by
      simpa using PowerSeries.subst_C (a := x_ps) (1 : ℚ)
    have hsub3 : (3 : PowerSeries ℚ).subst x_ps = 3 := by
      simpa [map_ofNat] using PowerSeries.subst_C (a := x_ps) (3 : ℚ)
    simp only [PowerSeries.subst_add hx, PowerSeries.subst_mul hx, PowerSeries.subst_pow hx,
      PowerSeries.subst_X hx, hsub1, hsub3] at h1
    conv_lhs => dsimp only [U]; rw [h1]
    dsimp only [U, x_ps]; ring
  have heqG : g_ps⁻¹ = 1 + PowerSeries.X * (3 * g_ps * g_ps⁻¹ + 3 * PowerSeries.X * g_ps ^ 2 * (g_ps⁻¹) ^ 2 +
      PowerSeries.X ^ 2 * g_ps ^ 3 * (g_ps⁻¹) ^ 3 + g_ps * (g_ps⁻¹) ^ 2) := by
    have hginv_rat : g_ps⁻¹ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3 := by
      have hmul : g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) = 1 := by
        dsimp only [g_ps]
        calc (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 3 *
                ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)
            = ((1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) *
                ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹) ^ 3 := by
                  rw [mul_pow]; ring
          _ = 1 := by rw [hm_inv, hu_inv, one_pow, mul_one]
      calc g_ps⁻¹ = g_ps⁻¹ * (g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3)) := by
              rw [hmul, mul_one]
        _ = (g_ps * g_ps⁻¹) * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3) := by ring
        _ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 3 := by rw [hg_inv, one_mul]
    have hbase : g_ps⁻¹ * (1 - PowerSeries.X) = (1 + PowerSeries.X) ^ 3 := by
      rw [hginv_rat]
      calc (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * (1 + PowerSeries.X) ^ 3 * (1 - PowerSeries.X)
          = (1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by ring
        _ = (1 + PowerSeries.X) ^ 3 := by rw [hm_inv, mul_one]
    have h1 : g_ps * g_ps⁻¹ = 1 := hg_inv
    have h2 : g_ps ^ 2 * (g_ps⁻¹) ^ 2 = 1 := by rw [← mul_pow, hg_inv, one_pow]
    have h3 : g_ps ^ 3 * (g_ps⁻¹) ^ 3 = 1 := by rw [← mul_pow, hg_inv, one_pow]
    have h4 : g_ps * (g_ps⁻¹) ^ 2 = g_ps⁻¹ := by
      calc g_ps * (g_ps⁻¹) ^ 2 = (g_ps * g_ps⁻¹) * g_ps⁻¹ := by ring
        _ = g_ps⁻¹ := by rw [hg_inv, one_mul]
    calc g_ps⁻¹ = g_ps⁻¹ * (1 - PowerSeries.X) + PowerSeries.X * g_ps⁻¹ := by ring
      _ = (1 + PowerSeries.X) ^ 3 + PowerSeries.X * g_ps⁻¹ := by rw [hbase]
      _ = 1 + PowerSeries.X * (3 * 1 + 3 * PowerSeries.X * 1 + PowerSeries.X ^ 2 * 1 + g_ps⁻¹) := by ring
      _ = 1 + PowerSeries.X * (3 * (g_ps * g_ps⁻¹) + 3 * PowerSeries.X * (g_ps ^ 2 * (g_ps⁻¹) ^ 2) +
            PowerSeries.X ^ 2 * (g_ps ^ 3 * (g_ps⁻¹) ^ 3) + (g_ps * (g_ps⁻¹) ^ 2)) := by
              rw [h1, h2, h3, h4]
      _ = 1 + PowerSeries.X * (3 * g_ps * g_ps⁻¹ + 3 * PowerSeries.X * g_ps ^ 2 * (g_ps⁻¹) ^ 2 +
            PowerSeries.X ^ 2 * g_ps ^ 3 * (g_ps⁻¹) ^ 3 + g_ps * (g_ps⁻¹) ^ 2) := by ring
  -- Uniqueness by strong induction on coefficient n
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hmul_eq : ∀ (F G1 G2 : PowerSeries ℚ) (m : ℕ),
          (∀ j ≤ m, PowerSeries.coeff j G1 = PowerSeries.coeff j G2) →
          PowerSeries.coeff m (F * G1) = PowerSeries.coeff m (F * G2) := by
        intro F G1 G2 m hG
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        rw [hG ab.2 (by omega)]
      have hpow_eq : ∀ (k m : ℕ), (∀ j ≤ m, PowerSeries.coeff j U = PowerSeries.coeff j g_ps⁻¹) →
          PowerSeries.coeff m (U ^ k) = PowerSeries.coeff m ((g_ps⁻¹) ^ k) := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
            intro m hU
            rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun ab hab => ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hab
            rw [ihk ab.1 (fun j hj => hU j (by omega)), hU ab.2 (by omega)]
      have h1 := congrArg (PowerSeries.coeff n) heqU
      have h2 := congrArg (PowerSeries.coeff n) heqG
      rw [h1, h2, map_add, map_add]
      congr 1
      conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      conv_rhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hn1
      · have hU_lt : ∀ j ≤ n - 1, PowerSeries.coeff j U = PowerSeries.coeff j g_ps⁻¹ :=
          fun j hj => ih j (by omega)
        rw [map_add, map_add, map_add, map_add, map_add, map_add]
        congr 1
        · congr 1
          · congr 1
            · exact hmul_eq (3 * g_ps) U g_ps⁻¹ (n - 1) hU_lt
            · exact hmul_eq (3 * PowerSeries.X * g_ps ^ 2) (U ^ 2) ((g_ps⁻¹) ^ 2) (n - 1)
                (fun j hj => hpow_eq 2 j (fun i hi => hU_lt i (by omega)))
          · exact hmul_eq (PowerSeries.X ^ 2 * g_ps ^ 3) (U ^ 3) ((g_ps⁻¹) ^ 3) (n - 1)
              (fun j hj => hpow_eq 3 j (fun i hi => hU_lt i (by omega)))
        · exact hmul_eq g_ps (U ^ 2) ((g_ps⁻¹) ^ 2) (n - 1)
            (fun j hj => hpow_eq 2 j (fun i hi => hU_lt i (by omega)))
      · rfl

private lemma zpowMul_eq_powZ (A : PowerSeries ℚ) (s : ℤ) (m : ℕ) :
    zpowMul A s m = powZ A (s * (m : ℤ)) := by
  unfold zpowMul
  split_ifs with hs
  · have h : s * (m : ℤ) = Int.ofNat (s.toNat * m) := by
      simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hs]
    rw [h, powZ]
  · cases m with
    | zero => simp [powZ]
    | succ m' =>
        have hs_pos : 1 ≤ s.natAbs := by omega
        have h1 : 1 ≤ s.natAbs * (m' + 1) := Nat.mul_pos hs_pos (by omega)
        have h : s * ((m' + 1 : ℕ) : ℤ) = Int.negSucc (s.natAbs * (m' + 1) - 1) := by
          rw [Int.negSucc_eq]
          have hsn : s = -(s.natAbs : ℤ) := by omega
          have hz : (((s.natAbs * (m' + 1) - 1 : ℕ) : ℤ) + 1) =
              (s.natAbs : ℤ) * ((m' + 1 : ℕ) : ℤ) := by
            exact_mod_cast Nat.sub_add_cancel h1
          calc s * ((m' + 1 : ℕ) : ℤ)
              = -(s.natAbs : ℤ) * ((m' + 1 : ℕ) : ℤ) := by conv_lhs => rw [hsn]
            _ = -((((s.natAbs * (m' + 1) - 1 : ℕ) : ℤ) + 1)) := by linarith
        rw [h, powZ, Nat.sub_add_cancel h1]

private lemma b_eq_coeff_powZ_g (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3)
    {r m : ℕ} {s : ℤ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hne : (r : ℤ) + s ≠ 0) :
    (((r : ℤ) + s : ℤ) : ℚ) * b A r s m =
      (s : ℚ) * PowerSeries.coeff (r * m) (powZ g_ps (-((r : ℤ) + s) * (m : ℤ))) := by
  have hg1 := constantCoeff_g_ps
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hx0 : PowerSeries.constantCoeff x_ps = 0 := by simp [x_ps]
  have hx : PowerSeries.HasSubst x_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hA_ne : PowerSeries.constantCoeff A ≠ 0 := by
    rw [constantCoeff_A_eq_one A hA]; exact one_ne_zero
  rw [b, zpowMul_eq_powZ]
  have hlag := lagrange_deriv_eq g_ps (powZ A (s * (m : ℤ))) hg1 (Nat.mul_pos hr hm)
  have hsub : (powZ A (s * (m : ℤ))).subst (PowerSeries.X * g_ps) = powZ g_ps (-(s * (m : ℤ))) := by
    change (powZ A (s * (m : ℤ))).subst x_ps = _
    rw [powZ_subst A x_ps hA_ne hx hx0, A_subst_x_ps A hA, ← powZ_neg_one g_ps,
      ← powZ_mul_int g_ps hg_ne (-1) (s * (m : ℤ))]
    congr 1; ring
  rw [hsub] at hlag
  have hinv_g : (g_ps⁻¹) ^ (r * m) = powZ g_ps (-((r : ℤ) * (m : ℤ))) := by
    rw [← powZ_neg_one g_ps, ← powZ_ofNat _ (r * m), ← powZ_mul_int g_ps hg_ne (-1) ((r * m : ℕ) : ℤ)]
    congr 1; push_cast; ring
  rw [hinv_g, derivative_powZ g_ps hg_ne] at hlag
  have hcombine : PowerSeries.C ((-(s * (m : ℤ)) : ℤ) : ℚ) * powZ g_ps (-(s * (m : ℤ)) - 1) *
        PowerSeries.derivative ℚ g_ps * powZ g_ps (-((r : ℤ) * (m : ℤ))) =
      PowerSeries.C ((s : ℚ) / (((r : ℤ) + s : ℤ) : ℚ)) *
        PowerSeries.derivative ℚ (powZ g_ps (-((r : ℤ) + s) * (m : ℤ))) := by
    rw [derivative_powZ g_ps hg_ne]
    have hne_q : ((r : ℚ) + (s : ℚ)) ≠ 0 := by exact_mod_cast hne
    have hc : PowerSeries.C ((s : ℚ) / (((r : ℤ) + s : ℤ) : ℚ)) *
        PowerSeries.C ((-((r : ℤ) + s) * (m : ℤ) : ℤ) : ℚ) =
        PowerSeries.C ((-(s * (m : ℤ)) : ℤ) : ℚ) := by
      rw [← map_mul]; congr 1; push_cast; field_simp
    have hp : powZ g_ps (-(s * (m : ℤ)) - 1) * powZ g_ps (-((r : ℤ) * (m : ℤ))) =
        powZ g_ps (-((r : ℤ) + s) * (m : ℤ) - 1) := by
      rw [← powZ_add g_ps hg_ne]; congr 1; ring
    calc PowerSeries.C ((-(s * (m : ℤ)) : ℤ) : ℚ) * powZ g_ps (-(s * (m : ℤ)) - 1) *
          PowerSeries.derivative ℚ g_ps * powZ g_ps (-((r : ℤ) * (m : ℤ)))
        = PowerSeries.C ((-(s * (m : ℤ)) : ℤ) : ℚ) *
            (powZ g_ps (-(s * (m : ℤ)) - 1) * powZ g_ps (-((r : ℤ) * (m : ℤ)))) *
            PowerSeries.derivative ℚ g_ps := by ring
      _ = (PowerSeries.C ((s : ℚ) / (((r : ℤ) + s : ℤ) : ℚ)) *
            PowerSeries.C ((-((r : ℤ) + s) * (m : ℤ) : ℤ) : ℚ)) *
            powZ g_ps (-((r : ℤ) + s) * (m : ℤ) - 1) * PowerSeries.derivative ℚ g_ps := by
              rw [hc, hp]
      _ = PowerSeries.C ((s : ℚ) / (((r : ℤ) + s : ℤ) : ℚ)) *
            (PowerSeries.C ((-((r : ℤ) + s) * (m : ℤ) : ℤ) : ℚ) *
              powZ g_ps (-((r : ℤ) + s) * (m : ℤ) - 1) * PowerSeries.derivative ℚ g_ps) := by ring
  have hcast : (((r * m - 1 : ℕ) : ℚ) + 1) = ((r * m : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos hr hm)
  rw [hcombine, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
    Nat.sub_add_cancel (Nat.mul_pos hr hm), hcast] at hlag
  have hrm_ne : ((r * m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr hm).ne'
  have hne_q : (((r : ℤ) + s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
  have hcancel : PowerSeries.coeff (r * m) (powZ A (s * (m : ℤ))) =
      (s : ℚ) / (((r : ℤ) + s : ℤ) : ℚ) *
        PowerSeries.coeff (r * m) (powZ g_ps (-((r : ℤ) + s) * (m : ℤ))) := by
    apply mul_left_cancel₀ hrm_ne
    linarith
  rw [hcancel]; field_simp

private lemma b_deg_eq (A : PowerSeries ℚ)
    (hA : A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3)
    {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    b A r (-(r : ℤ)) m = ((3 * (-1 : ℤ) ^ (r * m) - 1 : ℤ) : ℚ) := by
  have hg1 := constantCoeff_g_ps
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hx0 : PowerSeries.constantCoeff x_ps = 0 := by simp [x_ps]
  have hx : PowerSeries.HasSubst x_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hA_ne : PowerSeries.constantCoeff A ≠ 0 := by
    rw [constantCoeff_A_eq_one A hA]; exact one_ne_zero
  have hmul : g_ps * g_ps⁻¹ = 1 := PowerSeries.mul_inv_cancel g_ps hg_ne
  rw [b, zpowMul_eq_powZ, lagrange_coeff_eq g_ps _ hg1 (r * m)]
  have hsub : (powZ A (-(r : ℤ) * (m : ℤ))).subst (PowerSeries.X * g_ps) = g_ps ^ (r * m) := by
    change (powZ A _).subst x_ps = _
    rw [powZ_subst A x_ps hA_ne hx hx0, A_subst_x_ps A hA, ← powZ_neg_one g_ps,
      ← powZ_mul_int g_ps hg_ne (-1),
      show (-1 : ℤ) * (-(r : ℤ) * (m : ℤ)) = ((r * m : ℕ) : ℤ) by push_cast; ring, powZ_ofNat]
  rw [hsub]
  have hcancel : g_ps ^ (r * m) * PowerSeries.derivative ℚ (PowerSeries.X * g_ps) *
      (g_ps⁻¹) ^ (r * m + 1) =
      1 + PowerSeries.X * (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) := by
    have hpow : g_ps ^ (r * m) * (g_ps⁻¹) ^ (r * m + 1) = g_ps⁻¹ := by
      rw [pow_succ]
      calc g_ps ^ (r * m) * ((g_ps⁻¹) ^ (r * m) * g_ps⁻¹)
          = (g_ps * g_ps⁻¹) ^ (r * m) * g_ps⁻¹ := by rw [mul_pow]; ring
        _ = g_ps⁻¹ := by rw [hmul, one_pow, one_mul]
    calc g_ps ^ (r * m) * PowerSeries.derivative ℚ (PowerSeries.X * g_ps) * (g_ps⁻¹) ^ (r * m + 1)
        = PowerSeries.derivative ℚ (PowerSeries.X * g_ps) * (g_ps ^ (r * m) * (g_ps⁻¹) ^ (r * m + 1)) := by
            ring
      _ = PowerSeries.derivative ℚ (PowerSeries.X * g_ps) * g_ps⁻¹ := by rw [hpow]
      _ = (PowerSeries.X * PowerSeries.derivative ℚ g_ps + g_ps) * g_ps⁻¹ := by
            rw [(PowerSeries.derivative ℚ).leibniz, PowerSeries.derivative_X, smul_eq_mul,
              smul_eq_mul, mul_one]
      _ = (g_ps * g_ps⁻¹) + PowerSeries.X * (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) := by ring
      _ = 1 + PowerSeries.X * (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) := by rw [hmul]
  rw [hcancel, map_add, PowerSeries.coeff_one, if_neg (Nat.mul_pos hr hm).ne', zero_add,
    log_deriv_g_ps]
  conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
  rw [PowerSeries.coeff_X_pow_mul', if_pos (Nat.succ_le_of_lt (Nat.mul_pos hr hm)),
    PowerSeries.coeff_mk, Nat.sub_add_cancel (Nat.mul_pos hr hm)]

private theorem main_proof :
    ∀ A : PowerSeries ℚ, A * (1 - PowerSeries.X * A) = (1 + PowerSeries.X * A) ^ 3 →
      ∀ r : ℕ, 1 ≤ r → ∀ s : ℤ, ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
        ∃ z : ℤ, b A r s (n * p ^ k) - b A r s (n * p ^ (k - 1)) = (p : ℚ) ^ (3 * k) * z := by
  intro A hA r hr s p hp hp3 n hn k hk
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set N := n * p ^ (k - 1)
  have hNp_eq : n * p ^ k = N * p := by
    simp only [N]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hN_pos : 1 ≤ N := Nat.mul_pos hn (Nat.pow_pos hp.pos)
  have hNp_pos : 1 ≤ N * p := Nat.mul_pos hN_pos hp.pos
  rw [hNp_eq]
  -- Both b values are integers
  obtain ⟨z1, hz1⟩ := b_is_int A hA r s (N * p)
  obtain ⟨z2, hz2⟩ := b_is_int A hA r s N
  -- Suffices to show DivP p (3 * k) (b A r s (N * p) - b A r s N)
  suffices hdiv : DivP p (3 * k) (b A r s (N * p) - b A r s N) by
    have hdiff_z : b A r s (N * p) - b A r s N = ((z1 - z2 : ℤ) : ℚ) := by
      rw [hz1, hz2]; push_cast; rfl
    rw [hdiff_z] at hdiv ⊢
    rcases DivP.to_int_dvd hp hdiv with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    exact_mod_cast hq
  by_cases hdeg : (r : ℤ) + s = 0
  · -- Degenerate case s = -r: b(N*p) = b(N) since p is odd!
    have hs_eq : s = -(r : ℤ) := by omega
    subst hs_eq
    rw [b_deg_eq A hA hr hNp_pos, b_deg_eq A hA hr hN_pos]
    have hpar : (r * (N * p)) % 2 = (r * N) % 2 := by
      rw [← mul_assoc, Nat.mul_mod, hp_odd, mul_one, Nat.mod_mod]
    have hpow_eq : (-1 : ℤ) ^ (r * (N * p)) = (-1 : ℤ) ^ (r * N) := by
      rcases Nat.even_or_odd (r * N) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), Even.neg_one_pow ⟨t, ht⟩]
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Odd.neg_one_pow ⟨t, ht⟩]
    rw [hpow_eq, sub_self]
    exact DivP.zero p (3 * k) hp
  · set c : ℤ := -((r : ℤ) + s)
    have hc : c ≠ 0 := by omega
    have h1 := b_eq_coeff_powZ_g A hA hr hNp_pos hdeg
    have h2 := b_eq_coeff_powZ_g A hA hr hN_pos hdeg
    have hdiff_eq : b A r s (N * p) - b A r s N =
        ((s : ℚ) * (PowerSeries.coeff (r * (N * p)) (powZ g_ps (c * ((N * p : ℕ) : ℤ))) -
          PowerSeries.coeff (r * N) (powZ g_ps (c * (N : ℤ))))) /
          (((r : ℤ) + s : ℤ) : ℚ) := by
      have hne_q : (((r : ℤ) + s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdeg
      rw [eq_div_iff hne_q]
      dsimp only [c]
      linarith
    rw [hdiff_eq]
    have hna_eq : ((r : ℤ) + s).natAbs = c.natAbs := by
      dsimp only [c]; exact (Int.natAbs_neg _).symm
    by_cases hp5 : 5 ≤ p
    · have hW := W_supercong_ge5 (c := c) hp hp5 hc hr hn hk
      have hnum : DivP p (3 * k + padicValNat p c.natAbs)
          ((s : ℚ) * (PowerSeries.coeff (r * (N * p)) (powZ g_ps (c * ((N * p : ℕ) : ℤ))) -
            PowerSeries.coeff (r * N) (powZ g_ps (c * (N : ℤ))))) := by
        have h := (DivP.int_zero p hp s).mul hp hW
        rwa [zero_add] at h
      exact DivP.div_int_of_padic hp hdeg hnum (by rw [hna_eq])
    · have hp_eq3 : p = 3 := by
        have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        omega
      subst hp_eq3
      have hW3 := W_supercong_p3 (c := c) hc hr hn hk
      have hs_cr : (s : ℚ) = -(((c + (r : ℤ) : ℤ) : ℚ)) := by
        dsimp only [c]; push_cast; ring
      have hnum : DivP 3 (3 * k + padicValNat 3 c.natAbs)
          ((s : ℚ) * (PowerSeries.coeff (r * (N * 3)) (powZ g_ps (c * ((N * 3 : ℕ) : ℤ))) -
            PowerSeries.coeff (r * N) (powZ g_ps (c * (N : ℤ))))) := by
        rw [hs_cr, neg_mul]
        exact hW3.neg
      exact DivP.div_int_of_padic hp hdeg hnum (by rw [hna_eq])

end Proof

end OMA.S_oeis_a263843

theorem OMA.solution : type_of% @OMA.S_oeis_a263843.main :=
  OMA.S_oeis_a263843.Proof.main_proof
