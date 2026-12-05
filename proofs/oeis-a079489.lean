import OMAStatements.S_oeis_a079489

namespace OMA.S_oeis_a079489

namespace Proof

open Finset BigOperators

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
      (((2 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
        (((2 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) := by
  have hrew : (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r),
        (((2 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
          (((2 * (-1 : ℤ) ^ (m - r) - 1 : ℤ) : ℚ) / ((m - r : ℕ) : ℚ))) =
      ((1 + 4 * (-1 : ℚ) ^ m)) *
        (∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) -
      (2 * (1 + (-1 : ℚ) ^ m)) *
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
    linear_combination 4 * ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹ * (-1 : ℚ) ^ m * hsq
  rw [hrew]
  have hc1 : DivP p 0 (1 + 4 * (-1 : ℚ) ^ m) := by
    simpa using DivP.int_zero p hp (1 + 4 * (-1 : ℤ) ^ m)
  have hc2 : DivP p 0 (2 * (1 + (-1 : ℚ) ^ m)) := by
    simpa using DivP.int_zero p hp (2 * (1 + (-1 : ℤ) ^ m))
  have h1 := sum_inv_mul_divP hp hp5 he hm
  have h2 := sum_alt_inv_mul_divP hp hp5 he hm
  have h1' : DivP p e ((1 + 4 * (-1 : ℚ) ^ m) *
      ∑ r ∈ (Finset.range m).filter (fun r => ¬ p ∣ r), ((r : ℚ) * ((m - r : ℕ) : ℚ))⁻¹) := by
    simpa [zero_add] using hc1.mul hp h1
  have h2' : DivP p e ((2 * (1 + (-1 : ℚ) ^ m)) *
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

-- Fundamental rational function g(z) = (1 - z) / (1 + z)^2
private noncomputable def g_ps : PowerSeries ℚ :=
  (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 2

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
  refine ⟨(1 - PowerSeries.X) * u_inv ^ 2, ?_, ?_⟩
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

private lemma log_deriv_g_ps :
    PowerSeries.derivative ℚ g_ps * g_ps⁻¹ =
      PowerSeries.mk (fun m => ((2 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ)) := by
  have hu_inv : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hm_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hg_inv : g_ps⁻¹ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2 := by
    have hmul : g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2) = 1 := by
      dsimp only [g_ps]
      calc (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 2 *
              ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)
          = ((1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) *
              ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹) ^ 2 := by rw [mul_pow]; ring
        _ = 1 := by rw [hm_inv, hu_inv, one_pow, mul_one]
    have h2 := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
    calc g_ps⁻¹ = g_ps⁻¹ * (g_ps * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) := by
            rw [hmul, mul_one]
      _ = (g_ps * g_ps⁻¹) * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2) := by ring
      _ = (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2 := by rw [h2, one_mul]
  have hdg : PowerSeries.derivative ℚ g_ps =
      -((1 + PowerSeries.X)⁻¹) ^ 2 - 2 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3 := by
    dsimp only [g_ps]
    rw [(PowerSeries.derivative ℚ).leibniz]
    have hd1 : PowerSeries.derivative ℚ (1 - PowerSeries.X : PowerSeries ℚ) = -1 := by
      rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub]
    have hd2 : PowerSeries.derivative ℚ (((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ 2) =
        -2 * ((1 + PowerSeries.X)⁻¹) ^ 3 := by
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv']
      have hd3 : PowerSeries.derivative ℚ (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
        rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
      rw [hd3]; push_cast; ring
    rw [hd1, hd2, smul_eq_mul, smul_eq_mul]; ring
  have hLHS : (1 - PowerSeries.X ^ 2) * (PowerSeries.derivative ℚ g_ps * g_ps⁻¹) =
      PowerSeries.X - 3 := by
    rw [hdg, hg_inv]
    have hfac : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) = (1 - PowerSeries.X) * (1 + PowerSeries.X) := by
      ring
    rw [hfac]
    have h1 : (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
        (-((1 + PowerSeries.X)⁻¹) ^ 2 * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) =
        -(1 + PowerSeries.X) := by
      calc (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
            (-((1 + PowerSeries.X)⁻¹) ^ 2 * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2))
          = -(1 + PowerSeries.X : PowerSeries ℚ) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
              ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹) ^ 2 := by rw [mul_pow]; ring
        _ = -(1 + PowerSeries.X) := by rw [hm_inv, hu_inv, one_pow, mul_one, mul_one]
    have h2 : (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
        (-(2 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3) *
          ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) =
        -2 * (1 - PowerSeries.X) := by
      calc (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
            (-(2 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3) *
              ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2))
          = -2 * (1 - PowerSeries.X : PowerSeries ℚ) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
              ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹) ^ 3 := by rw [mul_pow]; ring
        _ = -2 * (1 - PowerSeries.X) := by rw [hm_inv, hu_inv, one_pow, mul_one, mul_one]
    have hsplit : (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
        ((-((1 + PowerSeries.X)⁻¹) ^ 2 - 2 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3) *
          ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) =
        (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
          (-((1 + PowerSeries.X)⁻¹) ^ 2 * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) +
        (1 - PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) *
          (-(2 * (1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 3) *
            ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X) ^ 2)) := by ring
    rw [hsplit, h1, h2]; ring
  have hRHS : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) *
      PowerSeries.mk (fun m => ((2 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ)) = PowerSeries.X - 3 := by
    ext k
    rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    have hc3 : PowerSeries.coeff k (3 : PowerSeries ℚ) = if k = 0 then 3 else 0 := by
      rw [show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) from (map_ofNat PowerSeries.C 3).symm,
        PowerSeries.coeff_C]
    rw [PowerSeries.coeff_X, hc3]
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
        rw [if_pos (by omega), PowerSeries.coeff_mk, if_neg (by omega), if_neg (by omega), sub_zero]
        have hpow : (-1 : ℤ) ^ (k + 2 + 1) = (-1 : ℤ) ^ (k + 1) := by
          rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]; norm_num
        rw [hpow]; simp
  have hne : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp at this
  exact mul_left_cancel₀ hne (hLHS.trans hRHS.symm)

-- Truncated substitution expansion: coeff K (P * F.subst G) = sum_{d <= K} coeff d F * coeff K (P * G^d)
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

private lemma W_supercong {p s n k : ℕ} {c : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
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
    if m = 0 ∨ p ∣ m then 0 else ((2 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ) / (m : ℚ)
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
        (((PowerSeries.mk (fun k => ((2 * (-1 : ℤ) ^ (k + 1) - 1 : ℤ) : ℚ))).subst
          (PowerSeries.X ^ p : PowerSeries ℚ)) * PowerSeries.X ^ (p - 1)) =
        if p ∣ (m + 1) then ((2 * (-1 : ℤ) ^ (m + 1) - 1 : ℤ) : ℚ) else 0 := by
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
            (((2 * (-1 : ℤ) ^ r - 1 : ℤ) : ℚ) / (r : ℚ)) *
              (((2 * (-1 : ℤ) ^ (j * p - r) - 1 : ℤ) : ℚ) / ((j * p - r : ℕ) : ℚ)) := by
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
        have h2m : DivP p 0 (((2 * (-1 : ℤ) ^ m - 1 : ℤ) : ℚ)) := DivP.int_zero p hp _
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
      have := sub_one_mul_padicValNat_factorial (p := p) d
      have : 4 * padicValNat p d.factorial ≤ (p - 1) * padicValNat p d.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      omega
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

/-! ### Part 5: Algebraic Parametrization of A and B -/

private lemma succ_mul_catalan_odd (n : ℕ) :
    (n + 1) * catalan (2 * n + 1) = (4 * n + 1).choose (2 * n) := by
  have h1 := succ_mul_catalan_eq_centralBinom (2 * n + 1)
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : 2 * (2 * n + 1) = (4 * n + 1) + 1 := by omega
  rw [h2, Nat.choose_succ_succ] at h1
  have hsym : (4 * n + 1).choose (2 * n + 1) = (4 * n + 1).choose (2 * n) := by
    rw [← Nat.choose_symm (by omega : 2 * n + 1 ≤ 4 * n + 1)]
    congr 1; omega
  rw [hsym] at h1
  linarith

private lemma a_eq_catalan (n : ℕ) :
    (a n : ℚ) = 2 * (4 : ℚ) ^ n * (catalan n : ℚ) - (catalan (2 * n + 1) : ℚ) := by
  have h1 : (2 * n).choose n = (n + 1) * catalan n :=
    (succ_mul_catalan_eq_centralBinom n).symm
  have h2 : (4 * n + 1).choose (2 * n) = (n + 1) * catalan (2 * n + 1) :=
    (succ_mul_catalan_odd n).symm
  have ha_z : a n = 2 * 4 ^ n * (catalan n : ℤ) - (catalan (2 * n + 1) : ℤ) := by
    unfold a
    rw [h1, h2]
    have hfac : (2 * (4 : ℤ) ^ n * (((n + 1) * catalan n : ℕ) : ℤ) -
          (((n + 1) * catalan (2 * n + 1) : ℕ) : ℤ)) =
        (2 * (4 : ℤ) ^ n * (catalan n : ℤ) - (catalan (2 * n + 1) : ℤ)) * ((n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hfac, Int.mul_ediv_cancel _ (by positivity)]
  exact_mod_cast ha_z

private noncomputable def C_ps : PowerSeries ℚ := PowerSeries.mk fun n => (catalan n : ℚ)
private noncomputable def C4_ps : PowerSeries ℚ := PowerSeries.mk fun n => (4 : ℚ) ^ n * (catalan n : ℚ)
private noncomputable def E_ps : PowerSeries ℚ := PowerSeries.mk fun n => (catalan (2 * n) : ℚ)
private noncomputable def O_ps : PowerSeries ℚ := PowerSeries.mk fun n => (catalan (2 * n + 1) : ℚ)

private lemma C_ps_eq : PowerSeries.X * C_ps ^ 2 + 1 = C_ps := by
  ext n
  cases n with
  | zero => simp [C_ps]
  | succ n =>
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), add_zero]
      conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel,
        sq, PowerSeries.coeff_mul, C_ps, PowerSeries.coeff_mk, catalan_succ']
      simp

private lemma C4_ps_eq : 4 * PowerSeries.X * C4_ps ^ 2 + 1 = C4_ps := by
  ext n
  cases n with
  | zero => simp [C4_ps]
  | succ n =>
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), add_zero,
        show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat PowerSeries.C 4).symm,
        mul_assoc, PowerSeries.coeff_C_mul]
      conv_lhs => arg 2; arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel,
        sq, PowerSeries.coeff_mul, C4_ps, PowerSeries.coeff_mk, catalan_succ']
      simp only [PowerSeries.coeff_mk, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have hpow : (4 : ℚ) * ((4 : ℚ) ^ x.1 * (4 : ℚ) ^ x.2) = (4 : ℚ) ^ (n + 1) := by
        rw [← pow_add, hx, pow_succ']
      calc (4 : ℚ) * ((4 : ℚ) ^ x.1 * (catalan x.1 : ℚ) * ((4 : ℚ) ^ x.2 * (catalan x.2 : ℚ)))
          = ((4 : ℚ) * ((4 : ℚ) ^ x.1 * (4 : ℚ) ^ x.2)) * ((catalan x.1 : ℚ) * (catalan x.2 : ℚ)) := by
              ring
        _ = (4 : ℚ) ^ (n + 1) * ((catalan x.1 : ℚ) * (catalan x.2 : ℚ)) := by rw [hpow]

private lemma E_O_ps_eq :
    E_ps = 1 + 2 * PowerSeries.X * E_ps * O_ps ∧ O_ps = E_ps ^ 2 + PowerSeries.X * O_ps ^ 2 := by
  -- Use C_ps = E_ps(X^2) + X * O_ps(X^2)
  have hX2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have hC_split : C_ps = E_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) +
      PowerSeries.X * O_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) := by
    ext n
    rw [map_add, PowerSeries.coeff_subst_X_pow (by decide)]
    conv_rhs => arg 2; arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
    rw [PowerSeries.coeff_X_pow_mul']
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n = 2 * m := by omega
      rw [h2m, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
      by_cases hm0 : m = 0
      · subst hm0; simp [C_ps, E_ps]
      · rw [if_pos (by omega), PowerSeries.coeff_subst_X_pow (by decide), if_neg (by omega), add_zero]
        simp [C_ps, E_ps]
    · rw [hm, if_neg (by omega), zero_add, if_pos (by omega),
        PowerSeries.coeff_subst_X_pow (by decide), Nat.add_sub_cancel,
        if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
      simp [C_ps, O_ps]
  have hsq : PowerSeries.X * C_ps ^ 2 + 1 =
      (1 + 2 * (PowerSeries.X ^ 2 : PowerSeries ℚ) * E_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) *
        O_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) +
      PowerSeries.X * ((E_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2 +
        (PowerSeries.X ^ 2 : PowerSeries ℚ) * (O_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2) := by
    rw [hC_split]; ring
  have heq := hsq.symm.trans C_ps_eq
  rw [hC_split] at heq
  -- Rewrite LHS in terms of subst (X^2)
  have hE_lhs : (1 + 2 * PowerSeries.X * E_ps * O_ps).subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 + 2 * (PowerSeries.X ^ 2 : PowerSeries ℚ) * E_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) *
        O_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) := by
    have hsub1 : (1 : PowerSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ) = 1 := by
      simpa using PowerSeries.subst_C (a := (PowerSeries.X ^ 2 : PowerSeries ℚ)) (1 : ℚ)
    have hsub2 : (2 : PowerSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ) = 2 := by
      simpa [map_ofNat] using PowerSeries.subst_C (a := (PowerSeries.X ^ 2 : PowerSeries ℚ)) (2 : ℚ)
    rw [PowerSeries.subst_add hX2, PowerSeries.subst_mul hX2, PowerSeries.subst_mul hX2,
      PowerSeries.subst_mul hX2, hsub1, hsub2, PowerSeries.subst_X hX2]
  have hO_lhs : (E_ps ^ 2 + PowerSeries.X * O_ps ^ 2).subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (E_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2 +
        (PowerSeries.X ^ 2 : PowerSeries ℚ) * (O_ps.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2 := by
    rw [PowerSeries.subst_add hX2, PowerSeries.subst_pow hX2, PowerSeries.subst_mul hX2,
      PowerSeries.subst_X hX2, PowerSeries.subst_pow hX2]
  rw [← hE_lhs, ← hO_lhs] at heq
  constructor
  · ext n
    have hc := congrArg (PowerSeries.coeff (2 * n)) heq
    rw [map_add, map_add, PowerSeries.coeff_subst_X_pow (by decide),
      PowerSeries.coeff_subst_X_pow (by decide)] at hc
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n (by decide : 0 < 2)] at hc
    have hzero : ∀ F : PowerSeries ℚ,
        PowerSeries.coeff (2 * n) (PowerSeries.X * F.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) = 0 := by
      intro F
      conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [PowerSeries.coeff_subst_X_pow (by decide), if_neg (by omega)]
      · rfl
    rw [hzero, hzero, add_zero, add_zero] at hc
    exact hc.symm
  · ext n
    have hc := congrArg (PowerSeries.coeff (2 * n + 1)) heq
    rw [map_add, map_add, PowerSeries.coeff_subst_X_pow (by decide),
      PowerSeries.coeff_subst_X_pow (by decide)] at hc
    simp only [show ¬ 2 ∣ 2 * n + 1 by omega, ↓reduceIte, zero_add] at hc
    have hone : ∀ F : PowerSeries ℚ,
        PowerSeries.coeff (2 * n + 1) (PowerSeries.X * F.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) =
        PowerSeries.coeff n F := by
      intro F
      conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel,
        PowerSeries.coeff_subst_X_pow (by decide), if_pos (dvd_mul_right 2 n),
        Nat.mul_div_cancel_left n (by decide)]
      rfl
    rw [hone, hone] at hc
    exact hc.symm

private noncomputable def x_ps : PowerSeries ℚ := PowerSeries.X * g_ps ^ 2
private noncomputable def y_ps : PowerSeries ℚ := PowerSeries.X * g_ps

private lemma A_q_subst_x_ps :
    (PowerSeries.map (Int.castRingHom ℚ) A).subst x_ps = g_ps⁻¹ := by
  have hx0 : PowerSeries.constantCoeff x_ps = 0 := by simp [x_ps]
  have hx : PowerSeries.HasSubst x_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hu_inv : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hm_inv : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  -- Express A_q = 2 * C4_ps - O_ps
  have hAq : PowerSeries.map (Int.castRingHom ℚ) A = 2 * C4_ps - O_ps := by
    ext n
    rw [PowerSeries.coeff_map, A, PowerSeries.coeff_mk, map_sub,
      show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, C4_ps, O_ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simpa [mul_assoc] using a_eq_catalan n
  -- Prove C4_ps.subst x_ps = (1 + X)^2 * ((1 - X)^(-1))^2
  let C4_target : PowerSeries ℚ := (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2
  have hC4_sub : C4_ps.subst x_ps = C4_target := by
    have heq1 : 4 * x_ps * (C4_ps.subst x_ps) ^ 2 + 1 = C4_ps.subst x_ps := by
      have h := congrArg (PowerSeries.subst x_ps) C4_ps_eq
      have hsub1 : (1 : PowerSeries ℚ).subst x_ps = 1 := by
        simpa using PowerSeries.subst_C (a := x_ps) (1 : ℚ)
      have hsub4 : (4 : PowerSeries ℚ).subst x_ps = 4 := by
        simpa [map_ofNat] using PowerSeries.subst_C (a := x_ps) (4 : ℚ)
      rw [PowerSeries.subst_add hx, PowerSeries.subst_mul hx, PowerSeries.subst_mul hx,
        hsub4, hsub1, PowerSeries.subst_X hx, PowerSeries.subst_pow hx] at h
      exact h
    have heq2 : 4 * x_ps * C4_target ^ 2 + 1 = C4_target := by
      dsimp only [x_ps, g_ps, C4_target]
      have hterm : (4 : PowerSeries ℚ) *
          (PowerSeries.X * ((1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
          ((1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2) ^ 2 =
          4 * PowerSeries.X * ((1 - PowerSeries.X)⁻¹) ^ 2 := by
        calc (4 : PowerSeries ℚ) *
              (PowerSeries.X * ((1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
              ((1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2) ^ 2
            = 4 * PowerSeries.X * ((1 - PowerSeries.X)⁻¹) ^ 2 *
                ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 *
                ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 4 := by
                  rw [mul_pow, mul_pow]; ring
          _ = 4 * PowerSeries.X * ((1 - PowerSeries.X)⁻¹) ^ 2 := by
                rw [hm_inv, hu_inv, one_pow, one_pow, mul_one, mul_one]
      rw [hterm]
      calc (4 : PowerSeries ℚ) * PowerSeries.X * ((1 - PowerSeries.X)⁻¹) ^ 2 + 1
          = 4 * PowerSeries.X * ((1 - PowerSeries.X)⁻¹) ^ 2 +
              ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 := by rw [hm_inv, one_pow]
        _ = (4 * PowerSeries.X + (1 - PowerSeries.X) ^ 2) * ((1 - PowerSeries.X)⁻¹) ^ 2 := by
              rw [mul_pow]; ring
        _ = (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 := by ring
    -- Uniqueness by strong induction on coefficient n
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        have h1 := congrArg (PowerSeries.coeff n) heq1
        have h2 := congrArg (PowerSeries.coeff n) heq2
        rw [← h1, ← h2, map_add, map_add]
        congr 1
        rw [show (4 : PowerSeries ℚ) * x_ps * (C4_ps.subst x_ps) ^ 2 =
              PowerSeries.X * (4 * g_ps ^ 2 * (C4_ps.subst x_ps) ^ 2) by dsimp only [x_ps]; ring,
            show (4 : PowerSeries ℚ) * x_ps * C4_target ^ 2 =
              PowerSeries.X * (4 * g_ps ^ 2 * C4_target ^ 2) by dsimp only [x_ps]; ring]
        conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
        conv_rhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        split_ifs with hn1
        · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hab
          congr 1
          rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun cd hcd => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hcd
          rw [ih cd.1 (by omega), ih cd.2 (by omega)]
        · rfl
  -- Prove E_ps.subst x_ps = (1 + X) * (1 - X)^(-1) and O_ps.subst x_ps = (1 + X)^3 * ((1 - X)^(-1))^2
  let E_target : PowerSeries ℚ := (1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹
  let O_target : PowerSeries ℚ := (1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2
  have hEO_sub : E_ps.subst x_ps = E_target ∧ O_ps.subst x_ps = O_target := by
    have heqE1 : E_ps.subst x_ps = 1 + 2 * x_ps * E_ps.subst x_ps * O_ps.subst x_ps := by
      have h := congrArg (PowerSeries.subst x_ps) E_O_ps_eq.1
      have hsub1 : (1 : PowerSeries ℚ).subst x_ps = 1 := by
        simpa using PowerSeries.subst_C (a := x_ps) (1 : ℚ)
      have hsub2 : (2 : PowerSeries ℚ).subst x_ps = 2 := by
        simpa [map_ofNat] using PowerSeries.subst_C (a := x_ps) (2 : ℚ)
      rw [PowerSeries.subst_add hx, PowerSeries.subst_mul hx, PowerSeries.subst_mul hx,
        PowerSeries.subst_mul hx, hsub1, hsub2, PowerSeries.subst_X hx] at h
      exact h
    have heqO1 : O_ps.subst x_ps = (E_ps.subst x_ps) ^ 2 + x_ps * (O_ps.subst x_ps) ^ 2 := by
      have h := congrArg (PowerSeries.subst x_ps) E_O_ps_eq.2
      rw [PowerSeries.subst_add hx, PowerSeries.subst_pow hx, PowerSeries.subst_mul hx,
        PowerSeries.subst_X hx, PowerSeries.subst_pow hx] at h
      exact h
    have heqE2 : E_target = 1 + 2 * x_ps * E_target * O_target := by
      dsimp only [x_ps, g_ps, E_target, O_target]
      have hterm : (2 : PowerSeries ℚ) *
          (PowerSeries.X * ((1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
          ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
          ((1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2) =
          2 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
        calc (2 : PowerSeries ℚ) *
              (PowerSeries.X * ((1 - PowerSeries.X) * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
              ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
              ((1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2)
            = 2 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ *
                ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 *
                ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 4 := by
                  rw [mul_pow, mul_pow]; ring
          _ = 2 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
                rw [hm_inv, hu_inv, one_pow, one_pow, mul_one, mul_one]
      rw [hterm]
      calc (1 + PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹
          = (1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹ +
              2 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by ring
        _ = 1 + 2 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by rw [hm_inv]
    have heqO2 : O_target = E_target ^ 2 + x_ps * O_target ^ 2 := by
      dsimp only [x_ps, g_ps, E_target, O_target]
      have hterm : (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ) *
          ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
          ((1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2) ^ 2 =
          PowerSeries.X * (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 := by
        calc (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ) *
              ((1 + PowerSeries.X)⁻¹) ^ 2) ^ 2) *
              ((1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2) ^ 2
            = PowerSeries.X * (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 *
                ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 *
                ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 4 := by
                  rw [mul_pow, mul_pow]; ring
          _ = PowerSeries.X * (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 := by
                rw [hm_inv, hu_inv, one_pow, one_pow, mul_one, mul_one]
      rw [hterm]; ring
    have hboth : ∀ n, PowerSeries.coeff n (E_ps.subst x_ps) = PowerSeries.coeff n E_target ∧
        PowerSeries.coeff n (O_ps.subst x_ps) = PowerSeries.coeff n O_target := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          have hE_n : PowerSeries.coeff n (E_ps.subst x_ps) = PowerSeries.coeff n E_target := by
            have h1 := congrArg (PowerSeries.coeff n) heqE1
            have h2 := congrArg (PowerSeries.coeff n) heqE2
            rw [h1, h2, map_add, map_add]
            congr 1
            rw [show (2 : PowerSeries ℚ) * x_ps * E_ps.subst x_ps * O_ps.subst x_ps =
                  PowerSeries.X * (2 * g_ps ^ 2 * (E_ps.subst x_ps * O_ps.subst x_ps)) by
                    dsimp only [x_ps]; ring,
                show (2 : PowerSeries ℚ) * x_ps * E_target * O_target =
                  PowerSeries.X * (2 * g_ps ^ 2 * (E_target * O_target)) by
                    dsimp only [x_ps]; ring]
            conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
            conv_rhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
            rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
            split_ifs with hn1
            · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun ab hab => ?_
              rw [HasAntidiagonal.mem_antidiagonal] at hab
              congr 1
              rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun cd hcd => ?_
              rw [HasAntidiagonal.mem_antidiagonal] at hcd
              rw [(ih cd.1 (by omega)).1, (ih cd.2 (by omega)).2]
            · rfl
          have hO_n : PowerSeries.coeff n (O_ps.subst x_ps) = PowerSeries.coeff n O_target := by
            have h1 := congrArg (PowerSeries.coeff n) heqO1
            have h2 := congrArg (PowerSeries.coeff n) heqO2
            rw [h1, h2, map_add, map_add]
            congr 1
            · rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun cd hcd => ?_
              rw [HasAntidiagonal.mem_antidiagonal] at hcd
              have hcd1 : PowerSeries.coeff cd.1 (E_ps.subst x_ps) = PowerSeries.coeff cd.1 E_target := by
                by_cases he : cd.1 = n
                · rw [he]; exact hE_n
                · exact (ih cd.1 (by omega)).1
              have hcd2 : PowerSeries.coeff cd.2 (E_ps.subst x_ps) = PowerSeries.coeff cd.2 E_target := by
                by_cases he : cd.2 = n
                · rw [he]; exact hE_n
                · exact (ih cd.2 (by omega)).1
              rw [hcd1, hcd2]
            · rw [show x_ps * (O_ps.subst x_ps) ^ 2 =
                    PowerSeries.X * (g_ps ^ 2 * (O_ps.subst x_ps) ^ 2) by dsimp only [x_ps]; ring,
                  show x_ps * O_target ^ 2 =
                    PowerSeries.X * (g_ps ^ 2 * O_target ^ 2) by dsimp only [x_ps]; ring]
              conv_lhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
              conv_rhs => arg 2; arg 1; rw [← pow_one (PowerSeries.X : PowerSeries ℚ)]
              rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
              split_ifs with hn1
              · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
                refine Finset.sum_congr rfl fun ab hab => ?_
                rw [HasAntidiagonal.mem_antidiagonal] at hab
                congr 1
                rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
                refine Finset.sum_congr rfl fun cd hcd => ?_
                rw [HasAntidiagonal.mem_antidiagonal] at hcd
                rw [(ih cd.1 (by omega)).2, (ih cd.2 (by omega)).2]
              · rfl
          exact ⟨hE_n, hO_n⟩
    exact ⟨PowerSeries.ext fun n => (hboth n).1, PowerSeries.ext fun n => (hboth n).2⟩
  -- Combine A_q(x_ps) = 2 * C4_target - O_target = (1 + X)^2 * (1 - X)^(-1) = g_ps^(-1)
  rw [hAq]
  have hsub : (2 * C4_ps - O_ps).subst x_ps = 2 * C4_ps.subst x_ps - O_ps.subst x_ps := by
    have hsub2 : (2 : PowerSeries ℚ).subst x_ps = 2 := by
      simpa [map_ofNat] using PowerSeries.subst_C (a := x_ps) (2 : ℚ)
    rw [eq_sub_iff_add_eq, ← PowerSeries.subst_add hx, sub_add_cancel,
      PowerSeries.subst_mul hx, hsub2]
  rw [hsub, hC4_sub, hEO_sub.2]
  have hcomb : 2 * C4_target - O_target = (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹ := by
    dsimp only [C4_target, O_target]
    calc (2 : PowerSeries ℚ) * ((1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2) -
          (1 + PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 2
        = (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹ *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by ring
      _ = (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹ := by rw [hm_inv, mul_one]
  rw [hcomb]
  have hmul_g : g_ps * ((1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹) = 1 := by
    dsimp only [g_ps]
    calc (1 - PowerSeries.X : PowerSeries ℚ) * ((1 + PowerSeries.X)⁻¹) ^ 2 *
          ((1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹)
        = ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
            ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ 2 := by rw [mul_pow]; ring
      _ = 1 := by rw [hm_inv, hu_inv, one_pow, mul_one]
  have hg_inv := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
  calc (1 + PowerSeries.X : PowerSeries ℚ) ^ 2 * (1 - PowerSeries.X)⁻¹
      = (g_ps⁻¹ * g_ps) * ((1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹) := by
          rw [mul_comm g_ps⁻¹, hg_inv, one_mul]
    _ = g_ps⁻¹ * (g_ps * ((1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹)) := by ring
    _ = g_ps⁻¹ := by rw [hmul_g, mul_one]

private lemma B_q_subst_y_ps :
    (PowerSeries.map (Int.castRingHom ℚ) B).subst y_ps = g_ps := by
  have hx0 : PowerSeries.constantCoeff x_ps = 0 := by simp [x_ps]
  have hx : PowerSeries.HasSubst x_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hy0 : PowerSeries.constantCoeff y_ps = 0 := by simp [y_ps]
  have hy : PowerSeries.HasSubst y_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hy0
  have hXA_unit : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * A)) := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul, A, PowerSeries.coeff_mk]
    exact isUnit_one
  let rev : PowerSeries ℤ := (PowerSeries.X * A).substInvOfIsUnit hXA_unit
  have hrev_eq : rev = PowerSeries.X * B := by
    ext n
    cases n with
    | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_substInvOfIsUnit]
        simp
    | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, B, PowerSeries.coeff_mk]
  have hrev_left : rev.subst (PowerSeries.X * A) = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left (P := PowerSeries.X * A) (by simp) hXA_unit
  -- Map hrev_left to PowerSeries ℚ
  have hXA_has : PowerSeries.HasSubst (PowerSeries.X * A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hrev_left_q :
      (PowerSeries.map (Int.castRingHom ℚ) rev).subst
        (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) A) = PowerSeries.X := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hrev_left
    rw [PowerSeries.map_X] at h1
    have h2 := PowerSeries.map_subst (h := Int.castRingHom ℚ) hXA_has rev
    change (PowerSeries.map (Int.castRingHom ℚ)) (rev.subst (PowerSeries.X * A)) =
      (PowerSeries.map (Int.castRingHom ℚ) rev).subst
        (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.X * A)) at h2
    rw [map_mul, PowerSeries.map_X] at h2
    exact h2.symm.trans h1
  have hXA_x : (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) A).subst x_ps = y_ps := by
    rw [PowerSeries.subst_mul hx, PowerSeries.subst_X hx, A_q_subst_x_ps]
    dsimp only [x_ps, y_ps]
    have hg_inv := PowerSeries.mul_inv_cancel g_ps (by rw [constantCoeff_g_ps]; exact one_ne_zero)
    calc PowerSeries.X * g_ps ^ 2 * g_ps⁻¹
        = PowerSeries.X * g_ps * (g_ps * g_ps⁻¹) := by ring
      _ = PowerSeries.X * g_ps := by rw [hg_inv, mul_one]
  have hXA_q_has : PowerSeries.HasSubst (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hrev_y : (PowerSeries.map (Int.castRingHom ℚ) rev).subst y_ps = x_ps := by
    rw [← hXA_x, ← PowerSeries.subst_comp_subst_apply hXA_q_has hx, hrev_left_q,
      PowerSeries.subst_X hx]
  have hrev_q : PowerSeries.map (Int.castRingHom ℚ) rev =
      PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) B := by
    rw [hrev_eq, map_mul, PowerSeries.map_X]
  rw [hrev_q, PowerSeries.subst_mul hy, PowerSeries.subst_X hy] at hrev_y
  have hy_ne : y_ps ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [y_ps, show (1 : ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_g_ps, map_zero] at hc
    exact one_ne_zero hc
  have hx_eq : x_ps = y_ps * g_ps := by dsimp only [x_ps, y_ps]; ring
  exact mul_left_cancel₀ hy_ne (hrev_y.trans hx_eq)

/-! ### Part 6: Reducing A and B Supercongruences to W_supercong -/

private lemma powerCoeff_eq_powZ (F : PowerSeries ℤ) (hF1 : PowerSeries.constantCoeff F = 1)
    (r : ℤ) (s n : ℕ) :
    (powerCoeff F r s n : ℚ) =
      PowerSeries.coeff (s * n) (powZ (PowerSeries.map (Int.castRingHom ℚ) F) (r * (n : ℤ))) := by
  have hFq1 : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) F) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF1, map_one]
  have hinv_map : PowerSeries.map (Int.castRingHom ℚ) (F.invOfUnit 1) =
      (PowerSeries.map (Int.castRingHom ℚ) F)⁻¹ := by
    have hm : F * F.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit F 1 (by simpa using hF1)
    have hmq := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hm
    rw [map_mul, map_one] at hmq
    have hqi := PowerSeries.mul_inv_cancel (PowerSeries.map (Int.castRingHom ℚ) F)
      (by rw [hFq1]; exact one_ne_zero)
    calc PowerSeries.map (Int.castRingHom ℚ) (F.invOfUnit 1)
        = ((PowerSeries.map (Int.castRingHom ℚ) F)⁻¹ * PowerSeries.map (Int.castRingHom ℚ) F) *
            PowerSeries.map (Int.castRingHom ℚ) (F.invOfUnit 1) := by
              rw [mul_comm _ (PowerSeries.map _ F), hqi, one_mul]
      _ = (PowerSeries.map (Int.castRingHom ℚ) F)⁻¹ *
            (PowerSeries.map (Int.castRingHom ℚ) F *
              PowerSeries.map (Int.castRingHom ℚ) (F.invOfUnit 1)) := by ring
      _ = (PowerSeries.map (Int.castRingHom ℚ) F)⁻¹ := by rw [hmq, mul_one]
  unfold powerCoeff
  cases h : r * (n : ℤ) with
  | ofNat e =>
      simp only [powZ]
      have := congrArg (PowerSeries.coeff (s * n))
        (show PowerSeries.map (Int.castRingHom ℚ) (F ^ e) =
          (PowerSeries.map (Int.castRingHom ℚ) F) ^ e from map_pow _ F e)
      rw [PowerSeries.coeff_map] at this
      exact this
  | negSucc e =>
      simp only [powZ]
      have := congrArg (PowerSeries.coeff (s * n))
        (show PowerSeries.map (Int.castRingHom ℚ) ((F.invOfUnit 1) ^ (e + 1)) =
          ((PowerSeries.map (Int.castRingHom ℚ) F)⁻¹) ^ (e + 1) by rw [map_pow, hinv_map])
      rw [PowerSeries.coeff_map] at this
      exact this

private lemma constantCoeff_A : PowerSeries.constantCoeff A = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, A, PowerSeries.coeff_mk]
  norm_num [a]

private lemma constantCoeff_B : PowerSeries.constantCoeff B = 1 := by
  have hy0 : PowerSeries.constantCoeff y_ps = 0 := by simp [y_ps]
  have hy : PowerSeries.HasSubst y_ps := PowerSeries.HasSubst.of_constantCoeff_zero' hy0
  have hc := congrArg PowerSeries.constantCoeff B_q_subst_y_ps
  rw [constantCoeff_g_ps] at hc
  have hc_sub : PowerSeries.constantCoeff ((PowerSeries.map (Int.castRingHom ℚ) B).subst y_ps) =
      PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) B) := by
    change MvPowerSeries.constantCoeff _ = _
    rw [PowerSeries.constantCoeff_subst hy, finsum_eq_single _ 0]
    · simp only [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [map_one, smul_eq_mul, mul_one]
    · intro d hd
      rw [map_pow, show MvPowerSeries.constantCoeff y_ps = 0 from hy0, zero_pow hd, smul_zero]
  rw [hc_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  simp only [Int.coe_castRingHom] at hc
  exact_mod_cast hc

private lemma key_cong (F : PowerSeries ℤ) (a : ℕ) (b : ℤ) (hF1 : PowerSeries.constantCoeff F = 1)
    (hF : (PowerSeries.map (Int.castRingHom ℚ) F).subst (PowerSeries.X * g_ps ^ a) = powZ g_ps b)
    (r c : ℤ) (s p n k : ℕ) (hc : c = b * r - a * s) (hs : 0 < s) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 0 < n) (hk : 0 < k) :
    powerCoeff F r s (n * p ^ (k - 1) * p) ≡ powerCoeff F r s (n * p ^ (k - 1))
      [ZMOD (p : ℤ) ^ (3 * k)] := by
  have hg_ne : PowerSeries.constantCoeff g_ps ≠ 0 := by simp [constantCoeff_g_ps]
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X * g_ps ^ a) = 0 := by simp
  have hcq : (c : ℚ) = b * r - a * s := by exact_mod_cast hc
  have hPC : ∀ m : ℕ, 0 < m → (powerCoeff F r s m : ℚ) =
      PowerSeries.coeff (s * m) (powZ g_ps (c * m)) +
        a * PowerSeries.coeff (s * m - 1) (powZ g_ps (c * m - 1) * PowerSeries.derivative ℚ g_ps) ∧
      (s : ℚ) * PowerSeries.coeff (s * m) (powZ g_ps (c * m)) =
        c * PowerSeries.coeff (s * m - 1) (powZ g_ps (c * m - 1) * PowerSeries.derivative ℚ g_ps) := by
    intro m hm
    obtain ⟨t, ht⟩ : ∃ t, s * m = t + 1 := ⟨s * m - 1, by have := Nat.mul_pos hs hm; omega⟩
    have e : ∀ u v : ℤ, v = c * m + u - a →
        powZ g_ps (b * (r * m)) * powZ g_ps u * powZ g_ps (-a * (s * m + 1 : ℕ)) = powZ g_ps v := by
      intro u v h; rw [← powZ_add _ hg_ne, ← powZ_add _ hg_ne, h, hc]; congr 1; push_cast; ring
    have hprod : powZ g_ps (b * (r * m)) * PowerSeries.derivative ℚ (PowerSeries.X * g_ps ^ a) *
        ((g_ps ^ a)⁻¹) ^ (s * m + 1) = powZ g_ps (c * m) + PowerSeries.X *
          (PowerSeries.C (a : ℚ) * (powZ g_ps (c * m - 1) * PowerSeries.derivative ℚ g_ps)) := by
      have h1 : ((g_ps ^ a)⁻¹) ^ (s * m + 1) = powZ g_ps (-a * (s * m + 1 : ℕ)) := by
        rw [powZ_mul_int _ hg_ne, powZ_ofNat, powZ_neg _ hg_ne]; rfl
      have h2 := derivative_powZ g_ps hg_ne a
      rw [powZ_ofNat] at h2
      rw [h1, (PowerSeries.derivative ℚ).leibniz, h2, PowerSeries.derivative_X, smul_eq_mul,
        smul_eq_mul, mul_one, ← powZ_ofNat]
      simp only [Int.cast_natCast] at h2 ⊢
      linear_combination e a (c * m) (by ring) + PowerSeries.X * PowerSeries.C (a : ℚ) *
        PowerSeries.derivative ℚ g_ps * e (a - 1) (c * m - 1) (by ring)
    have hd := PowerSeries.coeff_derivative (powZ g_ps (c * m)) t
    rw [derivative_powZ _ hg_ne, mul_assoc, PowerSeries.coeff_C_mul] at hd
    have hcast : (t : ℚ) + 1 = s * m := by exact_mod_cast ht.symm
    rw [powerCoeff_eq_powZ F hF1, lagrange_coeff_eq (g_ps ^ a) _ (by simp [constantCoeff_g_ps]),
      powZ_subst _ _ (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF1])
        (PowerSeries.HasSubst.of_constantCoeff_zero' hX0) hX0, hF, ← powZ_mul_int _ hg_ne,
      hprod, map_add, ht, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, Nat.add_sub_cancel]
    refine ⟨rfl, mul_left_cancel₀ (show (m : ℚ) ≠ 0 by positivity) ?_⟩
    push_cast at hd
    linear_combination -hd - PowerSeries.coeff (t + 1) (powZ g_ps (c * m)) * hcast
  have hN : 0 < n * p ^ (k - 1) := Nat.mul_pos hn (Nat.pow_pos hp.pos)
  rcases eq_or_ne c 0 with h0 | hc0
  · subst h0
    have hdeg : ∀ m : ℕ, 0 < m → (powerCoeff F r s m : ℚ) = a * (2 * (-1) ^ (s * m) - 1) := by
      intro m hm
      obtain ⟨t, ht⟩ : ∃ t, s * m = t + 1 := ⟨s * m - 1, by have := Nat.mul_pos hs hm; omega⟩
      rw [(hPC m hm).1, ht, zero_mul, zero_sub, powZ_zero, powZ_neg_one, mul_comm g_ps⁻¹,
        log_deriv_g_ps, PowerSeries.coeff_one, Nat.add_sub_cancel, PowerSeries.coeff_mk]
      push_cast; simp
    have : (powerCoeff F r s (n * p ^ (k - 1) * p) : ℚ) = powerCoeff F r s (n * p ^ (k - 1)) := by
      rw [hdeg _ (Nat.mul_pos hN hp.pos), hdeg _ hN,
        show s * (n * p ^ (k - 1) * p) = s * (n * p ^ (k - 1)) * p by ring, pow_mul]
      rcases neg_one_pow_eq_or ℚ (s * (n * p ^ (k - 1))) with h1 | h1 <;>
        simp [h1, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    rw [show powerCoeff F r s _ = _ by exact_mod_cast this]
  · have hm : ∀ m : ℕ, 0 < m → (c : ℚ) * powerCoeff F r s m =
        b * r * PowerSeries.coeff (s * m) (powZ g_ps (c * m)) := by
      intro m hm
      obtain ⟨h1, h2⟩ := hPC m hm
      linear_combination c * h1 + PowerSeries.coeff (s * m) (powZ g_ps (c * m)) * hcq - a * h2
    have hd : DivP p (3 * k) ((powerCoeff F r s (n * p ^ (k - 1) * p) -
        powerCoeff F r s (n * p ^ (k - 1)) : ℤ) : ℚ) := by
      rw [show ((powerCoeff F r s (n * p ^ (k - 1) * p) - powerCoeff F r s (n * p ^ (k - 1)) : ℤ) : ℚ)
          = ((b * r : ℤ) : ℚ) * (PowerSeries.coeff (s * (n * p ^ (k - 1) * p))
              (powZ g_ps (c * ((n * p ^ (k - 1) * p : ℕ) : ℤ))) -
            PowerSeries.coeff (s * (n * p ^ (k - 1))) (powZ g_ps (c * (n * p ^ (k - 1) : ℕ)))) / c by
        rw [eq_div_iff (by exact_mod_cast hc0), Int.cast_sub, Int.cast_mul]
        linear_combination hm _ (Nat.mul_pos hN hp.pos) - hm _ hN]
      exact DivP.div_int_of_padic hp hc0
        (by simpa using (DivP.int_zero p hp (b * r)).mul hp (W_supercong hp hp5 hc0 hs hn hk)) le_rfl
    exact (Int.modEq_iff_dvd.2 (DivP.to_int_dvd hp hd)).symm

private theorem main_proof :
    ∀ (r : ℤ) (s p n k : ℕ), 0 < s → p.Prime → 5 ≤ p → 0 < n → 0 < k →
      (powerCoeff A r s (n * p ^ k) ≡ powerCoeff A r s (n * p ^ (k - 1))
        [ZMOD (p : ℤ) ^ (3 * k)]) ∧
      (powerCoeff B r s (n * p ^ k) ≡ powerCoeff B r s (n * p ^ (k - 1))
        [ZMOD (p : ℤ) ^ (3 * k)]) := by
  intro r s p n k hs hp hp5 hn hk
  rw [show n * p ^ k = n * p ^ (k - 1) * p by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]]
  exact ⟨key_cong A 2 (-1) constantCoeff_A (by rw [powZ_neg_one]; exact A_q_subst_x_ps) r _ s p n k
      rfl hs hp hp5 hn hk,
    key_cong B 1 1 constantCoeff_B (by rw [pow_one, powZ_one]; exact B_q_subst_y_ps) r _ s p n k
      rfl hs hp hp5 hn hk⟩

end Proof

end OMA.S_oeis_a079489

theorem OMA.solution : type_of% @OMA.S_oeis_a079489.main :=
  OMA.S_oeis_a079489.Proof.main_proof
