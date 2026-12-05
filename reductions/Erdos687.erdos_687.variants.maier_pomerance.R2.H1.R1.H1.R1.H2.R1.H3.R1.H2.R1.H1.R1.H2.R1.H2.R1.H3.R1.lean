import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @carterleffen

/-!
# Guarded-hard bad aligning prime fraction via small-H and large-H pattern models

Reduce the per-cofactor guarded-hard bad aligning prime fraction (`H3`) to four modular pillars:
1. `H1`: small-H prime-to-model domination (Brun-Titchmarsh + PNT) and progression sieve-tail upper bound,
2. `H2`: uniform second-moment Chebyshev bound on the small-H joint residue model,
3. `H3`: large-H prime-to-full-pattern domination (Kloosterman/hyperbola dispersion + PNT),
4. `H4`: uniform second-moment Chebyshev bound on the large-H full-pattern law.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop :=
 (∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ᶠ z : ℝ in atTop,
   let L := log z; let w := L / (log L) ^ 2; let Z := exp (L / log L)
   ∀ (R θ : ℝ) (H : ℕ) (C0 : ℤ), z ^ α ≤ R → ξ / 4 ≤ θ → θ ≤ ξ → 0 < H →
    Int.gcd C0 (H : ℤ) = 1 → (H : ℝ) ≤ R ^ ((4 : ℝ) / 5) →
    max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
    let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
    let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
    let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
    let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R))
    let mlen := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
    let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
      (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
    let aw := (H : ℝ) / ((H.totient : ℝ) * mlen * (d0 : ℝ) * (d1.totient : ℝ))
    0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
    ∀ E : ℤ × ℕ × ℕ → Prop,
     ((P.filter fun p => H.Coprime p ∧
       let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
       E ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)).card : ℝ) / (P.card : ℝ) ≤
     C * ((U.filter E).card : ℝ) * aw) ∧
 (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ w0 : ℝ, 2 ≤ w0 ∧
   ∀ (J N : ℕ) (w M : ℝ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ),
    w0 ≤ w → w ^ η ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
    (∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → step.Coprime t) →
    (((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
      ¬Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ)).card : ℝ) ≤
    C * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))

def H2 : Prop := ∀ a η τ : ℝ, 0 < a → 0 < η → 0 < τ → ∃ Cs : ℝ, 0 < Cs ∧
 ∀ ξ : ℝ, 0 < ξ → ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧
  ∀ (R : ℝ), 0 < R → ∀ (H qA : ℕ), 0 < H → ∀ (C0 : ℤ), Int.gcd C0 (H : ℤ) = 1 →
   ∀ (β δ : ∀ t : ℕ, ZMod t),
   let Q0 := (Nat.primesLE ⌊w⌋₊).filter (· ∣ H)
   let Q1 := (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H)
   let d0 := ∏ t ∈ Q0, t; let d1 := ∏ t ∈ Q1, t
   (∀ t ∈ Q1, qA.Coprime t) →
   let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R))
   let mlen := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
   ξ * w ^ Cs ≤ mlen →
   ∀ J : ℕ, w ^ a ≤ (J : ℝ) →
   let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
     (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
   let aw := (H : ℝ) / ((H.totient : ℝ) * mlen * (d0 : ℝ) * (d1.totient : ℝ))
   let V := ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)
   let surv := fun (j : ℕ) (v : ℤ × ℕ × ℕ) =>
     (∀ t ∈ Q0, (v.2.2 : ZMod t) + (C0 : ZMod t) * (v.1 : ZMod t)⁻¹ * (j : ZMod t) ≠ β t) ∧
     (∀ t ∈ Q1, (v.2.1 : ZMod t) * (qA : ZMod t) * ((v.1 : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
   ((U.filter fun v => η * ((J : ℝ) * V) ≤
     |(((range J).filter fun j => surv j v).card : ℝ) - (J : ℝ) * V|).card : ℝ) * aw ≤ τ

def H3 : Prop := ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
 ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop,
  1 < z ∧
  let L := log z; let w := L / (log L) ^ 2; let Z := exp (L / log L)
  ∀ (R θ : ℝ), z ^ α ≤ R → ξ / 4 ≤ θ → θ ≤ ξ →
   ∀ (H : ℕ) (C0 : ℤ), 2 ≤ H → Int.gcd C0 (H : ℤ) = 1 →
    R ^ ((4 : ℝ) / 5) ≤ (H : ℝ) → (H : ℝ) ≤ R * Z ^ 11 →
    max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
    let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
    let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
    let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
    let Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
      ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
    0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
    ∀ E : ℕ × ℕ × ℕ × ℕ → Prop,
     ((P.filter fun p => H.Coprime p ∧
       let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
       E (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card : ℝ) / (P.card : ℝ) ≤
     C * ((Fset.filter E).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) + ε

def H4 : Prop := ∀ a η τ : ℝ, 0 < a → 0 < η → 0 < τ → ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧
 ∀ (H qA : ℕ) (β δ : ∀ t : ℕ, ZMod t),
  let Q0 := (Nat.primesLE ⌊w⌋₊).filter (· ∣ H)
  let Q1 := (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H)
  let d0 := ∏ t ∈ Q0, t; let d1 := ∏ t ∈ Q1, t
  (∀ t ∈ Q1, qA.Coprime t) →
  ∀ J : ℕ, w ^ a ≤ (J : ℝ) →
  let Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
    ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
  let V := ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)
  let surv := fun (j : ℕ) (v : ℕ × ℕ × ℕ × ℕ) =>
    (∀ t ∈ Q0, (v.2.1 : ZMod t) + (v.1 : ZMod t) * (j : ZMod t) ≠ β t) ∧
    (∀ t ∈ Q1, (v.2.2.1 : ZMod t) * (qA : ZMod t) * ((v.2.2.2 : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
  ((Fset.filter fun v => η * ((J : ℝ) * V) ≤
    |(((range J).filter fun j => surv j v).card : ℝ) - (J : ℝ) * V|).card : ℝ) /
    ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) ≤ τ

section

private lemma log_le_rpow_div {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma tendsto_w_atTop :
    Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16] with z hz
  have hL : 0 < log z := by linarith
  have hlogL : 0 < log (log z) := log_pos (by linarith)
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : (log (log z)) ^ 2 ≤ 16 * (log z) ^ ((1 : ℝ) / 2) := by
    have h1 : (log (log z)) ^ 2 ≤ ((log z) ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogL.le hle 2
    calc (log (log z)) ^ 2 ≤ 16 * ((log z) ^ ((1 : ℝ) / 4)) ^ 2 := by linarith
      _ = 16 * (log z) ^ ((1 : ℝ) / 2) := by
        rw [← rpow_natCast ((log z) ^ ((1 : ℝ) / 4)) 2, ← rpow_mul hL.le]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos hlogL)]
  calc 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (log (log z)) ^ 2
      ≤ 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (16 * (log z) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = (log z) ^ ((1 : ℝ) / 2) * (log z) ^ ((1 : ℝ) / 2) := by ring
    _ = log z := by rw [← rpow_add hL]; norm_num

private lemma smallEuler_ge_inv (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ ∏ t ∈ Nat.primesLE n, (1 - (t : ℝ)⁻¹) := by
  have hprod_Icc : (∏ k ∈ Icc 2 n, (1 - (k : ℝ)⁻¹)) = 1 / (n : ℝ) := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · norm_num
      · have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hnot : m + 1 ∉ Icc 2 m := by simp
        rw [hIcc, Finset.prod_insert hnot, ih hm]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hm0, hm1]
        ring
  have hsub : Nat.primesLE n ⊆ Icc 2 n := fun t ht => by
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp ht
    exact mem_Icc.mpr ⟨hp.two_le, hle⟩
  rw [← hprod_Icc, ← Finset.prod_sdiff hsub]
  have h0 : 0 ≤ ∏ t ∈ Nat.primesLE n, (1 - (t : ℝ)⁻¹) := Finset.prod_nonneg fun t ht => by
    have h2 : (2 : ℝ) ≤ t := by exact_mod_cast (Nat.mem_primesLE.mp ht).2.two_le
    have : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hle1 : ∏ t ∈ Icc 2 n \ Nat.primesLE n, (1 - (t : ℝ)⁻¹) ≤ 1 :=
    Finset.prod_le_one (fun t ht => by
      have h2 : (2 : ℝ) ≤ t := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp ht).1).1
      have : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith)
      (fun t ht => by
        have hpos : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg t)
        linarith)
  nlinarith

private lemma smallEuler_floor_ge_inv (w : ℝ) (hw : 2 ≤ w) :
    (1 : ℝ) / w ≤ ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) := by
  have hn1 : 1 ≤ ⌊w⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hfl_pos : (0 : ℝ) < (⌊w⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊w⌋₊)
  exact (div_le_div_of_nonneg_left zero_le_one hfl_pos (Nat.floor_le (by linarith))).trans
    (smallEuler_ge_inv ⌊w⌋₊ hn1)

private lemma mem_primeBin_iff {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (p : ℕ) :
    p ∈ (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊) ↔
      p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1 + θ) * R := by
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  have h1 : 0 ≤ (1 + θ) * R := by positivity
  constructor
  · rintro ⟨⟨hle, hp⟩, hnot⟩
    refine ⟨hp, ?_, (Nat.le_floor_iff h1).mp hle⟩
    by_contra hleR
    exact hnot ⟨(Nat.le_floor_iff hR).mpr (not_lt.mp hleR), hp⟩
  · rintro ⟨hp, hgt, hle⟩
    exact ⟨⟨(Nat.le_floor_iff h1).mpr hle, hp⟩, fun h => not_le.mpr hgt ((Nat.le_floor_iff hR).mp h.1)⟩

private lemma subset_card_of_fraction (A P : Finset ℕ) (hAP : A ⊆ P) (ρ : ℝ)
    (hfrac : (A.card : ℝ) / (P.card : ℝ) ≤ ρ) : (A.card : ℝ) ≤ ρ * (P.card : ℝ) := by
  by_cases hP : P.card = 0
  · have hP0 := Finset.card_eq_zero.mp hP
    have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => by simpa [hP0] using hAP ha)
    simp only [hA0, Finset.card_empty, Nat.cast_zero, hP, mul_zero, le_refl]
  · have hPC : (0 : ℝ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero hP
    exact (div_le_iff₀ hPC).mp hfrac

private lemma nat_mod_cast_eq {M t n : ℕ} (htM : t ∣ M) :
    ((n % M : ℕ) : ZMod t) = (n : ZMod t) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd htM (Nat.mod_modEq n M))

private lemma int_emod_toNat_cast_eq {M t : ℕ} (hM : 0 < M) (htM : t ∣ M) (m : ℤ) :
    (((m % (M : ℤ)).toNat : ℕ) : ZMod t) = (m : ZMod t) := by
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : (((m % (M : ℤ)).toNat : ℕ) : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hM0)
  have h2 : (m % (M : ℤ)) ≡ m [ZMOD (t : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr htM) (Int.mod_modEq m (M : ℤ))
  have h3 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h2
  rwa [← h1, Int.cast_natCast] at h3

private lemma effective_arith_props (a : ℕ → ℕ) (r : ℚ) (qf h : ℕ)
    (hqf : Squarefree qf) (hh_mod : ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t]) :
    let al := fun (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let qB := ∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t
    let H := r.den * qB
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    qA * qB = qf ∧ r.den * qf = qA * H ∧ 0 < H ∧
    (qA : ℤ) * C0 = (r.den : ℤ) * (h : ℤ) - r.num ∧
    Int.gcd C0 (H : ℤ) = 1 ∧
    (∀ p : ℕ, p.Prime → qf.Coprime p → al p → H.Coprime p) := by
  intro al qA qB H C0
  have hqA_qB : qA * qB = qf := by
    dsimp only [qA, qB]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_of_squarefree hqf
  have hden_qf : r.den * qf = qA * H := by
    dsimp only [H]; rw [← hqA_qB]; ring
  have hqB_pos : 0 < qB := Finset.prod_pos fun t ht =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).pos
  have hH_pos : 0 < H := Nat.mul_pos r.pos hqB_pos
  have hqA_dvd : (qA : ℤ) ∣ (r.den : ℤ) * (h : ℤ) - r.num := by
    have hnat : ∀ t ∈ qf.primeFactors.filter al, (t : ℤ) ∣ (r.den : ℤ) * (h : ℤ) - r.num := by
      intro t ht
      obtain ⟨hpf, hal⟩ := mem_filter.mp ht
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hhZ : (h : ZMod t) = (a t : ZMod t) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hh_mod t hpf)
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hhZ]
      exact sub_eq_zero.mpr hal
    have hprod_dvd : ∀ s : Finset ℕ, (∀ t ∈ s, t.Prime) →
        (∀ t ∈ s, (t : ℤ) ∣ (r.den : ℤ) * (h : ℤ) - r.num) →
        ((∏ t ∈ s, t : ℕ) : ℤ) ∣ (r.den : ℤ) * (h : ℤ) - r.num := by
      intro s hs hdiv
      induction s using Finset.induction with
      | empty => simp
      | @insert t s hts ih =>
        rw [Finset.prod_insert hts, Nat.cast_mul]
        have htp : t.Prime := hs t (mem_insert_self t s)
        have hcop : IsCoprime (t : ℤ) ((∏ u ∈ s, u : ℕ) : ℤ) := by
          apply Int.isCoprime_iff_gcd_eq_one.mpr
          rw [Int.gcd_natCast_natCast]
          exact Nat.coprime_prod_right_iff.mpr fun u hu =>
            (Nat.coprime_primes htp (hs u (mem_insert_of_mem hu))).mpr (fun he => hts (he ▸ hu))
        exact hcop.mul_dvd (hdiv t (mem_insert_self t s))
          (ih (fun u hu => hs u (mem_insert_of_mem hu)) (fun u hu => hdiv u (mem_insert_of_mem hu)))
    exact hprod_dvd _ (fun t ht => Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1) hnat
  have hqA_C0 : (qA : ℤ) * C0 = (r.den : ℤ) * (h : ℤ) - r.num := by
    dsimp only [C0]; rw [mul_comm]; exact Int.ediv_mul_cancel hqA_dvd
  have hgcd_num_H : ((r.den : ℤ) * (h : ℤ) - r.num).natAbs.Coprime H := by
    apply Nat.coprime_of_dvd
    intro p hp hpdvd hpH
    have hp_int : (p : ℤ) ∣ (r.den : ℤ) * (h : ℤ) - r.num := Int.natCast_dvd.mpr hpdvd
    rcases hp.dvd_mul.mp hpH with hpden | hpqB
    · have hpdenZ : (p : ℤ) ∣ (r.den : ℤ) := by exact_mod_cast hpden
      have hpnumZ : (p : ℤ) ∣ r.num := by
        have := dvd_sub (dvd_mul_of_dvd_left hpdenZ (h : ℤ)) hp_int
        rwa [sub_sub_cancel] at this
      have hpnum : p ∣ r.num.natAbs := Int.natCast_dvd.mp hpnumZ
      exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd hpnum hpden)
    · obtain ⟨t, ht, hpt⟩ := (Prime.dvd_finsetProd_iff hp.prime (g := fun t => t)).mp hpqB
      obtain ⟨hpf, hnal⟩ := mem_filter.mp ht
      have htp : t.Prime := Nat.prime_of_mem_primeFactors hpf
      have hpeq : p = t := (Nat.prime_dvd_prime_iff_eq hp htp).mp hpt
      subst hpeq
      have hZ0 : (((r.den : ℤ) * (h : ℤ) - r.num : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_int
      have hhZ : (h : ZMod p) = (a p : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hh_mod p hpf)
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hhZ] at hZ0
      exact hnal (sub_eq_zero.mp hZ0)
  have hgcd_C0 : Int.gcd C0 (H : ℤ) = 1 := by
    have hdiv : C0 ∣ (r.den : ℤ) * (h : ℤ) - r.num := ⟨(qA : ℤ), by rw [mul_comm C0, hqA_C0]⟩
    have hcop : C0.natAbs.Coprime H := hgcd_num_H.of_dvd_left (Int.natAbs_dvd_natAbs.mpr hdiv)
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hcop.gcd_eq_one
  have hHp : ∀ p : ℕ, p.Prime → qf.Coprime p → al p → H.Coprime p := by
    intro p hp hqp halp
    have hden_cop : r.den.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
      have hd0 : (r.den : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      dsimp only [al] at halp
      rw [hd0, zero_mul] at halp
      have hnum_dvd : (p : ℤ) ∣ r.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp halp.symm
      exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hnum_dvd) hdvd)
    have hqB_cop : qB.Coprime p := hqp.of_dvd_left ⟨qA, by rw [mul_comm, hqA_qB]⟩
    exact hden_cop.mul_left hqB_cop
  exact ⟨hqA_qB, hden_qf, hH_pos, hqA_C0, hgcd_C0, hHp⟩

private lemma effective_km_props (H p : ℕ) (C0 : ℤ) (hp : 0 < p) (hHp : H.Coprime p) :
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let m := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
    k < p ∧ (p : ℤ) * m = C0 + (H : ℤ) * (k : ℤ) := by
  intro k m
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hmod_nn : 0 ≤ (-C0 * Nat.gcdA H p) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hmod_lt : (-C0 * Nat.gcdA H p) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hk_cast : (k : ℤ) = (-C0 * Nat.gcdA H p) % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hk_lt : k < p := by
    have : (k : ℤ) < (p : ℤ) := hk_cast.symm ▸ hmod_lt
    exact_mod_cast this
  have hbez := Nat.gcd_eq_gcd_ab H p
  rw [hHp.gcd_eq_one] at hbez
  have hdvd : (p : ℤ) ∣ C0 + (H : ℤ) * (k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hH_inv : (H : ZMod p) * (Nat.gcdA H p : ZMod p) = 1 := by
      have hz := congrArg (fun x : ℤ => (x : ZMod p)) hbez
      simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero] at hz
      exact hz.symm
    have hkZ : (k : ZMod p) = -(C0 : ZMod p) * (Nat.gcdA H p : ZMod p) := by
      have h1 : (k : ℤ) ≡ -C0 * Nat.gcdA H p [ZMOD (p : ℤ)] := by
        rw [hk_cast]; exact Int.mod_modEq _ _
      have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h1
      simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_neg] using h2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hkZ]
    calc (C0 : ZMod p) + (H : ZMod p) * (-(C0 : ZMod p) * (Nat.gcdA H p : ZMod p))
        = (C0 : ZMod p) - (C0 : ZMod p) * ((H : ZMod p) * (Nat.gcdA H p : ZMod p)) := by ring
      _ = 0 := by rw [hH_inv]; ring
  refine ⟨hk_lt, ?_⟩
  dsimp only [m]; rw [mul_comm]; exact Int.ediv_mul_cancel hdvd

private lemma modulus_count_eq_prog_card (Y : ℕ) (Qs : Finset ℕ) (a : ℕ → ℕ)
    (r : ℚ) (qf h p : ℕ) (hqf : Squarefree qf) (hp : p.Prime) (hqp : qf.Coprime p)
    (hh1 : 1 ≤ h) (hh2 : h ≤ qf) (hh_mod : ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t])
    (hal : (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)) :
    let al := fun (q : ℕ) => (r.den : ZMod q) * (a q : ZMod q) = (r.num : ZMod q)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let b := h + qf * k
    let N := if b ≤ Y then (Y - b) / (p * qf) + 1 else 0
    1 ≤ b ∧ b ≤ p * qf ∧
    ((Icc 1 Y).filter fun n => (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ∧
      ∀ t ∈ Qs, ¬(n ≡ a t [MOD t])).card =
    ((range N).filter fun j => ∀ t ∈ Qs, ¬(b + p * qf * j ≡ a t [MOD t])).card := by
  intro al qA H C0 k b N
  obtain ⟨_, hden_qf, _, hqA_C0, _, hHp_fn⟩ := effective_arith_props a r qf h hqf hh_mod
  have hHp : H.Coprime p := hHp_fn p hp hqp hal
  obtain ⟨hk_lt, hpm_eq⟩ := effective_km_props H p C0 hp.pos hHp
  have hb1 : 1 ≤ b := by dsimp only [b]; omega
  have hb2 : b ≤ p * qf := by
    dsimp only [b]
    have h1 : k + 1 ≤ p := hk_lt
    nlinarith
  refine ⟨hb1, hb2, ?_⟩
  have hpf_mul : (p * qf).primeFactors = insert p qf.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hqf.ne_zero, hp.primeFactors]
    ext t; simp
  have hmod_b_p : b ≡ a p [MOD p] := by
    have hden_cop : r.den.Coprime p := hHp.of_dvd_left (dvd_mul_right _ _)
    have : Fact p.Prime := ⟨hp⟩
    have hd0 : (r.den : ZMod p) ≠ 0 := by
      intro hd; exact (hp.coprime_iff_not_dvd.mp hden_cop.symm) ((ZMod.natCast_eq_zero_iff _ _).mp hd)
    have heqZ : (r.den : ℤ) * (b : ℤ) = r.num + (qA : ℤ) * ((p : ℤ) * ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ))) := by
      rw [hpm_eq]
      have hD : (r.den : ℤ) * (qf : ℤ) = (qA : ℤ) * (H : ℤ) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hden_qf]
      dsimp only [b]; push_cast
      linear_combination -hqA_C0 + (k : ℤ) * hD
    have hZ := congrArg (fun x : ℤ => (x : ZMod p)) heqZ
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, ZMod.natCast_self, zero_mul,
      mul_zero, add_zero] at hZ
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_left_cancel₀ hd0 (hZ.trans hal.symm))
  have hmod_b : ∀ t ∈ (p * qf).primeFactors, b ≡ a t [MOD t] := by
    intro t ht
    rw [hpf_mul, mem_insert] at ht
    rcases ht with rfl | hqf_t
    · exact hmod_b_p
    · have ht_dvd : t ∣ qf := Nat.dvd_of_mem_primeFactors hqf_t
      have h1 : b ≡ h [MOD t] := by
        dsimp only [b]
        simpa only [add_zero] using (Nat.ModEq.refl h).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht_dvd k))
      exact h1.trans (hh_mod t hqf_t)
  have hsq_pqf : Squarefree (p * qf) := by
    rw [Nat.squarefree_mul hqp.symm]; exact ⟨hp.squarefree, hqf⟩
  have hiff : ∀ n : ℕ, (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ↔ n ≡ b [MOD p * qf] := by
    intro n
    constructor
    · intro hn
      have hdiv : ∀ t ∈ (p * qf).primeFactors, t ∣ Int.natAbs ((n : ℤ) - (b : ℤ)) := by
        intro t ht
        have hnt : n ≡ b [MOD t] := (hn t ht).trans (hmod_b t ht).symm
        exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hnt).symm)
      have hprod : (p * qf) ∣ Int.natAbs ((n : ℤ) - (b : ℤ)) := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq_pqf]
        exact Finset.prod_primes_dvd _ (fun t ht => (Nat.prime_of_mem_primeFactors ht).prime) hdiv
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hprod)).symm
    · intro hn t ht
      exact (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors ht) hn).trans (hmod_b t ht)
  let φ : ℕ → ℕ := fun j => b + p * qf * j
  have hstep_pos : 0 < p * qf := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hqf.ne_zero)
  have hinj : Function.Injective φ := fun j1 j2 heq => by
    dsimp only [φ] at heq
    exact Nat.eq_of_mul_eq_mul_left hstep_pos (Nat.add_left_cancel heq)
  have himg : (Icc 1 Y).filter (fun n => (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ∧
      ∀ t ∈ Qs, ¬(n ≡ a t [MOD t])) =
      ((range N).filter (fun j => ∀ t ∈ Qs, ¬(b + p * qf * j ≡ a t [MOD t]))).image φ := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image, mem_range, hiff]
    constructor
    · rintro ⟨⟨hn1, hnY⟩, hmod, hav⟩
      have hbn : b ≤ n := by
        by_contra hlt
        have hlt' : n < b := not_le.mp hlt
        have h1 : n % (p * qf) = b % (p * qf) := hmod
        rcases eq_or_lt_of_le hb2 with hbeq | hblt
        · rw [hbeq, Nat.mod_self] at h1
          have hdvd : p * qf ∣ n := Nat.dvd_of_mod_eq_zero h1
          have : p * qf ≤ n := Nat.le_of_dvd (by omega) hdvd
          omega
        · rw [Nat.mod_eq_of_lt (hlt'.trans hblt), Nat.mod_eq_of_lt hblt] at h1
          omega
      have hdvd : p * qf ∣ n - b := by
        have h1 : (b : ℤ) ≡ (n : ℤ) [ZMOD (p * qf : ℤ)] := Int.natCast_modEq_iff.mpr hmod.symm
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h1
        have hc_nn : 0 ≤ c := by
          have : (0 : ℤ) ≤ (p * qf : ℤ) * c := by linarith [show (b : ℤ) ≤ n from by exact_mod_cast hbn]
          exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hstep_pos)
        refine ⟨c.toNat, ?_⟩
        have : ((n - b : ℕ) : ℤ) = ((p * qf * c.toNat : ℕ) : ℤ) := by
          rw [Nat.cast_sub hbn, Nat.cast_mul, Int.toNat_of_nonneg hc_nn]; exact hc
        exact_mod_cast this
      obtain ⟨j, hj⟩ := hdvd
      have hneq : φ j = n := by dsimp only [φ]; omega
      refine ⟨j, ⟨?_, by change ∀ t ∈ Qs, ¬φ j ≡ a t [MOD t]; rw [hneq]; exact hav⟩, hneq⟩
      have hbY : b ≤ Y := hbn.trans hnY
      dsimp only [N]; rw [if_pos hbY]
      have : p * qf * j ≤ Y - b := by omega
      have hjle : j ≤ (Y - b) / (p * qf) := (Nat.le_div_iff_mul_le hstep_pos).mpr (by rw [mul_comm]; exact this)
      omega
    · rintro ⟨j, ⟨hjN, hav⟩, rfl⟩
      have hbY : b ≤ Y := by
        by_contra hlt; dsimp only [N] at hjN; rw [if_neg hlt] at hjN; omega
      dsimp only [N] at hjN; rw [if_pos hbY] at hjN
      have hjle : j ≤ (Y - b) / (p * qf) := by omega
      have hmul : p * qf * j ≤ Y - b := by
        have := (Nat.le_div_iff_mul_le hstep_pos).mp hjle; linarith
      refine ⟨⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, ?_, hav⟩
      dsimp only [φ]
      simpa only [add_zero] using (Nat.ModEq.refl b).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p * qf) j))
  rw [himg, Finset.card_image_of_injective _ hinj]

private lemma model_survives_iff_actual (w : ℝ) (hw : 0 ≤ w) (a : ℕ → ℕ) (r : ℚ) (qf h p : ℕ)
    (hqf : Squarefree qf) (hp : p.Prime) (hqp : qf.Coprime p) (_hwp : w < (p : ℝ))
    (hQLarge : ∀ t ∈ qf.primeFactors, w < (t : ℝ))
    (hh_mod : ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t])
    (hal : (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)) :
    let Qs := Nat.primesLE ⌊w⌋₊
    let al := fun (q : ℕ) => (r.den : ZMod q) * (a q : ZMod q) = (r.num : ZMod q)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let m := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
    let b := h + qf * k
    let Q0 := Qs.filter (· ∣ H)
    let Q1 := Qs.filter (fun t => ¬t ∣ H)
    let d0 := ∏ t ∈ Q0, t; let d1 := ∏ t ∈ Q1, t
    let β : ∀ t : ℕ, ZMod t := fun t => ((a t : ZMod t) - (h : ZMod t)) * (qf : ZMod t)⁻¹
    let δ : ∀ t : ℕ, ZMod t := fun t => (r.den : ZMod t) * (a t : ZMod t) - (r.num : ZMod t)
    ∀ j : ℕ,
      (∀ t ∈ Qs, ¬(b + p * qf * j ≡ a t [MOD t])) ↔
      ((∀ t ∈ Q0, ((k % d0 : ℕ) : ZMod t) + (C0 : ZMod t) * (m : ZMod t)⁻¹ * (j : ZMod t) ≠ β t) ∧
       (∀ t ∈ Q1, ((p % d1 : ℕ) : ZMod t) * (qA : ZMod t) * ((m : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)) := by
  intro Qs al qA H C0 k m b Q0 Q1 d0 d1 β δ j
  obtain ⟨_, hden_qf, _, hqA_C0, hgcd_C0, hHp_fn⟩ := effective_arith_props a r qf h hqf hh_mod
  have hHp : H.Coprime p := hHp_fn p hp hqp hal
  obtain ⟨_, hpm_eq⟩ := effective_km_props H p C0 hp.pos hHp
  have hqf_cop : ∀ t ∈ Qs, qf.Coprime t := fun t ht => by
    obtain ⟨htle, htp⟩ := Nat.mem_primesLE.mp ht
    rw [Nat.coprime_comm, htp.coprime_iff_not_dvd]; intro hdvd
    have htw : (t : ℝ) ≤ w := (Nat.le_floor_iff hw).mp htle
    have hgt := hQLarge t (Nat.mem_primeFactors.mpr ⟨htp, hdvd, hqf.ne_zero⟩)
    linarith
  have hm_cop_H : m.natAbs.Coprime H := by
    apply Nat.coprime_of_dvd; intro t ht htm htH
    have h1 : (t : ℤ) ∣ C0 := by
      have htmZ : (t : ℤ) ∣ m := Int.natCast_dvd.mpr htm
      have htHZ : (t : ℤ) ∣ (H : ℤ) := by exact_mod_cast htH
      have := dvd_sub (dvd_mul_of_dvd_right htmZ (p : ℤ)) (dvd_mul_of_dvd_left htHZ (k : ℤ))
      rwa [hpm_eq, add_sub_cancel_right] at this
    have h2 : t ∣ Nat.gcd C0.natAbs H := Nat.dvd_gcd (Int.natCast_dvd.mp h1) htH
    have hg : Nat.gcd C0.natAbs H = 1 := by simpa only [Int.gcd_def, Int.natAbs_natCast] using hgcd_C0
    rw [hg] at h2; exact ht.not_dvd_one h2
  have hpart : (∀ t ∈ Qs, ¬(b + p * qf * j ≡ a t [MOD t])) ↔
      (∀ t ∈ Q0, ¬(b + p * qf * j ≡ a t [MOD t])) ∧ (∀ t ∈ Q1, ¬(b + p * qf * j ≡ a t [MOD t])) := by
    constructor
    · intro h1; exact ⟨fun t ht => h1 t (mem_filter.mp ht).1, fun t ht => h1 t (mem_filter.mp ht).1⟩
    · rintro ⟨h0, h1⟩ t ht
      by_cases hd : t ∣ H
      · exact h0 t (mem_filter.mpr ⟨ht, hd⟩)
      · exact h1 t (mem_filter.mpr ⟨ht, hd⟩)
  rw [hpart]
  apply and_congr
  · apply forall₂_congr; intro t ht
    obtain ⟨htQs, htH⟩ := mem_filter.mp ht
    have htp : t.Prime := (Nat.mem_primesLE.mp htQs).2
    have : Fact t.Prime := ⟨htp⟩
    have hqt : (qf : ZMod t) ≠ 0 := by
      intro h0; exact (htp.coprime_iff_not_dvd.mp (hqf_cop t htQs).symm) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hm_t : (m : ZMod t) ≠ 0 := by
      intro h0
      have hdvd : t ∣ m.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
      exact htp.not_dvd_one ((hm_cop_H.of_dvd_right htH).gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    have hp_eq : (p : ZMod t) = (C0 : ZMod t) * (m : ZMod t)⁻¹ := by
      have hH0 : (H : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr htH
      have h1 := congrArg (fun x : ℤ => (x : ZMod t)) hpm_eq
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, hH0, zero_mul, add_zero] at h1
      rw [← h1, mul_assoc, mul_inv_cancel₀ hm_t, mul_one]
    rw [nat_mod_cast_eq (Finset.dvd_prod_of_mem _ ht), ← hp_eq]
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp only [b, β]; push_cast
    apply not_congr
    constructor
    · intro he
      have h1 : (qf : ZMod t) * ((k : ZMod t) + (p : ZMod t) * (j : ZMod t)) = (a t : ZMod t) - (h : ZMod t) := by
        linear_combination he
      rw [← h1, mul_comm (qf : ZMod t), mul_assoc, mul_inv_cancel₀ hqt, mul_one]
    · intro he
      have h1 := congrArg (fun x : ZMod t => (qf : ZMod t) * x) he
      rw [mul_comm ((a t : ZMod t) - (h : ZMod t)), ← mul_assoc, mul_inv_cancel₀ hqt, one_mul] at h1
      linear_combination h1
  · apply forall₂_congr; intro t ht
    obtain ⟨htQs, htH⟩ := mem_filter.mp ht
    have htp : t.Prime := (Nat.mem_primesLE.mp htQs).2
    have : Fact t.Prime := ⟨htp⟩
    have hden_t : (r.den : ZMod t) ≠ 0 := by
      intro h0
      have hdvd : t ∣ r.den := (ZMod.natCast_eq_zero_iff _ _).mp h0
      exact htH (dvd_mul_of_dvd_left hdvd _)
    rw [nat_mod_cast_eq (Finset.dvd_prod_of_mem _ ht), ← ZMod.natCast_eq_natCast_iff]
    have hprog : (r.den : ℤ) * ((b + p * qf * j : ℕ) : ℤ) =
        r.num + (p : ℤ) * (qA : ℤ) * (m + (H : ℤ) * (j : ℤ)) := by
      have hD : (r.den : ℤ) * (qf : ℤ) = (qA : ℤ) * (H : ℤ) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hden_qf]
      dsimp only [b]; push_cast
      linear_combination -hqA_C0 + ((k : ℤ) + (p : ℤ) * (j : ℤ)) * hD - (qA : ℤ) * hpm_eq
    have hprogZ := congrArg (fun x : ℤ => (x : ZMod t)) hprog
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add] at hprogZ
    dsimp only [δ]
    apply not_congr
    constructor
    · intro he
      rw [he] at hprogZ
      linear_combination -hprogZ
    · intro he
      apply mul_left_cancel₀ hden_t
      linear_combination hprogZ + he

private lemma full_survives_iff_actual (w : ℝ) (hw : 0 ≤ w) (a : ℕ → ℕ) (r : ℚ) (qf h p : ℕ)
    (hqf : Squarefree qf) (hp : p.Prime) (hqp : qf.Coprime p) (hwp : w < (p : ℝ))
    (hQLarge : ∀ t ∈ qf.primeFactors, w < (t : ℝ))
    (hh_mod : ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t])
    (hal : (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)) :
    let Qs := Nat.primesLE ⌊w⌋₊
    let al := fun (q : ℕ) => (r.den : ZMod q) * (a q : ZMod q) = (r.num : ZMod q)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let m := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
    let b := h + qf * k
    let Q0 := Qs.filter (· ∣ H)
    let Q1 := Qs.filter (fun t => ¬t ∣ H)
    let d0 := ∏ t ∈ Q0, t; let d1 := ∏ t ∈ Q1, t
    let β : ∀ t : ℕ, ZMod t := fun t => ((a t : ZMod t) - (h : ZMod t)) * (qf : ZMod t)⁻¹
    let δ : ∀ t : ℕ, ZMod t := fun t => (r.den : ZMod t) * (a t : ZMod t) - (r.num : ZMod t)
    ∀ j : ℕ,
      (∀ t ∈ Qs, ¬(b + p * qf * j ≡ a t [MOD t])) ↔
      ((∀ t ∈ Q0, ((k % d0 : ℕ) : ZMod t) + ((p % d0 : ℕ) : ZMod t) * (j : ZMod t) ≠ β t) ∧
       (∀ t ∈ Q1, ((p % d1 : ℕ) : ZMod t) * (qA : ZMod t) *
         ((((m % (d1 : ℤ)).toNat : ℕ) : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)) := by
  intro Qs al qA H C0 k m b Q0 Q1 d0 d1 β δ j
  rw [model_survives_iff_actual w hw a r qf h p hqf hp hqp hwp hQLarge hh_mod hal j]
  obtain ⟨_, _, _, _, hgcd_C0, hHp_fn⟩ := effective_arith_props a r qf h hqf hh_mod
  have hHp : H.Coprime p := hHp_fn p hp hqp hal
  obtain ⟨_, hpm_eq⟩ := effective_km_props H p C0 hp.pos hHp
  have hd1_pos : 0 < d1 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.pos
  have hm_cop_H : m.natAbs.Coprime H := by
    apply Nat.coprime_of_dvd; intro t ht htm htH
    have h1 : (t : ℤ) ∣ C0 := by
      have htmZ : (t : ℤ) ∣ m := Int.natCast_dvd.mpr htm
      have htHZ : (t : ℤ) ∣ (H : ℤ) := by exact_mod_cast htH
      have := dvd_sub (dvd_mul_of_dvd_right htmZ (p : ℤ)) (dvd_mul_of_dvd_left htHZ (k : ℤ))
      rwa [hpm_eq, add_sub_cancel_right] at this
    have h2 : t ∣ Nat.gcd C0.natAbs H := Nat.dvd_gcd (Int.natCast_dvd.mp h1) htH
    have hg : Nat.gcd C0.natAbs H = 1 := by simpa only [Int.gcd_def, Int.natAbs_natCast] using hgcd_C0
    rw [hg] at h2; exact ht.not_dvd_one h2
  apply and_congr
  · apply forall₂_congr; intro t ht
    obtain ⟨htQs, htH⟩ := mem_filter.mp ht
    have htp : t.Prime := (Nat.mem_primesLE.mp htQs).2
    have : Fact t.Prime := ⟨htp⟩
    have hm_t : (m : ZMod t) ≠ 0 := by
      intro h0
      have hdvd : t ∣ m.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
      exact htp.not_dvd_one ((hm_cop_H.of_dvd_right htH).gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    have hp_eq : (p : ZMod t) = (C0 : ZMod t) * (m : ZMod t)⁻¹ := by
      have hH0 : (H : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr htH
      have h1 := congrArg (fun x : ℤ => (x : ZMod t)) hpm_eq
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, hH0, zero_mul, add_zero] at h1
      rw [← h1, mul_assoc, mul_inv_cancel₀ hm_t, mul_one]
    rw [nat_mod_cast_eq (n := p) (Finset.dvd_prod_of_mem _ ht), hp_eq]
  · apply forall₂_congr; intro t ht
    rw [int_emod_toNat_cast_eq hd1_pos (Finset.dvd_prod_of_mem _ ht)]

private lemma common_deviation_transfer (Y : ℕ) (w R x : ℝ) (a : ℕ → ℕ)
    (r : ℚ) (qf h p : ℕ) (Ctail ε : ℝ)
    (hw : 2 ≤ w) (hR : 0 < R) (hx : 0 < x) (hx1 : x ≤ 1) (_hCtail : 0 < Ctail) (hε : 0 < ε)
    (hbudget : 2 * Ctail * x + 2 * x ≤ ε / 2)
    (hqf : Squarefree qf) (hp : p.Prime) (hqp : qf.Coprime p)
    (hpl : R < (p : ℝ)) (hpu : (p : ℝ) ≤ (1 + x) * R) (hwp : w < (p : ℝ))
    (hQLarge : ∀ t ∈ qf.primeFactors, w < (t : ℝ))
    (hh1 : 1 ≤ h) (hh2 : h ≤ qf) (hh_mod : ∀ t ∈ qf.primeFactors, h ≡ a t [MOD t])
    (hal : (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p))
    (hlog_gap : (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * qf)) / log w)
    (hw_slack : (2 : ℝ) * w ^ ((1 : ℝ) / 160) + 2 ≤ w ^ ((3 : ℝ) / 400) ∧
      3 / x ≤ w ^ ((1 : ℝ) / 160) ∧ w ^ ((1 : ℝ) / 200) ≤ 2 * x * w ^ ((1 : ℝ) / 160))
    (htail_fn : ∀ (J N : ℕ) (M : ℝ) (b : ℤ) (step : ℕ),
      w ^ ((1 : ℝ) / 200) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → step.Coprime t) →
      (((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
        ¬Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ)).card : ℝ) ≤
      Ctail * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))
    (hbad : ε < |(((Icc 1 Y).filter fun n => (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ∧
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬(n ≡ a t [MOD t])).card : ℝ) /
        (((Y : ℝ) * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)) / ((p : ℝ) * qf)) - 1|) :
    let al := fun (q : ℕ) => (r.den : ZMod q) * (a q : ZMod q) = (r.num : ZMod q)
    let qA := ∏ t ∈ qf.primeFactors.filter al, t
    let H := r.den * (∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t)
    let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let b := h + qf * k
    let J := ⌊(Y : ℝ) / ((qf : ℝ) * ((1 + x) * R))⌋₊
    let V := ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)
    w ^ ((1 : ℝ) / 160) ≤ (J : ℝ) ∧
    (ε / 2) * ((J : ℝ) * V) ≤
      |(((range J).filter fun j => ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬(b + p * qf * j ≡ a t [MOD t])).card : ℝ) -
        (J : ℝ) * V| := by
  intro al qA H C0 k b J V
  have hw_pos : 0 < w := by linarith
  have hlogw_pos : 0 < log w := log_pos (by linarith)
  have hqpos : 0 < qf := Nat.pos_of_ne_zero hqf.ne_zero
  have hqR : (0 : ℝ) < qf := by exact_mod_cast hqpos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hstep_pos : 0 < p * qf := Nat.mul_pos hp.pos hqpos
  have hstepR : (0 : ℝ) < (p : ℝ) * qf := mul_pos hpR hqR
  have h1x_pos : 0 < 1 + x := by linarith
  have hYpq_ge : w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * qf) := by
    have h1 := (le_div_iff₀ hlogw_pos).mp hlog_gap
    have hYpos : 0 < (Y : ℝ) / ((p : ℝ) * qf) := by
      by_contra hle
      have h0 : (Y : ℝ) / ((p : ℝ) * qf) = 0 := le_antisymm (not_lt.mp hle) (div_nonneg (Nat.cast_nonneg Y) hstepR.le)
      rw [h0, log_zero, zero_div] at hlog_gap; linarith
    rw [rpow_def_of_pos hw_pos]
    have h2 := exp_le_exp.mpr h1
    rwa [exp_log hYpos, mul_comm (3 / 400 : ℝ)] at h2
  have hratio_ge : w ^ ((3 : ℝ) / 400) / 2 ≤ (Y : ℝ) / ((qf : ℝ) * ((1 + x) * R)) := by
    have h1 : (qf : ℝ) * ((1 + x) * R) ≤ 2 * ((p : ℝ) * qf) := by
      have : (1 + x) * R ≤ 2 * (p : ℝ) := by nlinarith
      nlinarith
    have h2 : (Y : ℝ) / (2 * ((p : ℝ) * qf)) ≤ (Y : ℝ) / ((qf : ℝ) * ((1 + x) * R)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity) h1
    have h3 : (Y : ℝ) / (2 * ((p : ℝ) * qf)) = ((Y : ℝ) / ((p : ℝ) * qf)) / 2 := by ring
    linarith [div_le_div_of_nonneg_right hYpq_ge (by norm_num : (0 : ℝ) ≤ 2)]
  have hJ_ge : w ^ ((1 : ℝ) / 160) ≤ (J : ℝ) := by
    have hfl : (Y : ℝ) / ((qf : ℝ) * ((1 + x) * R)) - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
    linarith [hw_slack.1]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := (rpow_pos_of_pos hw_pos _).trans_le hJ_ge
  have h3_le_xJ : 3 ≤ x * (J : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hw_slack.2.1.trans hJ_ge) hx.le
    have h2 : x * (3 / x) = 3 := by field_simp [hx.ne']
    linarith
  have hM_ge : w ^ ((1 : ℝ) / 200) ≤ 2 * x * (J : ℝ) :=
    hw_slack.2.2.trans (mul_le_mul_of_nonneg_left hJ_ge (by positivity))
  obtain ⟨hb1, hb2, hcard_eq⟩ := modulus_count_eq_prog_card Y (Nat.primesLE ⌊w⌋₊) a r qf h p
    hqf hp hqp hh1 hh2 hh_mod hal
  let N := if b ≤ Y then (Y - b) / (p * qf) + 1 else 0
  have hJ_le_div : (J : ℝ) ≤ (Y : ℝ) / ((qf : ℝ) * ((1 + x) * R)) := Nat.floor_le (by positivity)
  have hdiv_lt_J1 : (Y : ℝ) / ((qf : ℝ) * ((1 + x) * R)) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ_le_Ypq : (J : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * qf) :=
    hJ_le_div.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hstepR (by nlinarith))
  have hb_le_Y : b ≤ Y := by
    have h1 : (p : ℝ) * qf ≤ (Y : ℝ) := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := (one_le_rpow (by linarith) (by norm_num)).trans hJ_ge
      have := (le_div_iff₀ hstepR).mp (hJ1.trans hJ_le_Ypq)
      linarith
    have h2 : p * qf ≤ Y := by exact_mod_cast h1
    exact hb2.trans h2
  have hN_eq : N = (Y - b) / (p * qf) + 1 := if_pos hb_le_Y
  have hN_bounds : (Y : ℝ) / ((p : ℝ) * qf) - 1 < (N : ℝ) ∧ (N : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * qf) + 1 := by
    rw [hN_eq]; push_cast
    have hdiv_le : (((Y - b) / (p * qf) : ℕ) : ℝ) ≤ ((Y - b : ℕ) : ℝ) / ((p * qf : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hstep_pos)]
      exact_mod_cast Nat.div_mul_le_self (Y - b) (p * qf)
    have hdiv_gt : ((Y - b : ℕ) : ℝ) / ((p * qf : ℕ) : ℝ) - 1 < (((Y - b) / (p * qf) : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := Y - b) hstep_pos
      have hltR : ((Y - b : ℕ) : ℝ) < (((Y - b) / (p * qf) : ℕ) : ℝ) * ((p * qf : ℕ) : ℝ) + ((p * qf : ℕ) : ℝ) := by
        exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hstep_pos)]
      linarith
    have hYb : ((Y - b : ℕ) : ℝ) = (Y : ℝ) - (b : ℝ) := Nat.cast_sub hb_le_Y
    have hbR1 : (1 : ℝ) ≤ (b : ℝ) := by simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hb1
    have hbR2 : (b : ℝ) ≤ (p : ℝ) * qf := by simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hb2
    have hcast : ((p * qf : ℕ) : ℝ) = (p : ℝ) * qf := by push_cast; rfl
    rw [hYb, hcast] at hdiv_le hdiv_gt
    have hsub1 : (Y : ℝ) / ((p : ℝ) * qf) - 1 ≤ ((Y : ℝ) - (b : ℝ)) / ((p : ℝ) * qf) := by
      rw [sub_div]; linarith only [(div_le_one hstepR).mpr hbR2]
    have hsub2 : ((Y : ℝ) - (b : ℝ)) / ((p : ℝ) * qf) ≤ (Y : ℝ) / ((p : ℝ) * qf) :=
      div_le_div_of_nonneg_right (by linarith only [hbR1]) hstepR.le
    constructor <;> linarith only [hdiv_le, hdiv_gt, hsub1, hsub2]
  have hJN : J ≤ N := by
    have h1 : (J : ℝ) < (N : ℝ) + 1 := by linarith only [hJ_le_Ypq, hN_bounds.1]
    have h2 : J < N + 1 := by exact_mod_cast h1
    omega
  have hYpq_upper : (Y : ℝ) / ((p : ℝ) * qf) - (J : ℝ) ≤ x * (J : ℝ) + 2 := by
    have h1 : (Y : ℝ) / ((p : ℝ) * qf) ≤ (1 + x) * ((Y : ℝ) / ((qf : ℝ) * ((1 + x) * R))) := by
      have hf : ((1 + x) * R) / (p : ℝ) ≤ 1 + x := (div_le_iff₀ hpR).mpr (by nlinarith only [hpl, h1x_pos])
      have hden : (1 + x) * R ≠ 0 := by positivity
      calc (Y : ℝ) / ((p : ℝ) * qf)
          = ((Y : ℝ) / ((qf : ℝ) * ((1 + x) * R))) * (((1 + x) * R) / (p : ℝ)) := by
              rw [div_mul_div_comm, mul_comm (qf : ℝ), mul_assoc, mul_comm (Y : ℝ),
                  mul_div_mul_left _ _ hden, mul_comm (qf : ℝ)]
        _ ≤ ((Y : ℝ) / ((qf : ℝ) * ((1 + x) * R))) * (1 + x) := mul_le_mul_of_nonneg_left hf (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left hdiv_lt_J1.le h1x_pos.le
    nlinarith only [h1, h2, hx1]
  have hNJ_le : ((N - J : ℕ) : ℝ) ≤ 2 * x * (J : ℝ) := by
    rw [Nat.cast_sub hJN]; linarith [hN_bounds.2, hYpq_upper, h3_le_xJ]
  have hV_pos : 0 < V := (div_pos zero_lt_one hw_pos).trans_le (smallEuler_floor_ge_inv w hw)
  have hstep_cop : ∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → (p * qf).Coprime t := by
    intro t htp htw
    have hp_cop : p.Coprime t := (Nat.coprime_primes hp htp).mpr (by intro he; subst he; linarith)
    have hq_cop : qf.Coprime t := by
      rw [Nat.coprime_comm, htp.coprime_iff_not_dvd]; intro hdvd
      have := hQLarge t (Nat.mem_primeFactors.mpr ⟨htp, hdvd, hqf.ne_zero⟩); linarith
    exact hp_cop.mul_left hq_cop
  let P_surv : ℕ → Prop := fun j => ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬(b + p * qf * j ≡ a t [MOD t])
  have hsplit : ((range N).filter P_surv).card =
      ((range J).filter P_surv).card + ((Ico J N).filter P_surv).card := by
    have hunion : range N = range J ∪ Ico J N := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range J) (Ico J N) := Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [mem_range, mem_Ico] at hj1 hj2; omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have htail_eq : ((Ico J N).filter P_surv).card =
      ((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
        ¬Int.ModEq (t : ℤ) ((b : ℤ) + ((p * qf : ℕ) : ℤ) * (j : ℤ)) (a t : ℤ)).card := by
    apply congrArg Finset.card; ext j; simp only [mem_filter, P_surv]
    apply and_congr_right; intro _
    apply forall₂_congr; intro t _
    rw [← Int.natCast_modEq_iff]; push_cast; rfl
  have htail_bd : (((Ico J N).filter P_surv).card : ℝ) ≤ 2 * Ctail * x * ((J : ℝ) * V) := by
    rw [htail_eq]
    have h1 := htail_fn J N (2 * x * (J : ℝ)) (b : ℤ) (p * qf) hM_ge hNJ_le hstep_cop
    dsimp only [V]; linarith
  have hdiff_count : |((((range N).filter P_surv).card : ℝ)) - (((range J).filter P_surv).card : ℝ)| ≤
      2 * Ctail * x * ((J : ℝ) * V) := by
    rw [hsplit, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    exact htail_bd
  let mu_ref := ((Y : ℝ) * V) / ((p : ℝ) * qf)
  let M_ref := (J : ℝ) * V
  have hmu_eq : mu_ref = ((Y : ℝ) / ((p : ℝ) * qf)) * V := by dsimp only [mu_ref]; ring
  have hM_pos : 0 < M_ref := mul_pos hJ_pos hV_pos
  have hM_le_mu : M_ref ≤ mu_ref := by rw [hmu_eq]; exact mul_le_mul_of_nonneg_right hJ_le_Ypq hV_pos.le
  have hmu_pos : 0 < mu_ref := hM_pos.trans_le hM_le_mu
  have href_err : |mu_ref - M_ref| ≤ 2 * x * M_ref := by
    rw [abs_of_nonneg (sub_nonneg.mpr hM_le_mu), hmu_eq]
    dsimp only [M_ref]
    have h1 : ((Y : ℝ) / ((p : ℝ) * qf) - (J : ℝ)) * V ≤ (2 * x * (J : ℝ)) * V :=
      mul_le_mul_of_nonneg_right (by linarith [hYpq_upper, h3_le_xJ]) hV_pos.le
    linarith
  have hbad_abs : ε * mu_ref < |(((range N).filter P_surv).card : ℝ) - mu_ref| := by
    rw [hcard_eq] at hbad
    have h1 : (((range N).filter P_surv).card : ℝ) / mu_ref - 1 =
        ((((range N).filter P_surv).card : ℝ) - mu_ref) / mu_ref := by field_simp [hmu_pos.ne']
    change ε < |(((range N).filter P_surv).card : ℝ) / mu_ref - 1| at hbad
    rw [h1, abs_div, abs_of_pos hmu_pos, lt_div_iff₀ hmu_pos] at hbad
    exact hbad
  have htri : |(((range N).filter P_surv).card : ℝ) - mu_ref| ≤
      |(((range N).filter P_surv).card : ℝ) - (((range J).filter P_surv).card : ℝ)| +
      |(((range J).filter P_surv).card : ℝ) - M_ref| + |mu_ref - M_ref| := by
    calc |(((range N).filter P_surv).card : ℝ) - mu_ref|
        ≤ |(((range N).filter P_surv).card : ℝ) - (((range J).filter P_surv).card : ℝ)| +
          |(((range J).filter P_surv).card : ℝ) - mu_ref| := abs_sub_le _ _ _
      _ ≤ |(((range N).filter P_surv).card : ℝ) - (((range J).filter P_surv).card : ℝ)| +
          (|(((range J).filter P_surv).card : ℝ) - M_ref| + |M_ref - mu_ref|) :=
            add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm M_ref mu_ref]; ring
  have hεM : ε * M_ref ≤ ε * mu_ref := mul_le_mul_of_nonneg_left hM_le_mu hε.le
  have hbudM := mul_le_mul_of_nonneg_right hbudget hM_pos.le
  refine ⟨hJ_ge, ?_⟩
  change (ε / 2) * M_ref ≤ |(((range J).filter P_surv).card : ℝ) - M_ref|
  linarith

private lemma eventual_w_slack (x : ℝ) (hx : 0 < x) :
    ∀ᶠ w : ℝ in atTop,
      (2 : ℝ) * w ^ ((1 : ℝ) / 160) + 2 ≤ w ^ ((3 : ℝ) / 400) ∧
      3 / x ≤ w ^ ((1 : ℝ) / 160) ∧ w ^ ((1 : ℝ) / 200) ≤ 2 * x * w ^ ((1 : ℝ) / 160) := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 800)).eventually_ge_atTop (max 4 (1 / (2 * x)))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 160)).eventually_ge_atTop (max 1 (3 / x))
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with w hw1 hw2 hge1
  have hw0 : 0 < w := by linarith
  have h4 : (4 : ℝ) ≤ w ^ ((1 : ℝ) / 800) := (le_max_left _ _).trans hw1
  have h2x : 1 / (2 * x) ≤ w ^ ((1 : ℝ) / 800) := (le_max_right _ _).trans hw1
  have h160_1 : (1 : ℝ) ≤ w ^ ((1 : ℝ) / 160) := (le_max_left _ _).trans hw2
  have h160_3x : 3 / x ≤ w ^ ((1 : ℝ) / 160) := (le_max_right _ _).trans hw2
  refine ⟨?_, h160_3x, ?_⟩
  · have hmul : w ^ ((1 : ℝ) / 160) * w ^ ((1 : ℝ) / 800) = w ^ ((3 : ℝ) / 400) := by
      rw [← rpow_add hw0]; norm_num
    have h4m := mul_le_mul_of_nonneg_left h4 (rpow_nonneg hw0.le ((1 : ℝ) / 160))
    linarith only [h4m, hmul, h160_1]
  · have hmul : w ^ ((1 : ℝ) / 200) * w ^ ((1 : ℝ) / 800) = w ^ ((1 : ℝ) / 160) := by
      rw [← rpow_add hw0]; norm_num
    have h1' : 1 ≤ 2 * x * w ^ ((1 : ℝ) / 800) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * x)).mp h2x; linarith
    have h2' := mul_le_mul_of_nonneg_left h1' (rpow_nonneg hw0.le ((1 : ℝ) / 200))
    have heq : w ^ ((1 : ℝ) / 200) * (2 * x * w ^ ((1 : ℝ) / 800)) = 2 * x * w ^ ((1 : ℝ) / 160) := by
      rw [← hmul]; ring
    linarith

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 α ε σ Cmin hα hε hσ
  obtain ⟨hDomS, hTail⟩ := h1
  obtain ⟨CS, hCS, hDomS_ev⟩ := hDomS α hα
  obtain ⟨Ctail, hCtail, w0_tail, hw0_tail, hTail_ev⟩ := hTail (1 / 200) (by norm_num)
  obtain ⟨Cs0, hCs0, hModS⟩ := h2 (1 / 160) (ε / 2) (σ / CS) (by norm_num) (by positivity) (div_pos hσ hCS)
  obtain ⟨CL, hCL, hDomL_ev⟩ := h3 α hα
  have hModL := h4 (1 / 160) (ε / 2) (σ / (2 * CL)) (by norm_num) (by positivity) (by positivity)
  let Cs : ℝ := max Cs0 (max 1 Cmin)
  have hCs_pos : 0 < Cs := hCs0.trans_le (le_max_left _ _)
  have hCmin_le : Cmin ≤ Cs := (le_max_right 1 Cmin).trans (le_max_right _ _)
  let x0 : ℝ := min 1 (ε / (4 * (Ctail + 1)))
  have hx0_pos : 0 < x0 := lt_min zero_lt_one (by positivity)
  have hx0_le1 : x0 ≤ 1 := min_le_left _ _
  refine ⟨Cs, hCs_pos, hCmin_le, x0, hx0_pos, hx0_le1, ?_⟩
  intro x hx hxx0
  have hx1 : x ≤ 1 := hxx0.trans hx0_le1
  have hbudget : 2 * Ctail * x + 2 * x ≤ ε / 2 := by
    have h1 : x ≤ ε / (4 * (Ctail + 1)) := hxx0.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (Ctail + 1))).mp h1
    nlinarith
  filter_upwards [hDomS_ev x hx hx1, hDomL_ev x hx hx1 (σ / 2) (by positivity),
    tendsto_w_atTop.eventually (hModS x hx), tendsto_w_atTop.eventually hModL,
    tendsto_w_atTop.eventually (eventual_w_slack x hx),
    tendsto_w_atTop.eventually_ge_atTop (max 2 w0_tail),
    eventually_gt_atTop (1 : ℝ)] with z hzDomS hzDomL hzModS hzModL hzSlack hzw hz1
  dsimp only
  let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2
  let Z := exp (L / log L); let Qs := Nat.primesLE ⌊w⌋₊
  let μ := (Y : ℝ) * (∏ t ∈ Qs, (1 - (t : ℝ)⁻¹))
  have hw2 : 2 ≤ w := (le_max_left _ _).trans hzw
  have hww0 : w0_tail ≤ w := (le_max_right _ _).trans hzw
  have hw0 : 0 ≤ w := by linarith
  intro R θ a qf r h hqf hRlo hθl hθu hQLarge hPgeom hh1 hh2 hh_mod hHhi hRatio hSeff
  have hR1 : 1 < R := (one_lt_rpow hz1 hα).trans_le hRlo
  have hRpos : 0 < R := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  let al := fun (p : ℕ) => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
  let qA := ∏ t ∈ qf.primeFactors.filter al, t
  let qB := ∏ t ∈ qf.primeFactors.filter (fun t => ¬al t), t
  let H := r.den * qB
  let C0 : ℤ := ((r.den : ℤ) * (h : ℤ) - r.num) / (qA : ℤ)
  let Seff := max (H : ℝ) (|(C0 : ℝ)| / R)
  obtain ⟨hqAqB, _, hHpos, _, hgcdC0, hHp_fn⟩ := effective_arith_props a r qf h hqf hh_mod
  let badP := P.filter fun p => al p ∧ ε < |(((Icc 1 Y).filter fun n =>
    (∀ t ∈ (p * qf).primeFactors, n ≡ a t [MOD t]) ∧
    ∀ t ∈ Qs, ¬(n ≡ a t [MOD t])).card : ℝ) / (μ / ((p : ℝ) * qf)) - 1|
  apply subset_card_of_fraction badP P (Finset.filter_subset _ _) σ
  by_cases hempty : badP = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; exact hσ.le
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let Q0 := Qs.filter (· ∣ H)
  let Q1 := Qs.filter (fun t => ¬t ∣ H)
  let d0 := ∏ t ∈ Q0, t; let d1 := ∏ t ∈ Q1, t
  let β : ∀ t : ℕ, ZMod t := fun t => ((a t : ZMod t) - (h : ZMod t)) * (qf : ZMod t)⁻¹
  let δ : ∀ t : ℕ, ZMod t := fun t => (r.den : ZMod t) * (a t : ZMod t) - (r.num : ZMod t)
  let J := ⌊(Y : ℝ) / ((qf : ℝ) * ((1 + x) * R))⌋₊
  let V := ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
  have hqA_cop : ∀ t ∈ Q1, qA.Coprime t := by
    intro t ht
    obtain ⟨htle, htp⟩ := Nat.mem_primesLE.mp (mem_filter.mp ht).1
    have htw : (t : ℝ) ≤ w := (Nat.le_floor_iff hw0).mp htle
    have hqt : qf.Coprime t := by
      rw [Nat.coprime_comm, htp.coprime_iff_not_dvd]; intro hdvd
      have := hQLarge t (Nat.mem_primeFactors.mpr ⟨htp, hdvd, hqf.ne_zero⟩); linarith
    exact hqt.of_dvd_left ⟨qB, hqAqB.symm⟩
  have hbad_to_common : ∀ p ∈ badP,
      w ^ ((1 : ℝ) / 160) ≤ (J : ℝ) ∧ H.Coprime p ∧
      (let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
       (ε / 2) * ((J : ℝ) * V) ≤
         |(((range J).filter fun j => ∀ t ∈ Qs, ¬(h + qf * k + p * qf * j ≡ a t [MOD t])).card : ℝ) -
           (J : ℝ) * V|) := by
    intro p hp
    obtain ⟨hpP, halp, herrp⟩ := mem_filter.mp hp
    obtain ⟨hp_prime, hpl, hpuθ⟩ := (mem_primeBin_iff hRpos.le hθ0 p).mp hpP
    have hpu : (p : ℝ) ≤ (1 + x) * R := hpuθ.trans (by nlinarith)
    have hwp : w < (p : ℝ) := by
      by_cases hHsm : (H : ℝ) ≤ R ^ ((4 : ℝ) / 5)
      · exact ((hzDomS R θ H C0 hRlo hθl hθu hHpos hgcdC0 hHsm hRatio).2.1 p hpP).2
      · have hH2 : 2 ≤ H := by
          have hH1 : (1 : ℝ) < (H : ℝ) := (one_lt_rpow hR1 (by norm_num : (0 : ℝ) < 4 / 5)).trans (lt_of_not_ge hHsm)
          have : 1 < H := by exact_mod_cast hH1
          omega
        exact ((hzDomL.2 R θ hRlo hθl hθu H C0 hH2 hgcdC0 (le_of_lt (lt_of_not_ge hHsm)) hHhi hRatio).2.1 p hpP).2
    have hgeom := hPgeom p hpP
    have hHcop : H.Coprime p := hHp_fn p hp_prime hgeom.1 halp
    have htr := common_deviation_transfer Y w R x a r qf h p Ctail ε
      hw2 hRpos hx hx1 hCtail hε hbudget hqf hp_prime hgeom.1 hpl hpu hwp hQLarge
      hh1 hh2 hh_mod halp hgeom.2 hzSlack
      (fun J' N' M' b' step' hM' hNJ' hcop' => hTail_ev J' N' w M' b' step' a hww0 hM' hNJ' hcop')
      herrp
    exact ⟨htr.1, hHcop, htr.2⟩
  have hJ_ge : w ^ ((1 : ℝ) / 160) ≤ (J : ℝ) := (hbad_to_common p0 hp0).1
  by_cases hHsmall : (H : ℝ) ≤ R ^ ((4 : ℝ) / 5)
  · -- Small-H branch via H1.1 + H2
    have hDS := hzDomS R θ H C0 hRlo hθl hθu hHpos hgcdC0 hHsmall hRatio
    let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + x) * R))
    let mlen := (H : ℝ) + x * (|(C0 : ℝ)| / R)
    let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
      (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
    let aw := (H : ℝ) / ((H.totient : ℝ) * mlen * (d0 : ℝ) * (d1.totient : ℝ))
    let survS := fun (j : ℕ) (v : ℤ × ℕ × ℕ) =>
      (∀ t ∈ Q0, (v.2.2 : ZMod t) + (C0 : ZMod t) * (v.1 : ZMod t)⁻¹ * (j : ZMod t) ≠ β t) ∧
      (∀ t ∈ Q1, (v.2.1 : ZMod t) * (qA : ZMod t) * ((v.1 : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
    let ES : ℤ × ℕ × ℕ → Prop := fun v =>
      (ε / 2) * ((J : ℝ) * V) ≤ |(((range J).filter fun j => survS j v).card : ℝ) - (J : ℝ) * V|
    have hsub : badP ⊆ P.filter (fun p => H.Coprime p ∧
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        ES ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)) := by
      intro p hp
      obtain ⟨hpP, halp, _⟩ := mem_filter.mp hp
      obtain ⟨_, hHcop, hdev⟩ := hbad_to_common p hp
      refine mem_filter.mpr ⟨hpP, hHcop, ?_⟩
      dsimp only [ES]
      have hcard_eq : ((range J).filter fun j => survS j ((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ),
          p % d1, ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat % d0)).card =
          ((range J).filter fun j => ∀ t ∈ Qs,
            ¬(h + qf * ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat + p * qf * j ≡ a t [MOD t])).card := by
        apply congrArg Finset.card; ext j; simp only [mem_filter]
        apply and_congr_right; intro _
        exact (model_survives_iff_actual w hw0 a r qf h p hqf (hDS.2.1 p hpP).1 (hPgeom p hpP).1
          (hDS.2.1 p hpP).2 hQLarge hh_mod halp j).symm
      rw [hcard_eq]; exact hdev
    have hmlen_ge : x * w ^ Cs0 ≤ mlen := by
      have hSeff0 : w ^ Cs0 ≤ Seff := (rpow_le_rpow_of_exponent_le (by linarith) (le_max_left Cs0 _)).trans hSeff
      have hSeff_le : x * Seff ≤ mlen := by
        dsimp only [Seff, mlen]
        rcases le_total (H : ℝ) (|(C0 : ℝ)| / R) with hle | hle
        · rw [max_eq_right hle]; linarith [show (0 : ℝ) ≤ (H : ℝ) from Nat.cast_nonneg H]
        · rw [max_eq_left hle]; have : x * (H : ℝ) ≤ (H : ℝ) := by nlinarith
          have : 0 ≤ x * (|(C0 : ℝ)| / R) := by positivity
          linarith
      exact (mul_le_mul_of_nonneg_left hSeff0 hx.le).trans hSeff_le
    have hmass : ((U.filter ES).card : ℝ) * aw ≤ σ / CS :=
      hzModS.2 R hRpos H qA hHpos C0 hgcdC0 β δ hqA_cop hmlen_ge J hJ_ge
    have hcard_le : (badP.card : ℝ) ≤ ((P.filter fun p => H.Coprime p ∧
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        ES ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc (badP.card : ℝ) / (P.card : ℝ)
        ≤ ((P.filter fun p => H.Coprime p ∧
            let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
            ES ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)).card : ℝ) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
      _ ≤ CS * ((U.filter ES).card : ℝ) * aw := hDS.2.2 ES
      _ = CS * (((U.filter ES).card : ℝ) * aw) := by ring
      _ ≤ CS * (σ / CS) := mul_le_mul_of_nonneg_left hmass hCS.le
      _ = σ := mul_div_cancel₀ σ hCS.ne'
  · -- Large-H branch via H3 + H4
    have hHlo : R ^ ((4 : ℝ) / 5) ≤ (H : ℝ) := le_of_lt (lt_of_not_ge hHsmall)
    have hH2 : 2 ≤ H := by
      have h1 : (1 : ℝ) < (H : ℝ) := (one_lt_rpow hR1 (by norm_num : (0 : ℝ) < 4 / 5)).trans (lt_of_not_ge hHsmall)
      have h2' : 1 < H := by exact_mod_cast h1
      omega
    have hDL := hzDomL.2 R θ hRlo hθl hθu H C0 hH2 hgcdC0 hHlo hHhi hRatio
    let Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
      ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
    let survL := fun (j : ℕ) (v : ℕ × ℕ × ℕ × ℕ) =>
      (∀ t ∈ Q0, (v.2.1 : ZMod t) + (v.1 : ZMod t) * (j : ZMod t) ≠ β t) ∧
      (∀ t ∈ Q1, (v.2.2.1 : ZMod t) * (qA : ZMod t) * ((v.2.2.2 : ZMod t) + (H : ZMod t) * (j : ZMod t)) ≠ δ t)
    let EL : ℕ × ℕ × ℕ × ℕ → Prop := fun v =>
      (ε / 2) * ((J : ℝ) * V) ≤ |(((range J).filter fun j => survL j v).card : ℝ) - (J : ℝ) * V|
    have hsub : badP ⊆ P.filter (fun p => H.Coprime p ∧
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        EL (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)) := by
      intro p hp
      obtain ⟨hpP, halp, _⟩ := mem_filter.mp hp
      obtain ⟨_, hHcop, hdev⟩ := hbad_to_common p hp
      refine mem_filter.mpr ⟨hpP, hHcop, ?_⟩
      dsimp only [EL]
      have hcard_eq : ((range J).filter fun j => survL j (p % d0, ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat % d0,
          p % d1, (((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card =
          ((range J).filter fun j => ∀ t ∈ Qs,
            ¬(h + qf * ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat + p * qf * j ≡ a t [MOD t])).card := by
        apply congrArg Finset.card; ext j; simp only [mem_filter]
        apply and_congr_right; intro _
        exact (full_survives_iff_actual w hw0 a r qf h p hqf (hDL.2.1 p hpP).1 (hPgeom p hpP).1
          (hDL.2.1 p hpP).2 hQLarge hh_mod halp j).symm
      rw [hcard_eq]; exact hdev
    have hmass : ((Fset.filter EL).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) ≤
        σ / (2 * CL) := hzModL.2 H qA β δ hqA_cop J hJ_ge
    have hcard_le : (badP.card : ℝ) ≤ ((P.filter fun p => H.Coprime p ∧
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        EL (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc (badP.card : ℝ) / (P.card : ℝ)
        ≤ ((P.filter fun p => H.Coprime p ∧
            let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
            EL (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card : ℝ) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
      _ ≤ CL * ((Fset.filter EL).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) + σ / 2 := hDL.2.2 EL
      _ = CL * (((Fset.filter EL).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ))) + σ / 2 := by ring
      _ ≤ CL * (σ / (2 * CL)) + σ / 2 := add_le_add (mul_le_mul_of_nonneg_left hmass hCL.le) le_rfl
      _ = σ := by field_simp [hCL.ne']; ring

end

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
