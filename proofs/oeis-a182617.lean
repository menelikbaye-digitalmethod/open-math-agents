import OMAStatements.S_oeis_a182617

/-!
Proof of OEIS A182617 (`OMA.S_oeis_a182617.main`):
Characterizes the toothpick spiral walk at the end of ring `r` (`T r = 6 * r^2 + 12 * r + 5`)
as visiting exactly the hexagonal vertex disk `inV r`, tracks the exact `12 * r + 6` steps
of ring `r` via 60-degree rotational symmetry, counts the `6 * r` completed hexagonal cells
inside ring `r`, and matches `sInf {t | n <= cells t}` with `2 * n + ceil (sqrt (12 * n - 3))`.
-/

namespace OMA.P_oeis_a182617

open OMA.S_oeis_a182617

noncomputable section

private def rot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

private def cRot (p : ℤ × ℤ) : ℤ × ℤ :=
  let q := rot (p.1 + 1, p.2 - 1)
  (-1 + q.1, 1 + q.2)

private lemma rot_dvec (k : Fin 6) : rot (dvec k) = dvec (k + 1) := by
  fin_cases k <;> rfl

private lemma cRot_add (p v : ℤ × ℤ) : cRot (p + v) = cRot p + rot v := by
  ext <;> simp [cRot, rot] <;> ring

private lemma cRot_add_dvec (p : ℤ × ℤ) (k : Fin 6) :
    cRot (p + dvec k) = cRot p + dvec (k + 1) := by
  rw [cRot_add, rot_dvec]

private lemma cRot_sub_dvec (p : ℤ × ℤ) (k : Fin 6) :
    cRot (p - dvec k) = cRot p - dvec (k + 1) := by
  have h : p - dvec k = p + -dvec k := sub_eq_add_neg p (dvec k)
  rw [h, cRot_add, show rot (-dvec k) = -rot (dvec k) by (ext <;> simp [rot]; ring), rot_dvec]
  rfl

private lemma fin6_ofNat_succ (s : ℕ) : Fin.ofNat 6 (s + 1) = Fin.ofNat 6 s + 1 := by
  apply Fin.ext
  simp [Fin.ofNat, Fin.val_add]

private lemma add_dvec_eq (c : ℤ × ℤ) :
    c + dvec 0 = (c.1 + 1, c.2) ∧
    c + dvec 1 = (c.1, c.2 + 1) ∧
    c + dvec 2 = (c.1 - 1, c.2 + 1) ∧
    c + dvec 3 = (c.1 - 1, c.2) ∧
    c + dvec 4 = (c.1, c.2 - 1) ∧
    c + dvec 5 = (c.1 + 1, c.2 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [dvec] <;> ring

private lemma sub_dvec5_add (p : ℤ × ℤ) :
    p - dvec 5 + dvec 0 = (p.1, p.2 + 1) ∧
    p - dvec 5 + dvec 1 = (p.1 - 1, p.2 + 2) ∧
    p - dvec 5 + dvec 2 = (p.1 - 2, p.2 + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [dvec] <;> ring

private lemma div_mod_of_eq {n q w rem : ℕ} (h : n = w * q + rem) (hrem : rem < w) :
    n / w = q ∧ n % w = rem := by
  subst h
  exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]⟩

private lemma cRot_pow_sub_dvec (s : ℕ) (p : ℤ × ℤ) (k : Fin 6) :
    cRot^[s] (p - dvec k) = cRot^[s] p - dvec (k + Fin.ofNat 6 s) := by
  induction s with
  | zero => simp [Fin.ofNat]
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cRot_sub_dvec,
      fin6_ofNat_succ, ← add_assoc]

private lemma cRot_pow_add_dvec (s : ℕ) (p : ℤ × ℤ) (k : Fin 6) :
    cRot^[s] (p + dvec k) = cRot^[s] p + dvec (k + Fin.ofNat 6 s) := by
  induction s with
  | zero => simp [Fin.ofNat]
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cRot_add_dvec,
      fin6_ofNat_succ, ← add_assoc]

private lemma cRot_inj : Function.Injective cRot := by
  intro a b h
  have h1 : a.1 = b.1 ∧ a.2 = b.2 := by
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [cRot, rot] at hx hy
    omega
  exact Prod.ext h1.1 h1.2

private lemma cRot_pow_six (p : ℤ × ℤ) : cRot^[6] p = p := by
  ext <;> simp [Function.iterate_succ_apply', cRot, rot] <;> ring

private def L0 (p : ℤ × ℤ) : ℤ := 2 * (p.1 + 1) + (p.2 - 1)
private def L1 (p : ℤ × ℤ) : ℤ := (p.1 + 1) + 2 * (p.2 - 1)
private def L2 (p : ℤ × ℤ) : ℤ := (p.1 + 1) - (p.2 - 1)

private lemma L_cRot (p : ℤ × ℤ) :
    L0 (cRot p) = L2 p ∧ L1 (cRot p) = L0 p ∧ L2 (cRot p) = -L1 p := by
  simp only [L0, L1, L2, cRot, rot]
  refine ⟨by ring, by ring, by ring⟩

private def hexVal (p : ℤ × ℤ) : ℤ :=
  max |L0 p| (max |L1 p| |L2 p|)

private lemma hexVal_cRot (p : ℤ × ℤ) : hexVal (cRot p) = hexVal p := by
  obtain ⟨h0, h1, h2⟩ := L_cRot p
  simp only [hexVal, h0, h1, h2, abs_neg]
  omega

private lemma hexVal_cRot_pow (k : ℕ) (p : ℤ × ℤ) : hexVal (cRot^[k] p) = hexVal p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hexVal_cRot, ih]

private lemma hexVal_le_iff (p : ℤ × ℤ) (b : ℤ) :
    hexVal p ≤ b ↔
      -b ≤ L0 p ∧ L0 p ≤ b ∧ -b ≤ L1 p ∧ L1 p ≤ b ∧ -b ≤ L2 p ∧ L2 p ≤ b := by
  simp only [hexVal, max_le_iff, abs_le]
  tauto

private def inV (r : ℕ) (p : ℤ × ℤ) : Prop :=
  (p.1 - p.2 + 2) % 3 ≠ 0 ∧ hexVal p ≤ 3 * (r : ℤ) + 2

private lemma mod_cRot (p : ℤ × ℤ) :
    (cRot p).1 - (cRot p).2 + 2 = -(L1 p) := by
  simp only [cRot, rot, L1]
  ring

private lemma inV_cRot {r : ℕ} {p : ℤ × ℤ} (h : inV r p) : inV r (cRot p) := by
  have hp1 := h.1
  have hp2 := h.2
  refine ⟨?_, ?_⟩
  · have hmod : (cRot p).1 - (cRot p).2 + 2 = -((p.1 + 1) + 2 * (p.2 - 1)) := mod_cRot p
    omega
  · rw [hexVal_cRot]
    exact hp2

private lemma inV_cRot_pow (k : ℕ) {r : ℕ} {p : ℤ × ℤ} (h : inV r p) : inV r (cRot^[k] p) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact inV_cRot ih

private lemma inV_cRot_iff (k : ℕ) (r : ℕ) (p : ℤ × ℤ) : inV r (cRot^[k] p) ↔ inV r p := by
  refine ⟨fun h => ?_, fun h => inV_cRot_pow k h⟩
  have hk : ∃ m : ℕ, k + m = 6 * k := ⟨5 * k, by omega⟩
  rcases hk with ⟨m, hm⟩
  have h6 : ∀ t : ℕ, cRot^[6 * t] p = p := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 6 * (t + 1) = 6 + 6 * t by omega, Function.iterate_add_apply, ih, cRot_pow_six]
  have hback := inV_cRot_pow m h
  rw [← Function.iterate_add_apply, add_comm, hm, h6] at hback
  exact hback

private lemma inV_mono {r s : ℕ} (hrs : r ≤ s) {p : ℤ × ℤ} (h : inV r p) : inV s p := by
  have hp2 := h.2
  exact ⟨h.1, by omega⟩

private def inHex (r : ℕ) (c : ℤ × ℤ) : Prop :=
  (c.1 - c.2 + 2) % 3 = 0 ∧ hexVal c ≤ 3 * (r : ℤ)

private lemma inHex_iff_all_dvec (r : ℕ) (c : ℤ × ℤ) :
    (∀ k : Fin 6, inV r (c + dvec k)) ↔ inHex r c := by
  constructor
  · intro h
    have h0 := h 0; rw [(add_dvec_eq c).1] at h0
    have h1 := h 1; rw [(add_dvec_eq c).2.1] at h1
    have h2 := h 2; rw [(add_dvec_eq c).2.2.1] at h2
    have h3 := h 3; rw [(add_dvec_eq c).2.2.2.1] at h3
    have h4 := h 4; rw [(add_dvec_eq c).2.2.2.2.1] at h4
    have h5 := h 5; rw [(add_dvec_eq c).2.2.2.2.2] at h5
    simp only [inV, hexVal_le_iff, L0, L1, L2] at h0 h1 h2 h3 h4 h5
    refine ⟨by omega, ?_⟩
    rw [hexVal_le_iff]
    simp only [L0, L1, L2]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hmod, hhex⟩ k
    rw [hexVal_le_iff] at hhex
    simp only [L0, L1, L2] at hhex
    have hk_or : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
      fin_cases k <;> simp
    rcases hk_or with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(add_dvec_eq c).1]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [(add_dvec_eq c).2.1]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [(add_dvec_eq c).2.2.1]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [(add_dvec_eq c).2.2.2.1]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [(add_dvec_eq c).2.2.2.2.1]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [(add_dvec_eq c).2.2.2.2.2]
      simp only [inV, hexVal_le_iff, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private def hexCenter (u v : ℤ) : ℤ × ℤ := (-1 + 2 * u + v, 1 - u + v)

private def hexBox (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
    fun uv => max |uv.1| (max |uv.2| |uv.1 + uv.2|) ≤ r

private lemma hexBox_card (r : ℕ) : (hexBox r).card = 3 * r ^ 2 + 3 * r + 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hsub : hexBox r ⊆ hexBox (r + 1) := by
      intro uv huv
      simp only [hexBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv ⊢
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    have hdiff : (hexBox (r + 1) \ hexBox r).card = 6 * (r + 1) := by
      let R : ℤ := (r : ℤ) + 1
      let b : Fin 6 → ℕ → ℤ × ℤ
        | 0, j => (R, -(j : ℤ))
        | 1, j => (R - j, -R)
        | 2, j => (-(j : ℤ), -R + j)
        | 3, j => (-R, j)
        | 4, j => (-R + j, R)
        | 5, j => (j, R - j)
      let f : Fin 6 × Fin (r + 1) → ℤ × ℤ := fun ⟨s, j⟩ => b s j.1
      have hinj : Function.Injective f := by
        rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        dsimp only [f, b, R] at hx hy
        have hj1 := j₁.isLt
        have hj2 := j₂.isLt
        have hs1_or : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3 ∨ s₁ = 4 ∨ s₁ = 5 := by
          fin_cases s₁ <;> simp
        have hs2_or : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 ∨ s₂ = 3 ∨ s₂ = 4 ∨ s₂ = 5 := by
          fin_cases s₂ <;> simp
        rcases hs1_or with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs2_or with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [b] at hx hy <;>
          first
          | (exfalso; omega)
          | (refine Prod.ext rfl (Fin.ext ?_); dsimp; omega)
      have himg : (Finset.univ : Finset (Fin 6 × Fin (r + 1))).image f =
          hexBox (r + 1) \ hexBox r := by
        ext ⟨u, v⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, hexBox,
          Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
        constructor
        · rintro ⟨s, j, h⟩
          have hx := congrArg Prod.fst h
          have hy := congrArg Prod.snd h
          dsimp only [f, b, R] at hx hy
          have hjlt := j.isLt
          have hs_or : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
            fin_cases s <;> simp
          rcases hs_or with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [b] at hx hy
          all_goals
            refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, ?_⟩
            · exact max_le (abs_le.mpr ⟨by omega, by omega⟩)
                (max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩))
            · intro hprev
              rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hprev
              omega
        · rintro ⟨⟨⟨hu, hv⟩, hmax⟩, hnot⟩
          have hnorm : max |u| (max |v| |u + v|) = (r : ℤ) + 1 := by
            by_contra hne
            apply hnot
            have hmax' : max |u| (max |v| |u + v|) ≤ r := by
              omega
            have hmax'' := hmax'
            rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hmax''
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hmax'⟩
          rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hmax
          have hcases :
              (u = (r : ℤ) + 1 ∧ -((r : ℤ) + 1) < v ∧ v ≤ 0) ∨
              (0 < u ∧ u ≤ (r : ℤ) + 1 ∧ v = -((r : ℤ) + 1)) ∨
              (-((r : ℤ) + 1) < u ∧ u ≤ 0 ∧ u + v = -((r : ℤ) + 1)) ∨
              (u = -((r : ℤ) + 1) ∧ 0 ≤ v ∧ v < (r : ℤ) + 1) ∨
              (-((r : ℤ) + 1) ≤ u ∧ u < 0 ∧ v = (r : ℤ) + 1) ∨
              (0 ≤ u ∧ u < (r : ℤ) + 1 ∧ u + v = (r : ℤ) + 1) := by
            rcases le_or_gt 0 u with hu0 | hu0 <;>
              rcases le_or_gt 0 v with hv0 | hv0 <;>
              rcases le_or_gt 0 (u + v) with huv0 | huv0
            all_goals
              try simp only [abs_of_nonneg hu0] at hnorm
              try simp only [abs_of_neg hu0] at hnorm
              try simp only [abs_of_nonneg hv0] at hnorm
              try simp only [abs_of_neg hv0] at hnorm
              try simp only [abs_of_nonneg huv0] at hnorm
              try simp only [abs_of_neg huv0] at hnorm
              omega
          rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · refine ⟨0, ⟨(-v).toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
          · refine ⟨1, ⟨((r : ℤ) + 1 - u).toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
          · refine ⟨2, ⟨(-u).toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
          · refine ⟨3, ⟨v.toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
          · refine ⟨4, ⟨(u + ((r : ℤ) + 1)).toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
          · refine ⟨5, ⟨u.toNat, by omega⟩, ?_⟩
            ext <;> simp [f, b, R] <;> omega
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff, ih] at hcard
    rw [← hcard]
    ring

private lemma hex_finset (r : ℕ) :
    (hexBox r |>.image (fun uv : ℤ × ℤ => hexCenter uv.1 uv.2) : Set (ℤ × ℤ)) =
      {c : ℤ × ℤ | inHex r c} := by
  ext c
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hexBox, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq, inHex, hexCenter, hexVal, L0, L1, L2]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hmax⟩, hc⟩
    have hx := congrArg Prod.fst hc
    have hy := congrArg Prod.snd hc
    dsimp at hx hy
    rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hmax
    rw [← hx, ← hy]
    refine ⟨by omega, ?_⟩
    exact max_le (abs_le.mpr ⟨by omega, by omega⟩)
      (max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩))
  · rintro ⟨hmod, hmax⟩
    rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hmax
    refine ⟨((c.1 - c.2 + 2) / 3, ((c.1 + 1) + 2 * (c.2 - 1)) / 3), ?_, ?_⟩
    · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      exact max_le (abs_le.mpr ⟨by omega, by omega⟩)
        (max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩))
    · ext <;> dsimp <;> omega

private lemma hex_finite (r : ℕ) : {c : ℤ × ℤ | inHex r c}.Finite := by
  rw [← hex_finset r]
  exact Finset.finite_toSet _

private lemma hex_ncard (r : ℕ) :
    Set.ncard {c : ℤ × ℤ | inHex r c} = 3 * r ^ 2 + 3 * r + 1 := by
  have hinj : Function.Injective (fun uv : ℤ × ℤ => hexCenter uv.1 uv.2) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [hexCenter] at hx hy
    ext <;> omega
  rw [← hex_finset r, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, hexBox_card]

private def T (r : ℕ) : ℕ := 6 * r ^ 2 + 12 * r + 5
private def N (r : ℕ) : ℕ := 3 * r ^ 2 + 3 * r + 1

private def segPt (r k : ℕ) : ℤ × ℤ :=
  (-(r : ℤ) + k, -(r : ℤ) - ((k + 1) / 2 : ℕ))

private lemma L_segPt_even (r j : ℕ) :
    L0 (segPt r (2 * j)) = -3 * (r : ℤ) + 3 * j + 1 ∧
      L1 (segPt r (2 * j)) = -(3 * (r : ℤ) + 1) ∧
      L2 (segPt r (2 * j)) = 3 * (j : ℤ) + 2 := by
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp only [L0, L1, L2, segPt, hdiv]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

private lemma L_segPt_odd (r j : ℕ) :
    L0 (segPt r (2 * j + 1)) = -3 * (r : ℤ) + 3 * j + 2 ∧
      L1 (segPt r (2 * j + 1)) = -(3 * (r : ℤ) + 2) ∧
      L2 (segPt r (2 * j + 1)) = 3 * (j : ℤ) + 4 := by
  have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  simp only [L0, L1, L2, segPt, hdiv]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

private lemma segPt_inV {r k : ℕ} (_hr : 1 ≤ r) (hk : k ≤ 2 * r) :
    inV r (segPt r k) ∧ ¬ inV (r - 1) (segPt r k) := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show j + j = 2 * j by omega] at hj
    subst hj
    obtain ⟨h0, h1, h2⟩ := L_segPt_even r j
    have hjr : j ≤ r := by omega
    have hmod : ((segPt r (2 * j)).1 - (segPt r (2 * j)).2 + 2) % 3 ≠ 0 := by
      have hL : (segPt r (2 * j)).1 - (segPt r (2 * j)).2 + 2 = L2 (segPt r (2 * j)) := by
        simp [L2]; ring
      rw [hL, h2]
      omega
    have hhex_le : hexVal (segPt r (2 * j)) ≤ 3 * (r : ℤ) + 2 := by
      rw [hexVal_le_iff, h0, h1, h2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hhex_ge : 3 * (r : ℤ) + 1 ≤ hexVal (segPt r (2 * j)) := by
      rw [hexVal]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      rw [h1, abs_of_neg (by omega)]
      omega
    refine ⟨⟨hmod, hhex_le⟩, fun hprev => ?_⟩
    have := hprev.2
    omega
  · subst hj
    obtain ⟨h0, h1, h2⟩ := L_segPt_odd r j
    have hjr : j < r := by omega
    have hmod : ((segPt r (2 * j + 1)).1 - (segPt r (2 * j + 1)).2 + 2) % 3 ≠ 0 := by
      have hL : (segPt r (2 * j + 1)).1 - (segPt r (2 * j + 1)).2 + 2 =
          L2 (segPt r (2 * j + 1)) := by
        simp [L2]; ring
      rw [hL, h2]
      omega
    have hhex_le : hexVal (segPt r (2 * j + 1)) ≤ 3 * (r : ℤ) + 2 := by
      rw [hexVal_le_iff, h0, h1, h2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hhex_ge : 3 * (r : ℤ) + 1 ≤ hexVal (segPt r (2 * j + 1)) := by
      rw [hexVal]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      rw [h1, abs_of_neg (by omega)]
      omega
    refine ⟨⟨hmod, hhex_le⟩, fun hprev => ?_⟩
    have := hprev.2
    omega

private lemma segPt_sector_bounds {r k : ℕ} (_hr : 1 ≤ r) (hk : k ≤ 2 * r) :
    L1 (segPt r k) ≤ -(3 * (r : ℤ) + 1) ∧ 2 ≤ L2 (segPt r k) ∧
      -(3 * (r : ℤ)) ≤ L0 (segPt r k) ∧ L0 (segPt r k) ≤ 1 := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show j + j = 2 * j by omega] at hj
    subst hj
    obtain ⟨h0, h1, h2⟩ := L_segPt_even r j
    omega
  · subst hj
    obtain ⟨h0, h1, h2⟩ := L_segPt_odd r j
    omega

private def ringPt (r idx : ℕ) : ℤ × ℤ :=
  cRot^[idx / (2 * r + 1)] (segPt r (idx % (2 * r + 1)))

private def ringPts (r : ℕ) : List (ℤ × ℤ) :=
  (List.range (12 * r + 6)).map (ringPt r)

private lemma ringPt_inV {r idx : ℕ} (hr : 1 ≤ r) (_hidx : idx < 12 * r + 6) :
    inV r (ringPt r idx) ∧ ¬ inV (r - 1) (ringPt r idx) := by
  have hk : idx % (2 * r + 1) ≤ 2 * r := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hseg := segPt_inV hr hk
  refine ⟨(inV_cRot_iff _ r _).mpr hseg.1, ?_⟩
  intro hprev
  exact hseg.2 ((inV_cRot_iff _ (r - 1) _).mp hprev)

private lemma cRot_pow_injective (s : ℕ) : Function.Injective (cRot^[s]) := by
  induction s with
  | zero => exact Function.injective_id
  | succ s ih =>
    rw [Function.iterate_succ']
    exact cRot_inj.comp ih

private lemma segPt_inj {r k₁ k₂ : ℕ} (h : segPt r k₁ = segPt r k₂) : k₁ = k₂ := by
  have hx := congrArg Prod.fst h
  simp only [segPt] at hx
  omega

private lemma ringPt_sector_disjoint {r s k₁ k₂ : ℕ} (hr : 1 ≤ r)
    (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (hk1 : k₁ ≤ 2 * r) (hk2 : k₂ ≤ 2 * r) :
    segPt r k₁ ≠ cRot^[s] (segPt r k₂) := by
  intro heq
  obtain ⟨ha1, ha2, ha0_lo, ha0_hi⟩ := segPt_sector_bounds hr hk1
  obtain ⟨hb1, hb2, hb0_lo, hb0_hi⟩ := segPt_sector_bounds hr hk2
  have hL0 : L0 (cRot^[s] (segPt r k₂)) = L0 (segPt r k₁) := congrArg L0 heq.symm
  have hL1 : L1 (cRot^[s] (segPt r k₂)) = L1 (segPt r k₁) := congrArg L1 heq.symm
  have hL2 : L2 (cRot^[s] (segPt r k₂)) = L2 (segPt r k₁) := congrArg L2 heq.symm
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c0, c1, c2⟩ := L_cRot (segPt r k₂)
    simp only [Function.iterate_one] at hL0 hL1 hL2
    omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot (segPt r k₂)
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot (segPt r k₂))
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hL0 hL1 hL2
    omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot (segPt r k₂)
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot (segPt r k₂))
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot (segPt r k₂)))
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hL0 hL1 hL2
    omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot (segPt r k₂)
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot (segPt r k₂))
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot (segPt r k₂)))
    obtain ⟨f0, f1, f2⟩ := L_cRot (cRot (cRot (cRot (segPt r k₂))))
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hL0 hL1 hL2
    omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot (segPt r k₂)
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot (segPt r k₂))
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot (segPt r k₂)))
    obtain ⟨f0, f1, f2⟩ := L_cRot (cRot (cRot (cRot (segPt r k₂))))
    obtain ⟨g0, g1, g2⟩ := L_cRot (cRot (cRot (cRot (cRot (segPt r k₂)))))
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hL0 hL1 hL2
    omega

private lemma ringPt_inj {r i₁ i₂ : ℕ} (hr : 1 ≤ r)
    (hi1 : i₁ < 12 * r + 6) (hi2 : i₂ < 12 * r + 6) (h : ringPt r i₁ = ringPt r i₂) :
    i₁ = i₂ := by
  let w := 2 * r + 1
  have hw : 12 * r + 6 = 6 * w := by dsimp [w]; omega
  let s₁ := i₁ / w
  let k₁ := i₁ % w
  let s₂ := i₂ / w
  let k₂ := i₂ % w
  have hs1 : s₁ < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hs2 : s₂ < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hk1 : k₁ ≤ 2 * r := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hk2 : k₂ ≤ 2 * r := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hs_eq : s₁ = s₂ := by
    have hs1' : s₁ ≤ 5 := Nat.lt_succ_iff.mp hs1
    have hs2' : s₂ ≤ 5 := Nat.lt_succ_iff.mp hs2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc : cRot^[s₂ - s₁] (segPt r k₂) = segPt r k₁ := by
        apply cRot_pow_injective s₁
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
        exact h.symm
      exact ringPt_sector_disjoint hr (Nat.sub_pos_of_lt hlt)
        (le_trans (Nat.sub_le _ _) hs2') hk1 hk2 hc.symm
    · have hc : cRot^[s₁ - s₂] (segPt r k₁) = segPt r k₂ := by
        apply cRot_pow_injective s₂
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
        exact h
      exact ringPt_sector_disjoint hr (Nat.sub_pos_of_lt hlt)
        (le_trans (Nat.sub_le _ _) hs1') hk2 hk1 hc.symm
  have hseg : segPt r k₁ = segPt r k₂ := by
    apply cRot_pow_injective s₁
    change ringPt r i₁ = cRot^[s₁] (segPt r k₂)
    rw [h]
    simp [ringPt, w, s₂, k₂, hs_eq]
  have hk_eq := segPt_inj hseg
  rw [← Nat.div_add_mod i₁ w, ← Nat.div_add_mod i₂ w]
  dsimp [s₁, k₁, s₂, k₂] at hs_eq hk_eq
  rw [hs_eq, hk_eq]

private lemma ringPts_nodup {r : ℕ} (hr : 1 ≤ r) : (ringPts r).Nodup := by
  rw [ringPts, List.nodup_map_iff_inj_on List.nodup_range]
  intro i₁ hi₁ i₂ hi₂ h
  rw [List.mem_range] at hi₁ hi₂
  exact ringPt_inj hr hi₁ hi₂ h

private lemma segPt_of_sector {r : ℕ} (hr : 1 ≤ r) {p : ℤ × ℤ}
    (hp : inV r p) (hL1 : L1 p ≤ -(3 * (r : ℤ) + 1)) (hL2 : 2 ≤ L2 p) :
    ∃ k ≤ 2 * r, segPt r k = p := by
  have hmod := hp.1
  have hhex := hp.2
  rw [hexVal_le_iff] at hhex
  simp only [L0, L1, L2] at hhex hL1 hL2
  have hX : -(r : ℤ) ≤ p.1 ∧ p.1 ≤ (r : ℤ) := ⟨by omega, by omega⟩
  refine ⟨(p.1 + r).toNat, by omega, ?_⟩
  have hkZ : ((p.1 + r).toNat : ℤ) = p.1 + r := by omega
  have hfst : (segPt r (p.1 + r).toNat).1 = p.1 := by
    simp [segPt, hkZ]
  have hsnd : (segPt r (p.1 + r).toNat).2 = p.2 := by
    have hL1_cases : (p.1 + 1) + 2 * (p.2 - 1) = -(3 * (r : ℤ) + 1) ∨
        (p.1 + 1) + 2 * (p.2 - 1) = -(3 * (r : ℤ) + 2) := by omega
    simp only [segPt, hkZ]
    rcases hL1_cases with hcase | hcase
    · have hev : (p.1 + r + 1) % 2 = 1 := by omega
      have hdiv : ((p.1 + r).toNat + 1) / 2 = ((p.1 + r + 1) / 2).toNat := by omega
      omega
    · have hodd : (p.1 + r + 1) % 2 = 0 := by omega
      have hdiv : ((p.1 + r).toNat + 1) / 2 = ((p.1 + r + 1) / 2).toNat := by omega
      omega
  exact Prod.ext hfst hsnd

private lemma inV_diff_surj {r : ℕ} (hr : 1 ≤ r) {q : ℤ × ℤ}
    (hq : inV r q) (hq_not : ¬ inV (r - 1) q) :
    q ∈ ringPts r := by
  have hmod := hq.1
  have hhex : hexVal q ≤ 3 * (r : ℤ) + 2 := hq.2
  have hgt : 3 * (r : ℤ) ≤ hexVal q := by
    by_contra hle
    exact hq_not ⟨hmod, by omega⟩
  have hL0_mod : L0 q = L1 q + L2 q := by simp [L0, L1, L2]; ring
  have hL1_mod : (q.1 - q.2 + 2) = L2 q := by simp [L2]; ring
  have hdiv3 : L2 q % 3 ≠ 0 ∧ L0 q % 3 ≠ 0 ∧ L1 q % 3 ≠ 0 := by
    simp only [L0, L1, L2] at *
    exact ⟨by omega, by omega, by omega⟩
  have hgt1 : 3 * (r : ℤ) + 1 ≤ hexVal q := by
    simp only [hexVal, le_max_iff, le_abs] at hgt ⊢
    rcases hgt with (h | h) | (h | h) | (h | h)
    · left; left; omega
    · left; right; omega
    · right; left; left; omega
    · right; left; right; omega
    · right; right; left; omega
    · right; right; right; omega
  have hsectors :
      (L1 q ≤ -(3 * (r : ℤ) + 1) ∧ 2 ≤ L2 q) ∨
      (3 * (r : ℤ) + 1 ≤ L2 q ∧ 2 ≤ L0 q) ∨
      (3 * (r : ℤ) + 1 ≤ L0 q ∧ 2 ≤ L1 q) ∨
      (3 * (r : ℤ) + 1 ≤ L1 q ∧ L2 q ≤ -2) ∨
      (L2 q ≤ -(3 * (r : ℤ) + 1) ∧ L0 q ≤ -2) ∨
      (L0 q ≤ -(3 * (r : ℤ) + 1) ∧ L1 q ≤ -2) := by
    rw [hexVal_le_iff] at hhex
    simp only [hexVal, le_max_iff, le_abs] at hgt1
    rcases hgt1 with (h | h) | (h | h) | (h | h) <;> omega
  have hfrom_rot : ∀ (m s : ℕ), s < 6 → m + s = 6 →
      inV r (cRot^[m] q) →
      L1 (cRot^[m] q) ≤ -(3 * (r : ℤ) + 1) →
      2 ≤ L2 (cRot^[m] q) → q ∈ ringPts r := by
    intro m s hs hms hin hL1 hL2
    obtain ⟨k, hk, hseg⟩ := segPt_of_sector hr hin hL1 hL2
    rw [ringPts, List.mem_map]
    refine ⟨s * (2 * r + 1) + k, List.mem_range.mpr (by nlinarith), ?_⟩
    simp only [ringPt, Nat.mul_comm s (2 * r + 1), Nat.mul_add_div (by omega : 0 < 2 * r + 1),
      Nat.div_eq_of_lt (by omega : k < 2 * r + 1), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : k < 2 * r + 1)]
    rw [hseg, ← Function.iterate_add_apply, add_comm s m, hms, cRot_pow_six]
  rcases hsectors with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨k, hk, hseg⟩ := segPt_of_sector hr hq ha hb
    rw [ringPts, List.mem_map]
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    simp [ringPt, Nat.div_eq_of_lt (by omega : k < 2 * r + 1),
      Nat.mod_eq_of_lt (by omega : k < 2 * r + 1), hseg]
  · obtain ⟨c0, c1, c2⟩ := L_cRot q
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot q)
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot q))
    obtain ⟨f0, f1, f2⟩ := L_cRot (cRot (cRot (cRot q)))
    obtain ⟨g0, g1, g2⟩ := L_cRot (cRot (cRot (cRot (cRot q))))
    refine hfrom_rot 5 1 (by omega) (by omega) ((inV_cRot_iff 5 r q).mpr hq) ?_ ?_
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot q
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot q)
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot q))
    obtain ⟨f0, f1, f2⟩ := L_cRot (cRot (cRot (cRot q)))
    refine hfrom_rot 4 2 (by omega) (by omega) ((inV_cRot_iff 4 r q).mpr hq) ?_ ?_
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot q
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot q)
    obtain ⟨e0, e1, e2⟩ := L_cRot (cRot (cRot q))
    refine hfrom_rot 3 3 (by omega) (by omega) ((inV_cRot_iff 3 r q).mpr hq) ?_ ?_
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot q
    obtain ⟨d0, d1, d2⟩ := L_cRot (cRot q)
    refine hfrom_rot 2 4 (by omega) (by omega) ((inV_cRot_iff 2 r q).mpr hq) ?_ ?_
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; omega
  · obtain ⟨c0, c1, c2⟩ := L_cRot q
    refine hfrom_rot 1 5 (by omega) (by omega) ((inV_cRot_iff 1 r q).mpr hq) ?_ ?_
    · simp only [Function.iterate_one]; omega
    · simp only [Function.iterate_one]; omega

private def ringHead (r idx : ℕ) : Fin 6 :=
  if idx = 0 then 5
  else if idx = 1 then 4
  else
    let j := idx - 1
    let s : Fin 6 := Fin.ofNat 6 (j / (2 * r + 1))
    let k := j % (2 * r + 1)
    if k % 2 = 1 then s - 1 else s

private lemma step_left {p : ℤ × ℤ} {h : Fin 6} {vis : List (ℤ × ℤ)}
    (hcand : p + dvec (h + 1) ∉ vis) :
    step (p, h, vis) = (p + dvec (h + 1), h + 1, (p + dvec (h + 1)) :: vis) := by
  simp [step, hcand]

private lemma step_right {p : ℤ × ℤ} {h : Fin 6} {vis : List (ℤ × ℤ)}
    (hcand : p + dvec (h + 1) ∈ vis) :
    step (p, h, vis) = (p + dvec (h - 1), h - 1, (p + dvec (h - 1)) :: vis) := by
  simp [step, hcand]

private lemma segPt_step_even (r j : ℕ) :
    segPt r (2 * j) + dvec 5 = segPt r (2 * j + 1) := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  ext <;> simp [segPt, dvec, h1, h2] <;> omega

private lemma segPt_step_odd (r j : ℕ) :
    segPt r (2 * j + 1) + dvec 0 = segPt r (2 * j + 2) := by
  have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have h2 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
  ext <;> simp [segPt, dvec, h1, h2]
  omega

private lemma segPt_corner_step (r : ℕ) :
    segPt r (2 * r) + dvec 1 = cRot (segPt r 0) := by
  have h1 : (2 * r + 1) / 2 = r := by omega
  ext <;> simp [segPt, dvec, cRot, rot, h1] <;> omega

private lemma segPt_cand_even_inV {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) (hjr : j < r) :
    inV (r - 1) (segPt r (2 * j) + dvec 1) := by
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [(add_dvec_eq (segPt r (2 * j))).2.1]
  simp only [inV, hexVal_le_iff, segPt, hdiv, L0, L1, L2]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma segPt_zero_step_right {r : ℕ} (hr : 1 ≤ r) :
    inV (r - 1) ((-(r : ℤ), -((r - 1 : ℕ) : ℤ)) + dvec 0) ∧
      (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) + dvec 4 = segPt r 0 := by
  refine ⟨?_, ?_⟩
  · rw [(add_dvec_eq (-(r : ℤ), -((r - 1 : ℕ) : ℤ))).1]
    simp only [inV, hexVal_le_iff, L0, L1, L2]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · ext <;> simp [dvec, segPt]
    omega

private lemma segPt_one_step_left (r : ℕ) :
    segPt r 0 + dvec 5 = segPt r 1 := segPt_step_even r 0

private lemma walk_five :
    (walk 5).1 = (-1, 0) ∧ (walk 5).2.1 = 5 ∧
      ∀ q : ℤ × ℤ, q ∈ (walk 5).2.2 ↔ inV 0 q := by
  refine ⟨by decide, by decide, fun q => ?_⟩
  have hvis : (walk 5).2.2 =
      [(-1, 0), (-2, 1), (-2, 2), (-1, 2), (0, 1), (0, 0)] := by decide
  rw [hvis]
  constructor
  · intro hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [inV, hexVal, L0, L1, L2]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [inV, hexVal, L0, L1, L2]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [inV, hexVal, L0, L1, L2]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [inV, hexVal, L0, L1, L2]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [inV, hexVal, L0, L1, L2]
    rcases List.mem_singleton.mp hq with rfl
    simp [inV, hexVal, L0, L1, L2]
  · rintro ⟨hmod, hhex⟩
    rw [hexVal_le_iff] at hhex
    simp only [L0, L1, L2] at hhex
    have hx : q.1 = -2 ∨ q.1 = -1 ∨ q.1 = 0 := by omega
    have hy : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 := by omega
    rcases q with ⟨x, y⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | decide | (exfalso; omega)

private lemma ringHead_of_ge2 {r idx : ℕ} (h : 2 ≤ idx) :
    ringHead r idx =
      if ((idx - 1) % (2 * r + 1)) % 2 = 1
      then Fin.ofNat 6 ((idx - 1) / (2 * r + 1)) - 1
      else Fin.ofNat 6 ((idx - 1) / (2 * r + 1)) := by
  unfold ringHead
  rw [if_neg (by omega), if_neg (by omega)]

private lemma ringHead_succ {r idx : ℕ} (hr : 1 ≤ r) (hidx : idx < 12 * r + 6) :
    let h := ringHead r idx
    let p := if idx = 0 then (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) else ringPt r (idx - 1)
    let p_next := ringPt r idx
    let h_next := ringHead r (idx + 1)
    (h_next = h - 1 ∧ p + dvec (h - 1) = p_next ∧ inV (r - 1) (p + dvec (h + 1))) ∨
      (h_next = h + 1 ∧ p + dvec (h + 1) = p_next ∧ ¬ inV (r - 1) p_next) := by
  intro h p p_next h_next
  by_cases h0 : idx = 0
  · subst h0
    left
    have hh : h = 5 := rfl
    have hh' : h_next = 4 := rfl
    obtain ⟨hin, hstep⟩ := segPt_zero_step_right hr
    refine ⟨by rw [hh, hh']; rfl, ?_, ?_⟩
    · simpa [p, p_next, ringPt, hh] using hstep
    · simpa [p, hh] using hin
  · by_cases h1 : idx = 1
    · subst h1
      right
      have hh : h = 4 := rfl
      have hh' : h_next = 5 := by
        dsimp [h_next]
        rw [ringHead_of_ge2 (by omega)]
        have hm0 : 1 / (2 * r + 1) = 0 := Nat.div_eq_of_lt (by omega)
        have hm1 : 1 % (2 * r + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hm0, hm1]
        decide
      refine ⟨by rw [hh, hh']; rfl, ?_, (ringPt_inV hr hidx).2⟩
      have hp : p = segPt r 0 := by simp [p, ringPt]
      have hpn : p_next = segPt r 1 := by
        have hlt : 1 < 2 * r + 1 := by omega
        simp [p_next, ringPt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      rw [hp, hpn, hh]
      exact segPt_one_step_left r
    · have hj_ge : 2 ≤ idx := by omega
      let w := 2 * r + 1
      let s := idx / w
      let k := idx % w
      have hs : s < 6 := Nat.div_lt_of_lt_mul (by dsimp [w]; omega)
      by_cases hk0 : k = 0
      · right
        have hs_pos : 1 ≤ s := by
          by_contra hs0
          have h0s : s = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hs0)
          have hidx0 : idx = 0 := by
            have hd := (Nat.div_add_mod idx w).symm
            dsimp [s, k] at h0s hk0
            rw [h0s, hk0] at hd
            simpa using hd
          exact h0 hidx0
        have hidx_eq : idx = w * s := by
          have hd := (Nat.div_add_mod idx w).symm
          dsimp [s, k] at hk0 ⊢
          rw [hk0, add_zero] at hd
          exact hd
        have hidx_sub : idx - 1 = w * (s - 1) + 2 * r := by
          rw [hidx_eq]
          dsimp [w]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hs_succ, Nat.succ_sub_one, Nat.succ_eq_add_one]
          calc (2 * r + 1) * (s' + 1) - 1
              = (2 * r + 1) * s' + (2 * r + 1) - 1 := by ring
            _ = (2 * r + 1) * s' + 2 * r := by omega
        have hj_div : (idx - 1) / w = s - 1 := by
          rw [hidx_sub, Nat.mul_add_div (by dsimp [w]; omega),
            Nat.div_eq_of_lt (by dsimp [w]; omega), add_zero]
        have hj_mod : (idx - 1) % w = 2 * r := by
          rw [hidx_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [w]; omega)]
        have hh : h = Fin.ofNat 6 (s - 1) := by
          dsimp [h]
          rw [ringHead_of_ge2 hj_ge]
          change (if ((idx - 1) % w) % 2 = 1 then _ else _) = _
          rw [hj_mod, hj_div]
          have hpar : (2 * r) % 2 = 0 := by omega
          simp [hpar]
        have hh' : h_next = Fin.ofNat 6 s := by
          dsimp [h_next]
          rw [ringHead_of_ge2 (by omega)]
          have hdiv' : ((idx + 1) - 1) / w = s := by simp [s]
          have hmod' : ((idx + 1) - 1) % w = 0 := by simpa using hk0
          change (if (((idx + 1) - 1) % w) % 2 = 1 then _ else _) = _
          rw [hmod', hdiv']
          simp
        have hfin : Fin.ofNat 6 s = Fin.ofNat 6 (s - 1) + 1 := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hs_succ, Nat.succ_sub_one]
          exact fin6_ofNat_succ s'
        refine ⟨by rw [hh, hh', hfin], ?_, (ringPt_inV hr hidx).2⟩
        have hp : p = cRot^[s - 1] (segPt r (2 * r)) := by
          simp only [p, h0, ↓reduceIte, ringPt]
          change cRot^[(idx - 1) / w] (segPt r ((idx - 1) % w)) = _
          rw [hj_div, hj_mod]
        have hpn : p_next = cRot^[s] (segPt r 0) := by
          simp only [p_next, ringPt]
          change cRot^[s] (segPt r k) = _
          rw [hk0]
        rw [hp, hpn, hh]
        have hcs : cRot^[s] (segPt r 0) = cRot^[s - 1] (cRot (segPt r 0)) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hs_succ, Nat.succ_sub_one, Function.iterate_succ_apply]
        rw [hcs, ← segPt_corner_step r, cRot_pow_add_dvec, add_comm 1 _, ← hfin]
      · have hidx_eq : idx = w * s + k := (Nat.div_add_mod idx w).symm
        have hk_lt : k < w := Nat.mod_lt idx (by dsimp [w]; omega)
        have hk_pos : 1 ≤ k := by omega
        have hj_div : (idx - 1) / w = s := by
          rw [hidx_eq, show w * s + k - 1 = w * s + (k - 1) by omega,
            Nat.mul_add_div (by dsimp [w]; omega),
            Nat.div_eq_of_lt (by omega : k - 1 < w), add_zero]
        have hj_mod : (idx - 1) % w = k - 1 := by
          rw [hidx_eq, show w * s + k - 1 = w * s + (k - 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : k - 1 < w)]
        rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [show j + j = 2 * j by omega] at hj
          have hj_pos : 1 ≤ j := by omega
          have hjr : j ≤ r := by dsimp [w] at hk_lt; omega
          right
          have hpar1 : (k - 1) % 2 = 1 := by omega
          have hpar2 : k % 2 = 0 := by omega
          have hh : h = Fin.ofNat 6 s - 1 := by
            dsimp [h]
            rw [ringHead_of_ge2 hj_ge]
            change (if ((idx - 1) % w) % 2 = 1 then _ else _) = _
            rw [hj_mod, hj_div, hpar1]
            simp
          have hh' : h_next = Fin.ofNat 6 s := by
            dsimp [h_next]
            rw [ringHead_of_ge2 (by omega)]
            change (if (((idx + 1) - 1) % w) % 2 = 1 then _ else _) = _
            have hmod' : ((idx + 1) - 1) % w = k := rfl
            have hdiv' : ((idx + 1) - 1) / w = s := rfl
            rw [hmod', hdiv', hpar2]
            simp
          refine ⟨by rw [hh, hh', sub_add_cancel], ?_, (ringPt_inV hr hidx).2⟩
          have hp : p = cRot^[s] (segPt r (2 * (j - 1) + 1)) := by
            simp only [p, h0, ↓reduceIte, ringPt]
            change cRot^[(idx - 1) / w] (segPt r ((idx - 1) % w)) = _
            rw [hj_div, hj_mod, show k - 1 = 2 * (j - 1) + 1 by omega]
          have hpn : p_next = cRot^[s] (segPt r (2 * (j - 1) + 2)) := by
            simp only [p_next, ringPt]
            change cRot^[s] (segPt r k) = _
            rw [show k = 2 * (j - 1) + 2 by omega]
          rw [hp, hpn, hh, sub_add_cancel, ← segPt_step_odd r (j - 1), cRot_pow_add_dvec]
          simp
        · have hjr : j < r := by dsimp [w] at hk_lt; omega
          left
          have hpar1 : (k - 1) % 2 = 0 := by omega
          have hpar2 : k % 2 = 1 := by omega
          have hh : h = Fin.ofNat 6 s := by
            dsimp [h]
            rw [ringHead_of_ge2 hj_ge]
            change (if ((idx - 1) % w) % 2 = 1 then _ else _) = _
            rw [hj_mod, hj_div, hpar1]
            simp
          have hh' : h_next = Fin.ofNat 6 s - 1 := by
            dsimp [h_next]
            rw [ringHead_of_ge2 (by omega)]
            change (if (((idx + 1) - 1) % w) % 2 = 1 then _ else _) = _
            have hmod' : ((idx + 1) - 1) % w = k := rfl
            have hdiv' : ((idx + 1) - 1) / w = s := rfl
            rw [hmod', hdiv', hpar2]
            simp
          refine ⟨by rw [hh, hh'], ?_, ?_⟩
          · have hp : p = cRot^[s] (segPt r (2 * j)) := by
              simp only [p, h0, ↓reduceIte, ringPt]
              change cRot^[(idx - 1) / w] (segPt r ((idx - 1) % w)) = _
              rw [hj_div, hj_mod, show k - 1 = 2 * j by omega]
            have hpn : p_next = cRot^[s] (segPt r (2 * j + 1)) := by
              simp only [p_next, ringPt]
              change cRot^[s] (segPt r k) = _
              rw [hj]
            rw [hp, hpn, hh, ← segPt_step_even r j, cRot_pow_add_dvec, add_comm (5 : Fin 6)]
            have hsub1 : ∀ x : Fin 6, x - 1 = x + 5 := by decide
            rw [hsub1]
          · have hp : p = cRot^[s] (segPt r (2 * j)) := by
              simp only [p, h0, ↓reduceIte, ringPt]
              change cRot^[(idx - 1) / w] (segPt r ((idx - 1) % w)) = _
              rw [hj_div, hj_mod, show k - 1 = 2 * j by omega]
            rw [hp, hh]
            have hrot : cRot^[s] (segPt r (2 * j)) + dvec (Fin.ofNat 6 s + 1) =
                cRot^[s] (segPt r (2 * j) + dvec 1) := by
              rw [cRot_pow_add_dvec, add_comm (1 : Fin 6)]
            rw [hrot, inV_cRot_iff]
            have hj1 : 1 ≤ j ∨ 1 ≤ s := by
              by_contra hcon
              have hj0 : j = 0 := by omega
              have hs0 : s = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp fun hs_le => hcon (Or.inr hs_le))
              have hidx1 : idx = 1 := by
                have hd := (Nat.div_add_mod idx w).symm
                dsimp [s, k] at hs0
                rw [hs0, mul_zero, zero_add] at hd
                change idx = k at hd
                omega
              exact h1 hidx1
            rcases hj1 with hj_ge1 | hs_ge1
            · exact segPt_cand_even_inV hr hj_ge1 hjr
            · have hj0_or : j = 0 ∨ 1 ≤ j := by omega
              rcases hj0_or with rfl | hj_ge1
              · rw [(add_dvec_eq (segPt r 0)).2.1]
                simp only [inV, hexVal_le_iff, segPt, L0, L1, L2]
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              · exact segPt_cand_even_inV hr hj_ge1 hjr

private lemma walk_ring_step (r : ℕ) (hr : 1 ≤ r)
    (hprev_p : (walk (T (r - 1))).1 = (-(r : ℤ), -((r - 1 : ℕ) : ℤ)))
    (hprev_h : (walk (T (r - 1))).2.1 = 5)
    (hprev_v : ∀ q : ℤ × ℤ, q ∈ (walk (T (r - 1))).2.2 ↔ inV (r - 1) q)
    (idx : ℕ) (hidx : idx ≤ 12 * r + 6) :
    (walk (T (r - 1) + idx)).1 =
        (if idx = 0 then (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) else ringPt r (idx - 1)) ∧
      (walk (T (r - 1) + idx)).2.1 = ringHead r idx ∧
      ∀ q : ℤ × ℤ, q ∈ (walk (T (r - 1) + idx)).2.2 ↔
        inV (r - 1) q ∨ q ∈ (ringPts r).take idx := by
  induction idx with
  | zero =>
    exact ⟨by simpa using hprev_p, by simpa [ringHead] using hprev_h, by simpa using hprev_v⟩
  | succ idx ih =>
    obtain ⟨ih_p, ih_h, ih_v⟩ := ih (Nat.le_of_lt hidx)
    have hstep_walk : walk (T (r - 1) + (idx + 1)) = step (walk (T (r - 1) + idx)) := by
      rw [← add_assoc]
      exact Function.iterate_succ_apply' step (T (r - 1) + idx) _
    rw [hstep_walk]
    rcases hweq : walk (T (r - 1) + idx) with ⟨p, h, vis⟩
    rw [hweq] at ih_p ih_h ih_v
    dsimp only at ih_p ih_h ih_v
    subst ih_p; subst ih_h
    have htake : (ringPts r).take (idx + 1) = (ringPts r).take idx ++ [ringPt r idx] := by
      rw [List.take_succ_eq_append_getElem (by simp [ringPts]; omega)]
      simp [ringPts]
    rcases ringHead_succ hr hidx with ⟨hh, hp, hin⟩ | ⟨hh, hp, hnot⟩
    · have hcand : (if idx = 0 then (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) else ringPt r (idx - 1)) +
          dvec (ringHead r idx + 1) ∈ vis := (ih_v _).mpr (Or.inl hin)
      rw [step_right hcand]
      refine ⟨by simpa [hh] using hp, hh.symm, fun q => ?_⟩
      rw [List.mem_cons, ih_v, htake, List.mem_append, List.mem_singleton]
      rw [hp]
      tauto
    · have hnot_mem : ringPt r idx ∉ vis := by
        rw [ih_v]
        rintro (hV | htake_mem)
        · exact hnot hV
        · have hnd := ringPts_nodup hr
          have hlen : idx < (ringPts r).length := by simp [ringPts]; omega
          have htake_eq : (ringPts r).take idx ++ (ringPts r).drop idx = ringPts r :=
            List.take_append_drop idx _
          have hnd_app : ((ringPts r).take idx ++ (ringPts r).drop idx).Nodup := by
            rwa [htake_eq]
          have hdisj := List.disjoint_of_nodup_append hnd_app
          have hdrop_mem : ringPt r idx ∈ (ringPts r).drop idx := by
            have hdrop_hd : (ringPts r).drop idx = (ringPts r)[idx] :: (ringPts r).drop (idx + 1) :=
              List.drop_eq_getElem_cons hlen
            rw [hdrop_hd, show (ringPts r)[idx] = ringPt r idx by simp [ringPts]]
            exact List.Mem.head _
          exact hdisj htake_mem hdrop_mem
      have hcand : (if idx = 0 then (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) else ringPt r (idx - 1)) +
          dvec (ringHead r idx + 1) ∉ vis := by
        rw [hp]
        exact hnot_mem
      rw [step_left hcand]
      refine ⟨by simpa [hh] using hp, hh.symm, fun q => ?_⟩
      rw [List.mem_cons, ih_v, htake, List.mem_append, List.mem_singleton]
      rw [hp]
      tauto

private lemma walk_T_inv (r : ℕ) :
    (walk (T r)).1 = (-(r + 1 : ℤ), -(r : ℤ)) ∧
      (walk (T r)).2.1 = 5 ∧
      ∀ q : ℤ × ℤ, q ∈ (walk (T r)).2.2 ↔ inV r q := by
  induction r with
  | zero => simpa [T] using walk_five
  | succ r ih =>
    have hT : T (r + 1) = T r + (12 * (r + 1) + 6) := by simp [T]; ring
    rw [hT]
    have hstep := walk_ring_step (r + 1) (by omega) (by simpa using ih.1)
      (by simpa using ih.2.1) (by simpa using ih.2.2) (12 * (r + 1) + 6) le_rfl
    simp only [Nat.succ_sub_one] at hstep
    have hnum_eq : 12 * (r + 1) + 6 - 1 = (2 * (r + 1) + 1) * 5 + 2 * (r + 1) := by omega
    have hdiv : (12 * (r + 1) + 6 - 1) / (2 * (r + 1) + 1) = 5 :=
      (div_mod_of_eq hnum_eq (by omega)).1
    have hmod : (12 * (r + 1) + 6 - 1) % (2 * (r + 1) + 1) = 2 * (r + 1) :=
      (div_mod_of_eq hnum_eq (by omega)).2
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep.1, if_neg (by omega)]
      change cRot^[(12 * (r + 1) + 6 - 1) / (2 * (r + 1) + 1)]
          (segPt (r + 1) ((12 * (r + 1) + 6 - 1) % (2 * (r + 1) + 1))) = _
      rw [hdiv, hmod]
      have hseg : segPt (r + 1) (2 * (r + 1)) = ((r : ℤ) + 1, -2 * ((r : ℤ) + 1)) := by
        have hd : (2 * (r + 1) + 1) / 2 = r + 1 := by omega
        ext <;> simp [segPt, hd] <;> omega
      rw [hseg]
      ext <;> simp [Function.iterate_succ_apply', cRot, rot] <;> ring
    · rw [hstep.2.1, ringHead_of_ge2 (by omega)]
      have hpar : (2 * (r + 1)) % 2 = 0 := by omega
      change (if ((12 * (r + 1) + 6 - 1) % (2 * (r + 1) + 1)) % 2 = 1 then _ else _) = 5
      rw [hmod, hdiv, hpar]
      rfl
    · intro q
      rw [hstep.2.2]
      have htake : (ringPts (r + 1)).take (12 * (r + 1) + 6) = ringPts (r + 1) := by
        simp [ringPts]
      rw [htake]
      constructor
      · rintro (hprev | hmem)
        · exact inV_mono (by omega) hprev
        · rw [ringPts, List.mem_map] at hmem
          rcases hmem with ⟨idx, hidx, rfl⟩
          rw [List.mem_range] at hidx
          exact (ringPt_inV (by omega) hidx).1
      · intro hq
        by_cases hprev : inV r q
        · exact Or.inl hprev
        · exact Or.inr (inV_diff_surj (by omega) hq hprev)

private def cellStep (r m : ℕ) : ℕ :=
  if m < r then 2 * m + 1
  else if m < 2 * r then 2 * m + 2
  else if m < 3 * r then 2 * m + 3
  else if m < 4 * r then 2 * m + 4
  else if m < 5 * r then 2 * m + 5
  else 2 * m + 6

private lemma cellStep_bounds {r m : ℕ} (_hr : 1 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 6 * r) :
    1 ≤ cellStep r m ∧ cellStep r m ≤ 12 * r + 6 := by
  simp only [cellStep]
  split_ifs <;> omega

private lemma cellStep_strictMono {r : ℕ} : StrictMono (cellStep r) := by
  intro a b hab
  simp only [cellStep]
  split_ifs <;> omega

private def cellCenter (r m : ℕ) : ℤ × ℤ :=
  let dt := cellStep r m
  let s := (dt - 1) / (2 * r + 1)
  ringPt r (dt - 1) - dvec (Fin.ofNat 6 (s + 5))

private lemma cellCenter_spec {r m : ℕ} (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 6 * r) :
    let dt := cellStep r m
    (∃ k0 : Fin 6, cellCenter r m + dvec k0 = ringPt r (dt - 1)) ∧
    ∀ k : Fin 6, inV (r - 1) (cellCenter r m + dvec k) ∨
      cellCenter r m + dvec k ∈ (ringPts r).take dt := by
  intro dt
  let w := 2 * r + 1
  let s := (dt - 1) / w
  let rem := (dt - 1) % w
  have hdt_b := cellStep_bounds hr hm1 hm2
  have hs_lt : s < 6 := Nat.div_lt_of_lt_mul (by dsimp [w]; omega)
  have hmem_take : ∀ i : ℕ, i < dt → ringPt r i ∈ (ringPts r).take dt := by
    intro i hi
    have hlt : i < (ringPts r).length := by simp [ringPts]; omega
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [ringPts]; omega, ?_⟩
    simp [ringPts]
  have hrem_even : ∃ j : ℕ, rem = 2 * j ∧
      (s = 0 → 1 ≤ j ∧ j < r) ∧ (1 ≤ s → s < 5 → j < r) ∧ (s = 5 → j ≤ r) := by
    dsimp [s, rem, dt, cellStep, w]
    split_ifs with h1 h2 h3 h4 h5
    · have hs0 : (2 * m) / (2 * r + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hm0 : (2 * m) % (2 * r + 1) = 2 * m := Nat.mod_eq_of_lt (by omega)
      refine ⟨m, hm0, fun _ => ⟨hm1, h1⟩, fun h => by omega, fun h => by omega⟩
    · have hm' : ∃ j, m = r + j ∧ j < r := ⟨m - r, by omega, by omega⟩
      rcases hm' with ⟨j, rfl, hj⟩
      have hd := div_mod_of_eq (by ring : 2 * (r + j) + 1 = (2 * r + 1) * 1 + 2 * j) (by omega)
      refine ⟨j, hd.2, fun h => by rw [show 2 * (r + j) + 2 - 1 = 2 * (r + j) + 1 by omega, hd.1] at h; omega,
        fun _ _ => hj, fun h => by rw [show 2 * (r + j) + 2 - 1 = 2 * (r + j) + 1 by omega, hd.1] at h; omega⟩
    · have hm' : ∃ j, m = 2 * r + j ∧ j < r := ⟨m - 2 * r, by omega, by omega⟩
      rcases hm' with ⟨j, rfl, hj⟩
      have hd := div_mod_of_eq (by ring : 2 * (2 * r + j) + 2 = (2 * r + 1) * 2 + 2 * j) (by omega)
      refine ⟨j, hd.2, fun h => by rw [show 2 * (2 * r + j) + 3 - 1 = 2 * (2 * r + j) + 2 by omega, hd.1] at h; omega,
        fun _ _ => hj, fun h => by rw [show 2 * (2 * r + j) + 3 - 1 = 2 * (2 * r + j) + 2 by omega, hd.1] at h; omega⟩
    · have hm' : ∃ j, m = 3 * r + j ∧ j < r := ⟨m - 3 * r, by omega, by omega⟩
      rcases hm' with ⟨j, rfl, hj⟩
      have hd := div_mod_of_eq (by ring : 2 * (3 * r + j) + 3 = (2 * r + 1) * 3 + 2 * j) (by omega)
      refine ⟨j, hd.2, fun h => by rw [show 2 * (3 * r + j) + 4 - 1 = 2 * (3 * r + j) + 3 by omega, hd.1] at h; omega,
        fun _ _ => hj, fun h => by rw [show 2 * (3 * r + j) + 4 - 1 = 2 * (3 * r + j) + 3 by omega, hd.1] at h; omega⟩
    · have hm' : ∃ j, m = 4 * r + j ∧ j < r := ⟨m - 4 * r, by omega, by omega⟩
      rcases hm' with ⟨j, rfl, hj⟩
      have hd := div_mod_of_eq (by ring : 2 * (4 * r + j) + 4 = (2 * r + 1) * 4 + 2 * j) (by omega)
      refine ⟨j, hd.2, fun h => by rw [show 2 * (4 * r + j) + 5 - 1 = 2 * (4 * r + j) + 4 by omega, hd.1] at h; omega,
        fun _ _ => hj, fun h => by rw [show 2 * (4 * r + j) + 5 - 1 = 2 * (4 * r + j) + 4 by omega, hd.1] at h; omega⟩
    · have hm' : ∃ j, m = 5 * r + j ∧ j ≤ r := ⟨m - 5 * r, by omega, by omega⟩
      rcases hm' with ⟨j, rfl, hj⟩
      have hd := div_mod_of_eq (by ring : 2 * (5 * r + j) + 5 = (2 * r + 1) * 5 + 2 * j) (by omega)
      refine ⟨j, hd.2, fun h => by rw [show 2 * (5 * r + j) + 6 - 1 = 2 * (5 * r + j) + 5 by omega, hd.1] at h; omega,
        fun _ hs5 => by rw [show 2 * (5 * r + j) + 6 - 1 = 2 * (5 * r + j) + 5 by omega, hd.1] at hs5; omega, fun _ => hj⟩
  rcases hrem_even with ⟨j, hrem, hs0_b, hs14_b, hs5_b⟩
  have hdt_decomp : dt - 1 = s * w + 2 * j := by
    rw [Nat.mul_comm s w, ← hrem]
    exact (Nat.div_add_mod (dt - 1) w).symm
  have hcent : cellCenter r m = cRot^[s] (segPt r (2 * j) - dvec 5) := by
    dsimp [cellCenter]
    change ringPt r (dt - 1) - dvec (Fin.ofNat 6 (s + 5)) = _
    rw [cRot_pow_sub_dvec]
    congr 1
    · simp only [ringPt]
      change cRot^[s] (segPt r rem) = _
      rw [hrem]
    · congr 1
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add]
      omega
  refine ⟨⟨Fin.ofNat 6 (s + 5), by dsimp [cellCenter]; exact sub_add_cancel _ _⟩, fun k => ?_⟩
  have hk_eq : k = (k - Fin.ofNat 6 s) + Fin.ofNat 6 s := (sub_add_cancel _ _).symm
  rw [hk_eq, hcent, ← cRot_pow_add_dvec]
  have hj_le : j ≤ r := by
    by_cases hs0 : s = 0
    · exact (hs0_b hs0).2.le
    · by_cases hs5 : s = 5
      · exact hs5_b hs5
      · exact (hs14_b (Nat.pos_of_ne_zero hs0) (lt_of_le_of_ne (Nat.lt_succ_iff.mp hs_lt) hs5)).le
  generalize hk0_eq : k - Fin.ofNat 6 s = k0
  have hk0_or : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 := by
    fin_cases k0 <;> simp
  rcases hk0_or with rfl | rfl | rfl | rfl | rfl | rfl
  · -- k0 = 0
    by_cases hjr : j < r
    · left
      rw [inV_cRot_iff]
      have hd : (2 * j + 1) / 2 = j := by omega
      rw [(sub_dvec5_add (segPt r (2 * j))).1]
      simp only [inV, hexVal_le_iff, segPt, hd, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hj_eq : j = r := by omega
      have hs5 : s = 5 := by
        by_contra hns5
        by_cases hs0 : s = 0
        · exact hjr (hs0_b hs0).2
        · exact hjr (hs14_b (Nat.pos_of_ne_zero hs0) (lt_of_le_of_ne (Nat.lt_succ_iff.mp hs_lt) hns5))
      right
      have hpt : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 0) = ringPt r 0 := by
        have hseg : segPt r (2 * j) - dvec 5 + dvec 0 = cRot (segPt r 0) := by
          rw [hj_eq]
          have hd : (2 * r + 1) / 2 = r := by omega
          ext <;> simp [segPt, dvec, cRot, rot, hd] <;> ring
        rw [hseg, hs5, ← Function.iterate_succ_apply, cRot_pow_six]
        simp [ringPt]
      rw [hpt]
      exact hmem_take 0 (by omega)
  · -- k0 = 1
    left
    rw [inV_cRot_iff]
    have hd : (2 * j + 1) / 2 = j := by omega
    rw [(sub_dvec5_add (segPt r (2 * j))).2.1]
    simp only [inV, hexVal_le_iff, segPt, hd, L0, L1, L2]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- k0 = 2
    by_cases hj1 : 1 ≤ j
    · left
      rw [inV_cRot_iff]
      have hd : (2 * j + 1) / 2 = j := by omega
      rw [(sub_dvec5_add (segPt r (2 * j))).2.2]
      simp only [inV, hexVal_le_iff, segPt, hd, L0, L1, L2]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hj0 : j = 0 := by omega
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have := hs0_b (Nat.lt_one_iff.mp (Nat.not_le.mp hs0))
        omega
      right
      have hseg : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 2) = ringPt r ((s - 1) * w + (2 * r - 2)) := by
        have hcrot : segPt r (2 * j) - dvec 5 + dvec 2 = (-((r : ℤ) + 2), -(r : ℤ) + 2) := by
          ext <;> simp [segPt, dvec, hj0] <;> omega
        have hstep1 : cRot (-((r : ℤ) + 2), -(r : ℤ) + 2) = segPt r (2 * r - 2) := by
          have hd : (2 * r - 2 + 1) / 2 = r - 1 := by omega
          ext <;> simp [cRot, rot, segPt, hd] <;> omega
        have hs' : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 2) = cRot^[s - 1] (segPt r (2 * r - 2)) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hcrot, hs_succ, Nat.succ_sub_one, Function.iterate_succ_apply, hstep1]
        rw [hs']
        have hdm := div_mod_of_eq (by rw [mul_comm (s - 1) w] : (s - 1) * w + (2 * r - 2) = w * (s - 1) + (2 * r - 2)) (by dsimp [w]; omega)
        change cRot^[s - 1] (segPt r (2 * r - 2)) =
          cRot^[((s - 1) * w + (2 * r - 2)) / w] (segPt r (((s - 1) * w + (2 * r - 2)) % w))
        rw [hdm.1, hdm.2]
      rw [hseg]
      refine hmem_take _ ?_
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
      have hs_mul : s * w = s' * w + w := by rw [hs_succ, Nat.succ_eq_add_one, add_mul, one_mul]
      have hdt_val : dt = s' * (2 * r + 1) + (2 * r + 2) := by
        have h1 := hdt_decomp
        rw [hj0, hs_mul] at h1
        dsimp [w] at h1
        omega
      rw [hs_succ, Nat.succ_sub_one]
      dsimp [w]
      omega
  · -- k0 = 3
    by_cases hj1 : 1 ≤ j
    · right
      have hseg : segPt r (2 * j) - dvec 5 + dvec 3 = segPt r (2 * j - 2) := by
        have h1 : (2 * j + 1) / 2 = j := by omega
        have h2 : (2 * j - 2 + 1) / 2 = j - 1 := by omega
        ext <;> simp [segPt, dvec, h1, h2] <;> omega
      have hpt : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 3) = ringPt r (s * w + (2 * j - 2)) := by
        rw [hseg]
        have hdm := div_mod_of_eq (by rw [mul_comm s w] : s * w + (2 * j - 2) = w * s + (2 * j - 2)) (by dsimp [w]; omega)
        change cRot^[s] (segPt r (2 * j - 2)) =
          cRot^[(s * w + (2 * j - 2)) / w] (segPt r ((s * w + (2 * j - 2)) % w))
        rw [hdm.1, hdm.2]
      rw [hpt]
      exact hmem_take _ (by omega)
    · have hj0 : j = 0 := by omega
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have := hs0_b (Nat.lt_one_iff.mp (Nat.not_le.mp hs0))
        omega
      right
      have hseg : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 3) = ringPt r ((s - 1) * w + (2 * r - 1)) := by
        have hcrot : segPt r (2 * j) - dvec 5 + dvec 3 = (-((r : ℤ) + 2), -(r : ℤ) + 1) := by
          ext <;> simp [segPt, dvec, hj0]
          omega
        have hstep1 : cRot (-((r : ℤ) + 2), -(r : ℤ) + 1) = segPt r (2 * r - 1) := by
          have hd : (2 * r - 1 + 1) / 2 = r := by omega
          ext <;> simp [cRot, rot, segPt, hd] <;> omega
        have hs' : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 3) = cRot^[s - 1] (segPt r (2 * r - 1)) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hcrot, hs_succ, Nat.succ_sub_one, Function.iterate_succ_apply, hstep1]
        rw [hs']
        have hdm := div_mod_of_eq (by rw [mul_comm (s - 1) w] : (s - 1) * w + (2 * r - 1) = w * (s - 1) + (2 * r - 1)) (by dsimp [w]; omega)
        change cRot^[s - 1] (segPt r (2 * r - 1)) =
          cRot^[((s - 1) * w + (2 * r - 1)) / w] (segPt r (((s - 1) * w + (2 * r - 1)) % w))
        rw [hdm.1, hdm.2]
      rw [hseg]
      refine hmem_take _ ?_
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
      have hs_mul : s * w = s' * w + w := by rw [hs_succ, Nat.succ_eq_add_one, add_mul, one_mul]
      have hdt_val : dt = s' * (2 * r + 1) + (2 * r + 2) := by
        have h1 := hdt_decomp
        rw [hj0, hs_mul] at h1
        dsimp [w] at h1
        omega
      rw [hs_succ, Nat.succ_sub_one]
      dsimp [w]
      omega
  · -- k0 = 4
    by_cases hj1 : 1 ≤ j
    · right
      have hseg : segPt r (2 * j) - dvec 5 + dvec 4 = segPt r (2 * j - 1) := by
        have h1 : (2 * j + 1) / 2 = j := by omega
        have h2 : (2 * j - 1 + 1) / 2 = j := by omega
        ext <;> simp [segPt, dvec, h1, h2]
        omega
      have hpt : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 4) = ringPt r (s * w + (2 * j - 1)) := by
        rw [hseg]
        have hdm := div_mod_of_eq (by rw [mul_comm s w] : s * w + (2 * j - 1) = w * s + (2 * j - 1)) (by dsimp [w]; omega)
        change cRot^[s] (segPt r (2 * j - 1)) =
          cRot^[(s * w + (2 * j - 1)) / w] (segPt r ((s * w + (2 * j - 1)) % w))
        rw [hdm.1, hdm.2]
      rw [hpt]
      exact hmem_take _ (by omega)
    · have hj0 : j = 0 := by omega
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have := hs0_b (Nat.lt_one_iff.mp (Nat.not_le.mp hs0))
        omega
      right
      have hseg : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 4) = ringPt r ((s - 1) * w + 2 * r) := by
        have hcrot : segPt r (2 * j) - dvec 5 + dvec 4 = (-((r : ℤ) + 1), -(r : ℤ)) := by
          ext <;> simp [segPt, dvec, hj0]
          omega
        have hstep1 : cRot (-((r : ℤ) + 1), -(r : ℤ)) = segPt r (2 * r) := by
          have hd : (2 * r + 1) / 2 = r := by omega
          ext <;> simp [cRot, rot, segPt, hd] <;> omega
        have hs' : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 4) = cRot^[s - 1] (segPt r (2 * r)) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
          rw [hcrot, hs_succ, Nat.succ_sub_one, Function.iterate_succ_apply, hstep1]
        rw [hs']
        have hdm := div_mod_of_eq (by rw [mul_comm (s - 1) w] : (s - 1) * w + 2 * r = w * (s - 1) + 2 * r) (by dsimp [w]; omega)
        change cRot^[s - 1] (segPt r (2 * r)) =
          cRot^[((s - 1) * w + 2 * r) / w] (segPt r (((s - 1) * w + 2 * r) % w))
        rw [hdm.1, hdm.2]
      rw [hseg]
      refine hmem_take _ ?_
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_succ⟩
      have hs_mul : s * w = s' * w + w := by rw [hs_succ, Nat.succ_eq_add_one, add_mul, one_mul]
      have hdt_val : dt = s' * (2 * r + 1) + (2 * r + 2) := by
        have h1 := hdt_decomp
        rw [hj0, hs_mul] at h1
        dsimp [w] at h1
        omega
      rw [hs_succ, Nat.succ_sub_one]
      dsimp [w]
      omega
  · -- k0 = 5
    right
    have hseg : segPt r (2 * j) - dvec 5 + dvec 5 = segPt r (2 * j) := sub_add_cancel _ _
    have hpt : cRot^[s] (segPt r (2 * j) - dvec 5 + dvec 5) = ringPt r (dt - 1) := by
      rw [hseg]
      change cRot^[s] (segPt r (2 * j)) = cRot^[(dt - 1) / w] (segPt r ((dt - 1) % w))
      rw [← hrem]
    rw [hpt]
    exact hmem_take (dt - 1) (by omega)

private lemma cells_on_ring {r : ℕ} (hr : 1 ≤ r) (idx : ℕ) (hidx : idx ≤ 12 * r + 6) :
    cells (T (r - 1) + idx) =
      N (r - 1) + ((Finset.Icc 1 (6 * r)).filter fun m => cellStep r m ≤ idx).card := by
  let S_t : Set (ℤ × ℤ) := {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk (T (r - 1) + idx)).2.2}
  let S_prev : Set (ℤ × ℤ) := {c : ℤ × ℤ | inHex (r - 1) c}
  let S_full : Set (ℤ × ℤ) := {c : ℤ × ℤ | inHex r c}
  have hprev := walk_T_inv (r - 1)
  have hprev1 : (walk (T (r - 1))).1 = (-(r : ℤ), -((r - 1 : ℕ) : ℤ)) := by
    rw [hprev.1]
    congr 1
    omega
  have hwalk := walk_ring_step r hr hprev1 hprev.2.1 hprev.2.2 idx hidx
  have hmem_vis : ∀ q : ℤ × ℤ, q ∈ (walk (T (r - 1) + idx)).2.2 → inV r q := by
    intro q hq
    rw [hwalk.2.2] at hq
    rcases hq with h0 | h1
    · exact inV_mono (by omega) h0
    · have := List.mem_of_mem_take h1
      rw [ringPts, List.mem_map] at this
      rcases this with ⟨i, hi, heq_pt⟩
      rw [List.mem_range] at hi
      rw [← heq_pt]
      exact (ringPt_inV hr hi).1
  have hsub_full : S_t ⊆ S_full := by
    intro c hc
    exact (inHex_iff_all_dvec r c).mp fun k => hmem_vis _ (hc k)
  have hsub_prev : S_prev ⊆ S_t := by
    intro c hc k
    rw [hwalk.2.2]
    exact Or.inl ((inHex_iff_all_dvec (r - 1) c).mpr hc k)
  have hcell_on : ∀ m ∈ Finset.Icc 1 (6 * r),
      (cellCenter r m ∈ S_t ↔ cellStep r m ≤ idx) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨⟨k0, hk0⟩, hall⟩ := cellCenter_spec hr hm.1 hm.2
    constructor
    · intro hcm
      have hvis := hcm k0
      rw [hk0, hwalk.2.2] at hvis
      have hdt := cellStep_bounds hr hm.1 hm.2
      have hnot_prev := (ringPt_inV hr (by omega : cellStep r m - 1 < 12 * r + 6)).2
      rcases hvis with h0 | h1
      · exact absurd h0 hnot_prev
      · by_contra hlt
        have hidx_lt : idx < cellStep r m := by omega
        have htake_eq : (ringPts r).take idx ++ (ringPts r).drop idx = ringPts r :=
          List.take_append_drop idx _
        have hnd : ((ringPts r).take idx ++ (ringPts r).drop idx).Nodup := by
          rw [htake_eq]; exact ringPts_nodup hr
        have hdisj := List.disjoint_of_nodup_append hnd
        have hdrop : ringPt r (cellStep r m - 1) ∈ (ringPts r).drop idx := by
          rw [List.mem_iff_getElem]
          refine ⟨cellStep r m - 1 - idx, ?_, ?_⟩
          · simp [ringPts]; omega
          · rw [List.getElem_drop]
            simp [ringPts, show idx + (cellStep r m - 1 - idx) = cellStep r m - 1 by omega]
        exact hdisj h1 hdrop
    · intro hle k
      rw [hwalk.2.2]
      rcases hall k with h0 | h1
      · exact Or.inl h0
      · right
        have : (ringPts r).take (cellStep r m) =
            ((ringPts r).take idx).take (cellStep r m) := by
          rw [List.take_take, Nat.min_eq_left hle]
        rw [this] at h1
        exact List.mem_of_mem_take h1
  have hcell_inFull : ∀ m ∈ Finset.Icc 1 (6 * r), cellCenter r m ∈ S_full := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨_, hall⟩ := cellCenter_spec hr hm.1 hm.2
    refine (inHex_iff_all_dvec r _).mp fun k => ?_
    rcases hall k with h0 | h1
    · exact inV_mono (by omega) h0
    · have := List.mem_of_mem_take h1
      rw [ringPts, List.mem_map] at this
      rcases this with ⟨i, hi, heq_pt⟩
      rw [List.mem_range] at hi
      rw [← heq_pt]
      exact (ringPt_inV hr hi).1
  have hcell_notPrev : ∀ m ∈ Finset.Icc 1 (6 * r), cellCenter r m ∉ S_prev := by
    intro m hm hprev
    rw [Finset.mem_Icc] at hm
    obtain ⟨⟨k0, hk0⟩, _⟩ := cellCenter_spec hr hm.1 hm.2
    have hdt := cellStep_bounds hr hm.1 hm.2
    have hnot := (ringPt_inV hr (by omega : cellStep r m - 1 < 12 * r + 6)).2
    have hvin := (inHex_iff_all_dvec (r - 1) _).mpr hprev k0
    rw [hk0] at hvin
    exact hnot hvin
  have hcell_inj : Set.InjOn (cellCenter r) (Finset.Icc 1 (6 * r) : Set (ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := cellStep_bounds hr hm₁.1 hm₁.2
      have h2 := cellStep_bounds hr hm₂.1 hm₂.2
      have hlt_step : cellStep r m₁ < cellStep r m₂ := cellStep_strictMono hlt
      obtain ⟨⟨k0, hk0⟩, _⟩ := cellCenter_spec hr hm₂.1 hm₂.2
      obtain ⟨_, hall1⟩ := cellCenter_spec hr hm₁.1 hm₁.2
      have hmem1 : cellCenter r m₁ + dvec k0 ∈ (walk (T (r - 1) + cellStep r m₁)).2.2 := by
        have hw1 := walk_ring_step r hr hprev1 hprev.2.1 hprev.2.2 (cellStep r m₁) h1.2
        rw [hw1.2.2]
        exact hall1 k0
      rw [heq, hk0] at hmem1
      have hw1 := walk_ring_step r hr hprev1 hprev.2.1 hprev.2.2 (cellStep r m₁) h1.2
      rw [hw1.2.2] at hmem1
      rcases hmem1 with hprev' | htake'
      · exact (ringPt_inV hr (by omega : cellStep r m₂ - 1 < 12 * r + 6)).2 hprev'
      · have htake_eq : (ringPts r).take (cellStep r m₁) ++ (ringPts r).drop (cellStep r m₁) =
            ringPts r := List.take_append_drop _ _
        have hnd : ((ringPts r).take (cellStep r m₁) ++
            (ringPts r).drop (cellStep r m₁)).Nodup := by
          rw [htake_eq]; exact ringPts_nodup hr
        have hdisj := List.disjoint_of_nodup_append hnd
        have hdrop : ringPt r (cellStep r m₂ - 1) ∈ (ringPts r).drop (cellStep r m₁) := by
          rw [List.mem_iff_getElem]
          refine ⟨cellStep r m₂ - 1 - cellStep r m₁, ?_, ?_⟩
          · simp [ringPts]; omega
          · rw [List.getElem_drop]
            simp [ringPts, show cellStep r m₁ + (cellStep r m₂ - 1 - cellStep r m₁) =
              cellStep r m₂ - 1 by omega]
        exact hdisj htake' hdrop
    · have h1 := cellStep_bounds hr hm₁.1 hm₁.2
      have h2 := cellStep_bounds hr hm₂.1 hm₂.2
      have hlt_step : cellStep r m₂ < cellStep r m₁ := cellStep_strictMono hlt
      obtain ⟨⟨k0, hk0⟩, _⟩ := cellCenter_spec hr hm₁.1 hm₁.2
      obtain ⟨_, hall2⟩ := cellCenter_spec hr hm₂.1 hm₂.2
      have hmem2 : cellCenter r m₂ + dvec k0 ∈ (walk (T (r - 1) + cellStep r m₂)).2.2 := by
        have hw2 := walk_ring_step r hr hprev1 hprev.2.1 hprev.2.2 (cellStep r m₂) h2.2
        rw [hw2.2.2]
        exact hall2 k0
      rw [← heq, hk0] at hmem2
      have hw2 := walk_ring_step r hr hprev1 hprev.2.1 hprev.2.2 (cellStep r m₂) h2.2
      rw [hw2.2.2] at hmem2
      rcases hmem2 with hprev' | htake'
      · exact (ringPt_inV hr (by omega : cellStep r m₁ - 1 < 12 * r + 6)).2 hprev'
      · have htake_eq : (ringPts r).take (cellStep r m₂) ++ (ringPts r).drop (cellStep r m₂) =
            ringPts r := List.take_append_drop _ _
        have hnd : ((ringPts r).take (cellStep r m₂) ++
            (ringPts r).drop (cellStep r m₂)).Nodup := by
          rw [htake_eq]; exact ringPts_nodup hr
        have hdisj := List.disjoint_of_nodup_append hnd
        have hdrop : ringPt r (cellStep r m₁ - 1) ∈ (ringPts r).drop (cellStep r m₂) := by
          rw [List.mem_iff_getElem]
          refine ⟨cellStep r m₁ - 1 - cellStep r m₂, ?_, ?_⟩
          · simp [ringPts]; omega
          · rw [List.getElem_drop]
            simp [ringPts, show cellStep r m₂ + (cellStep r m₁ - 1 - cellStep r m₂) =
              cellStep r m₁ - 1 by omega]
        exact hdisj htake' hdrop
  let F_ring : Finset (ℤ × ℤ) := (Finset.Icc 1 (6 * r)).image (cellCenter r)
  have hdisj_full : Disjoint S_prev (F_ring : Set (ℤ × ℤ)) := by
    rw [Set.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_coe, Finset.mem_image] at hc2
    rcases hc2 with ⟨m, hm, rfl⟩
    exact hcell_notPrev m hm hc1
  have hsub_union : S_prev ∪ (F_ring : Set (ℤ × ℤ)) ⊆ S_full :=
    Set.union_subset (fun c hc => ⟨hc.1, le_trans hc.2 (by omega)⟩) (fun c hc => by
      rw [Finset.mem_coe, Finset.mem_image] at hc
      rcases hc with ⟨m, hm, rfl⟩
      exact hcell_inFull m hm)
  have hcard_ring : F_ring.card = 6 * r := by
    rw [Finset.card_image_of_injOn hcell_inj, Nat.card_Icc]
    omega
  have hcard_union : Set.ncard (S_prev ∪ (F_ring : Set (ℤ × ℤ))) = N r := by
    rw [Set.ncard_union_eq hdisj_full (hex_finite (r - 1)) (Finset.finite_toSet _)]
    rw [hex_ncard (r - 1), Set.ncard_coe_finset, hcard_ring]
    dsimp [N]
    have h1 : 3 * (r - 1) ^ 2 + 3 * (r - 1) + 1 + 6 * r = 3 * r ^ 2 + 3 * r + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    exact h1
  have hcard_full : Set.ncard S_full = N r := hex_ncard r
  have heq_full : S_prev ∪ (F_ring : Set (ℤ × ℤ)) = S_full :=
    Set.eq_of_subset_of_ncard_le hsub_union (by rw [hcard_union, hcard_full]) (hex_finite r)
  let F_idx : Finset (ℤ × ℤ) :=
    ((Finset.Icc 1 (6 * r)).filter fun m => cellStep r m ≤ idx).image (cellCenter r)
  have hS_t_eq : S_t = S_prev ∪ (F_idx : Set (ℤ × ℤ)) := by
    ext c
    constructor
    · intro hc
      have hfull := hsub_full hc
      rw [← heq_full] at hfull
      rcases hfull with h1 | h2
      · exact Or.inl h1
      · right
        rw [Finset.mem_coe, Finset.mem_image] at h2 ⊢
        rcases h2 with ⟨m, hm, rfl⟩
        exact ⟨m, Finset.mem_filter.mpr ⟨hm, (hcell_on m hm).mp hc⟩, rfl⟩
    · rintro (h1 | h2)
      · exact hsub_prev h1
      · rw [Finset.mem_coe, Finset.mem_image] at h2
        rcases h2 with ⟨m, hm, rfl⟩
        rw [Finset.mem_filter] at hm
        exact (hcell_on m hm.1).mpr hm.2
  have hdisj_idx : Disjoint S_prev (F_idx : Set (ℤ × ℤ)) := by
    refine Disjoint.mono_right ?_ hdisj_full
    exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.filter_subset _ _))
  have hcard_Fidx : F_idx.card = ((Finset.Icc 1 (6 * r)).filter fun m => cellStep r m ≤ idx).card := by
    refine Finset.card_image_of_injOn ?_
    exact hcell_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  change Set.ncard S_t = _
  rw [hS_t_eq, Set.ncard_union_eq hdisj_idx (hex_finite (r - 1)) (Finset.finite_toSet _)]
  rw [hex_ncard (r - 1), Set.ncard_coe_finset, hcard_Fidx]
  rfl

private lemma cells_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : cells t₁ ≤ cells t₂ := by
  have hvis : ∀ t : ℕ, (walk t).2.2 ⊆ (walk (t + 1)).2.2 := by
    intro t q hq
    have hstep : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t _
    rw [hstep]
    rcases hweq : walk t with ⟨p, hd, vis⟩
    rw [hweq] at hq
    dsimp only at hq
    dsimp [step]
    split_ifs <;> exact List.mem_cons_of_mem _ hq
  have hvis_le : ∀ q, q ∈ (walk t₁).2.2 → q ∈ (walk t₂).2.2 := by
    intro q hq
    induction h with
    | refl => exact hq
    | @step k _ ih => exact hvis k ih
  have hsub : {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t₁).2.2} ⊆
      {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t₂).2.2} :=
    fun c hc k => hvis_le _ (hc k)
  have hfin : {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t₂).2.2}.Finite := by
    let B : Finset (ℤ × ℤ) := (walk t₂).2.2.toFinset.image (fun v => v - dvec 0)
    refine Set.Finite.subset (Finset.finite_toSet B) fun c hc => ?_
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨c + dvec 0, List.mem_toFinset.mpr (hc 0), ?_⟩
    ext <;> simp
  exact Set.ncard_le_ncard hsub hfin

private lemma cells_lt_five {t : ℕ} (ht : t < 5) : cells t = 0 := by
  have hsub : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  have hlen : (walk t).2.2.length ≤ 5 := by
    rcases hsub with rfl | rfl | rfl | rfl | rfl <;> decide
  have hempty : {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hc
    have hinj : Function.Injective (fun k : Fin 6 => c + dvec k) := by
      intro k₁ k₂ heq
      have hdiff : dvec k₁ = dvec k₂ := add_left_cancel heq
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [dvec]
    have hcard : 6 ≤ (walk t).2.2.toFinset.card := by
      calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
        _ = ((Finset.univ : Finset (Fin 6)).image (fun k => c + dvec k)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (walk t).2.2.toFinset.card := by
            refine Finset.card_le_card fun v hv => ?_
            rw [Finset.mem_image] at hv
            rcases hv with ⟨k, _, rfl⟩
            exact List.mem_toFinset.mpr (hc k)
    have := List.toFinset_card_le (walk t).2.2
    omega
  simp [cells, hempty]

private lemma ceil_sqrt_ring {r m : ℕ} (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 6 * r) :
    let n : ℕ := N (r - 1) + m
    (2 * (n : ℤ) + ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉) = (T (r - 1) + cellStep r m : ℤ) := by
  intro n
  have hn_eq : (n : ℤ) = 3 * (r : ℤ) ^ 2 - 3 * (r : ℤ) + 1 + (m : ℤ) := by
    dsimp [n, N]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    simp only [Nat.succ_sub_one]
    push_cast
    ring
  have hT_eq : (T (r - 1) : ℤ) = 6 * (r : ℤ) ^ 2 - 1 := by
    dsimp [T]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    simp only [Nat.succ_sub_one]
    push_cast
    ring
  have hceil : ∀ b : ℤ, 1 ≤ b → (b - 1) ^ 2 < 12 * (n : ℤ) - 3 →
      12 * (n : ℤ) - 3 ≤ b ^ 2 → ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = b := by
    intro b hb hlo hhi
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · refine Real.lt_sqrt_of_sq_lt ?_
      exact_mod_cast hlo
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact_mod_cast hhi
  have hrad : (12 * (n : ℤ) - 3 : ℤ) = (6 * (r : ℤ) - 3) ^ 2 + 12 * (m : ℤ) := by
    rw [hn_eq]; ring
  simp only [cellStep]
  split_ifs with h1 h2 h3 h4 h5
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) - 2 :=
      hceil (6 * (r : ℤ) - 2) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) - 1 :=
      hceil (6 * (r : ℤ) - 1) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) :=
      hceil (6 * (r : ℤ)) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) + 1 :=
      hceil (6 * (r : ℤ) + 1) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) + 2 :=
      hceil (6 * (r : ℤ) + 2) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring
  · have hcb : ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = 6 * (r : ℤ) + 3 :=
      hceil (6 * (r : ℤ) + 3) (by omega) (by rw [hrad]; nlinarith) (by rw [hrad]; nlinarith)
    rw [hcb, hn_eq, hT_eq]; push_cast; ring

theorem proof_main :
    ∀ n : ℕ, 0 < n → (a n : ℤ) = 2 * n + ⌈Real.sqrt (12 * n - 3)⌉ := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    have h5 : cells 5 = 1 := by
      have hw := walk_T_inv 0
      have heq : {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk 5).2.2} = {c : ℤ × ℤ | inHex 0 c} := by
        ext c
        simp only [Set.mem_ofPred_eq, ← inHex_iff_all_dvec]
        exact forall_congr' fun k => hw.2.2 _
      change Set.ncard {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk 5).2.2} = 1
      rw [heq, hex_ncard 0]
      norm_num
    have ha1 : a 1 = 5 := by
      refine le_antisymm (Nat.sInf_le (by simp [h5])) (le_csInf ⟨5, by simp [h5]⟩ fun t ht => ?_)
      by_contra hlt
      have ht5 : t < 5 := by omega
      have hc0 := cells_lt_five ht5
      change 1 ≤ cells t at ht
      omega
    rw [ha1]
    have hceil3 : ⌈Real.sqrt (12 * ((1 : ℕ) : ℝ) - 3)⌉ = 3 := by
      rw [show (12 * ((1 : ℕ) : ℝ) - 3) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hceil3]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    have hex : ∃ r : ℕ, 1 ≤ r ∧ N (r - 1) < n ∧ n ≤ N r := by
      have hge : ∃ r, n ≤ N r := ⟨n, by dsimp [N]; nlinarith⟩
      let r := Nat.find hge
      have hr_le : n ≤ N r := Nat.find_spec hge
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        rw [hr_eq] at hr_le
        simp [N] at hr_le
        omega
      have hr_prev : N (r - 1) < n := by
        by_contra hcon
        exact Nat.find_min hge (by omega : r - 1 < r) (by omega)
      exact ⟨r, hr_pos, hr_prev, hr_le⟩
    rcases hex with ⟨r, hr, hlo, hhi⟩
    let m := n - N (r - 1)
    have hm1 : 1 ≤ m := by omega
    have hm2 : m ≤ 6 * r := by
      have hNr : N r = N (r - 1) + 6 * r := by
        dsimp [N]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      omega
    have hn_eq : n = N (r - 1) + m := by omega
    have hdt := cellStep_bounds hr hm1 hm2
    have hcells_dt : cells (T (r - 1) + cellStep r m) = n := by
      rw [cells_on_ring hr (cellStep r m) hdt.2, hn_eq]
      congr 1
      have hfilt : (Finset.Icc 1 (6 * r)).filter (fun j => cellStep r j ≤ cellStep r m) =
          Finset.Icc 1 m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hle⟩
          exact ⟨hj1, cellStep_strictMono.le_iff_le.mp hle⟩
        · rintro ⟨hj1, hj2⟩
          exact ⟨⟨hj1, by omega⟩, cellStep_strictMono.monotone hj2⟩
      rw [hfilt, Nat.card_Icc]
      omega
    have ha_eq : a n = T (r - 1) + cellStep r m := by
      refine le_antisymm (Nat.sInf_le hcells_dt.ge)
        (le_csInf ⟨T (r - 1) + cellStep r m, hcells_dt.ge⟩ fun t ht => ?_)
      by_contra hlt
      have ht_lt : t < T (r - 1) + cellStep r m := by omega
      by_cases hpre : t ≤ T (r - 1)
      · have hle_prev : cells t ≤ cells (T (r - 1)) := cells_mono hpre
        have hprev_eq : cells (T (r - 1)) = N (r - 1) := by
          have hc0 := cells_on_ring hr 0 (by omega)
          have hemp : ((Finset.Icc 1 (6 * r)).filter fun m => cellStep r m ≤ 0) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun m hm => by
              rw [Finset.mem_Icc] at hm
              have := (cellStep_bounds hr hm.1 hm.2).1
              omega
          rw [add_zero, hemp, Finset.card_empty, add_zero] at hc0
          exact hc0
        change n ≤ cells t at ht
        omega
      · have hidx_b : t - T (r - 1) ≤ 12 * r + 6 := by omega
        have ht_eq : t = T (r - 1) + (t - T (r - 1)) := by omega
        change n ≤ cells t at ht
        rw [ht_eq, cells_on_ring hr (t - T (r - 1)) hidx_b] at ht
        have hfilt_sub : ((Finset.Icc 1 (6 * r)).filter
            fun j => cellStep r j ≤ t - T (r - 1)) ⊆ Finset.Icc 1 (m - 1) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          have hlt_j : cellStep r j < cellStep r m := by omega
          exact ⟨hj.1.1, by have := cellStep_strictMono.lt_iff_lt.mp hlt_j; omega⟩
        have hcard_le := Finset.card_le_card hfilt_sub
        rw [Nat.card_Icc] at hcard_le
        omega
    rw [ha_eq, hn_eq]
    exact (ceil_sqrt_ring hr hm1 hm2).symm

end

end OMA.P_oeis_a182617

theorem OMA.solution : type_of% @OMA.S_oeis_a182617.main :=
  OMA.P_oeis_a182617.proof_main
