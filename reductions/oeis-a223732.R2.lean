import OMAStatements.S_oeis_a223732

namespace OMA.R_oeis_a223732_R2

open OMA.S_oeis_a223732

private def signedReps (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}

private def zeroReps (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1) ∧
    (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0)}

private def reducedForms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧
    q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

/-- Finite verification up to 3000: `793` is a term, and no `n` in `(793, 3000]` is. -/
def H1 : Prop :=
  IsTerm 793 ∧ ∀ n : ℕ, 793 < n → n ≤ 3000 → ¬ IsTerm n

/-- Gauss three-square class-number formula for primitive representations with `n > 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n →
    (n % 8 = 3 → (signedReps n).encard = 24 * (reducedForms n).encard) ∧
    ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) →
      (signedReps n).encard = 12 * (reducedForms (4 * n)).encard)

/-- Genus-theory and two-square divisibility for `n > 3` with `n % 8 ∈ {1, 2, 5, 6}`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 < n → (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) →
    (zeroReps n).encard = 0 ∨
    ∃ m : ℕ, 12 * (reducedForms (4 * n)).encard = (m : ℕ∞) * (zeroReps n).encard

/-- Effective class-number lower bounds above 3000. -/
def H4 : Prop :=
  ∀ n : ℕ, 3000 < n →
    (n % 8 = 3 → 2 < (reducedForms n).encard) ∧
    ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) →
      8 < (reducedForms (4 * n)).encard)

section

private lemma even_of_sq_mod_four {a : ℕ} (h : a ^ 2 % 4 = 0) : 2 ∣ a := by
  have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · exfalso
    have hsq : a ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, h1]
    omega
  · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · exfalso
    have hsq : a ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, h3]
    omega

private lemma not_isTerm_of_mod_four {n : ℕ} (h4 : n % 4 = 0) : ¬ IsTerm n := by
  intro ⟨_, hcard⟩
  obtain ⟨⟨x, y, z⟩, hset⟩ := Set.encard_eq_one.mp hcard
  have hmem : (x, y, z) ∈ reps n := hset.symm ▸ Set.mem_singleton (x, y, z)
  rcases hmem with ⟨_, _, _, hsum, hgcd⟩
  have hsq : ∀ a : ℕ, a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    intro a
    have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · left; rw [sq, Nat.mul_mod, h]
    · right; rw [sq, Nat.mul_mod, h]
    · left; rw [sq, Nat.mul_mod, h]
    · right; rw [sq, Nat.mul_mod, h]
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [hsum]; exact h4
  rw [Nat.add_mod, Nat.add_mod (x ^ 2) (y ^ 2) 4] at hmod
  have hxyz : x ^ 2 % 4 = 0 ∧ y ^ 2 % 4 = 0 ∧ z ^ 2 % 4 = 0 := by
    rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;>
      rcases hsq z with hz | hz <;> (rw [hx, hy, hz] at hmod; omega)
  have h2x : 2 ∣ x := even_of_sq_mod_four hxyz.1
  have h2y : 2 ∣ y := even_of_sq_mod_four hxyz.2.1
  have h2z : 2 ∣ z := even_of_sq_mod_four hxyz.2.2
  have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) := Nat.dvd_gcd h2x (Nat.dvd_gcd h2y h2z)
  have h2' : 2 ∣ 1 := hgcd ▸ h2
  exact absurd (Nat.le_of_dvd (by omega) h2') (by omega)

private lemma not_isTerm_of_mod_eight {n : ℕ} (h8 : n % 8 = 7) : ¬ IsTerm n := by
  intro ⟨_, hcard⟩
  obtain ⟨⟨x, y, z⟩, hset⟩ := Set.encard_eq_one.mp hcard
  have hmem : (x, y, z) ∈ reps n := hset.symm ▸ Set.mem_singleton (x, y, z)
  rcases hmem with ⟨_, _, _, hsum, _⟩
  have hsq : ∀ a : ℕ, a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
    intro a
    have hm : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
        a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
    rcases hm with h | h | h | h | h | h | h | h
    · left; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · right; right; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · left; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · right; right; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by rw [hsum]; exact h8
  rw [Nat.add_mod, Nat.add_mod (x ^ 2) (y ^ 2) 8] at hmod
  rcases hsq x with hx | hx | hx <;> rcases hsq y with hy | hy | hy <;>
    rcases hsq z with hz | hz | hz <;> (rw [hx, hy, hz] at hmod; omega)

private lemma zeroReps_empty_of_mod_four_eq_three {n : ℕ} (h4 : n % 4 = 3) : zeroReps n = ∅ := by
  refine Set.ext fun ⟨x, y, z⟩ => ⟨?_, fun h => False.elim h⟩
  rintro ⟨⟨hsum, _⟩, hzero⟩
  have h4z : (n : ℤ) % 4 = 3 := by omega
  have hsq : ∀ a : ℤ, a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    intro a
    have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · left; rw [sq, Int.mul_emod, h]; norm_num
    · right; rw [sq, Int.mul_emod, h]; norm_num
    · left; rw [sq, Int.mul_emod, h]; norm_num
    · right; rw [sq, Int.mul_emod, h]; norm_num
  have h0sq : (0 : ℤ) ^ 2 = 0 := by norm_num
  rcases hzero with hx | hy | hz
  · have hsum' : y ^ 2 + z ^ 2 = (n : ℤ) := by rw [hx, h0sq, zero_add] at hsum; exact hsum
    rcases hsq y with hy | hy <;> rcases hsq z with hz | hz <;> omega
  · have hsum' : x ^ 2 + z ^ 2 = (n : ℤ) := by rw [hy, h0sq, add_zero] at hsum; exact hsum
    rcases hsq x with hx | hx <;> rcases hsq z with hz | hz <;> omega
  · have hsum' : x ^ 2 + y ^ 2 = (n : ℤ) := by rw [hz, h0sq, add_zero] at hsum; exact hsum
    rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;> omega

private lemma signedReps_finite (n : ℕ) : (signedReps n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) n).prod
    ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n))).subset ?_
  have hbound : ∀ a : ℤ, a ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := by
    intro a ha
    constructor <;> by_contra h <;> push_neg at h
    · have : -(n : ℤ) - 1 - a ≥ 0 := by omega
      nlinarith [sq_nonneg (n : ℤ)]
    · have : a - ((n : ℤ) + 1) ≥ 0 := by omega
      nlinarith [sq_nonneg (n : ℤ)]
  rintro ⟨x, y, z⟩ ⟨hsum, _⟩
  exact ⟨hbound x (by nlinarith [sq_nonneg y, sq_nonneg z]),
    hbound y (by nlinarith [sq_nonneg x, sq_nonneg z]),
    hbound z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

private lemma reducedForms_finite (D : ℕ) : (reducedForms D).Finite := by
  refine ((Set.finite_Icc 0 D).prod
    ((Set.finite_Icc (-(D : ℤ)) D).prod (Set.finite_Icc 0 (D + D ^ 2)))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha_pos, hac, hba, _, hdisc, _⟩
  have hb_le_a : -(a : ℤ) ≤ b ∧ b ≤ (a : ℤ) := by
    have hcast : ((b.natAbs : ℕ) : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
    have hnn : (0 : ℤ) ≤ ((b.natAbs : ℕ) : ℤ) := Int.natCast_nonneg b.natAbs
    rcases Int.natAbs_eq b with hb_eq | hb_eq <;> omega
  have hb_sq : b ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith [hb_le_a.1, hb_le_a.2]
  have ha_le : a ≤ D := by
    have hac_z : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
    have ha_z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    have : 3 * (a : ℤ) ^ 2 ≤ (D : ℤ) := by nlinarith
    have : (a : ℤ) ≤ (D : ℤ) := by nlinarith
    exact_mod_cast this
  have ha_le_z : (a : ℤ) ≤ (D : ℤ) := by exact_mod_cast ha_le
  have hb_bound : -(D : ℤ) ≤ b ∧ b ≤ (D : ℤ) := by omega
  have hc_le : c ≤ D + D ^ 2 := by
    have ha_z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    have hc_z : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
    have hbD : b ^ 2 ≤ (D : ℤ) ^ 2 := by nlinarith [hb_bound.1, hb_bound.2]
    have : (c : ℤ) ≤ (D : ℤ) + (D : ℤ) ^ 2 := by nlinarith
    exact_mod_cast this
  exact ⟨⟨Nat.zero_le a, ha_le⟩, hb_bound, ⟨Nat.zero_le c, hc_le⟩⟩

private lemma gcd3_swap12 {u v w : ℕ} (h : Nat.gcd u (Nat.gcd v w) = 1) :
    Nat.gcd v (Nat.gcd u w) = 1 :=
  (Nat.gcd_left_comm u v w).symm.trans h

private lemma gcd3_swap23 {u v w : ℕ} (h : Nat.gcd u (Nat.gcd v w) = 1) :
    Nat.gcd u (Nat.gcd w v) = 1 :=
  (congrArg (Nat.gcd u) (Nat.gcd_comm w v)).trans h

private lemma signedReps_encard_bounds {n : ℕ} (hterm : IsTerm n) :
    ∃ z s : ℕ,
      (zeroReps n).encard = (z : ℕ∞) ∧
      (signedReps n).encard = (s : ℕ∞) ∧
      z < s ∧ s ≤ z + 48 := by
  obtain ⟨⟨a, b, c⟩, hreps⟩ := Set.encard_eq_one.mp hterm.2
  have hp_mem : (a, b, c) ∈ reps n := hreps.symm ▸ Set.mem_singleton (a, b, c)
  rcases hp_mem with ⟨ha_pos, hab, hbc, hsum_abc, hgcd_abc⟩
  simp only [Prod.fst, Prod.snd] at ha_pos hab hbc hsum_abc hgcd_abc
  have hfin_s : (signedReps n).Finite := signedReps_finite n
  have hfin_z : (zeroReps n).Finite := hfin_s.subset (fun _ ht => ht.1)
  refine ⟨hfin_z.toFinset.card, hfin_s.toFinset.card, ?_, ?_, ?_, ?_⟩
  · exact Eq.trans (congrArg Set.encard hfin_z.coe_toFinset.symm)
      (Set.encard_coe_eq_coe_finsetCard hfin_z.toFinset)
  · exact Eq.trans (congrArg Set.encard hfin_s.coe_toFinset.symm)
      (Set.encard_coe_eq_coe_finsetCard hfin_s.toFinset)
  · have hsub_zs : hfin_z.toFinset ⊆ hfin_s.toFinset := fun _ ht =>
      (hfin_s.mem_toFinset).mpr ((hfin_z.mem_toFinset).mp ht).1
    have hne_zs : hfin_z.toFinset ≠ hfin_s.toFinset := by
      intro heq
      have hsum_z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast hsum_abc
      have hmem_s : ((a : ℤ), (b : ℤ), (c : ℤ)) ∈ signedReps n :=
        ⟨hsum_z, hgcd_abc⟩
      have hmem_z : ((a : ℤ), (b : ℤ), (c : ℤ)) ∈ zeroReps n :=
        (hfin_z.mem_toFinset).mp (heq.symm ▸ (hfin_s.mem_toFinset).mpr hmem_s)
      have hz0 : (a : ℤ) = 0 ∨ (b : ℤ) = 0 ∨ (c : ℤ) = 0 := by simpa using hmem_z.2
      rcases hz0 with h0 | h0 | h0 <;> omega
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_zs, hne_zs⟩)
  · let perm : Fin 6 → ℤ × ℤ × ℤ := fun i =>
      match i.1 with
      | 0 => ((a : ℤ), (b : ℤ), (c : ℤ))
      | 1 => ((a : ℤ), (c : ℤ), (b : ℤ))
      | 2 => ((b : ℤ), (a : ℤ), (c : ℤ))
      | 3 => ((b : ℤ), (c : ℤ), (a : ℤ))
      | 4 => ((c : ℤ), (a : ℤ), (b : ℤ))
      | _ => ((c : ℤ), (b : ℤ), (a : ℤ))
    let f : Fin 6 × Bool × Bool × Bool → ℤ × ℤ × ℤ := fun ⟨i, sx, sy, sz⟩ =>
      let p := perm i
      (if sx then -p.1 else p.1, if sy then -p.2.1 else p.2.1, if sz then -p.2.2 else p.2.2)
    let orbit : Finset (ℤ × ℤ × ℤ) := Finset.univ.image f
    have horbit_card : orbit.card ≤ 48 := by
      have hcard_univ : (Finset.univ : Finset (Fin 6 × Bool × Bool × Bool)).card = 48 := by
        calc (Finset.univ : Finset (Fin 6 × Bool × Bool × Bool)).card
            = Fintype.card (Fin 6 × Bool × Bool × Bool) := Finset.card_univ
          _ = Fintype.card (Fin 6) *
                (Fintype.card Bool * (Fintype.card Bool * Fintype.card Bool)) := by
              rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
          _ = 48 := by rw [Fintype.card_fin, Fintype.card_bool]
      exact Finset.card_image_le.trans (le_of_eq hcard_univ)
    have hsub : hfin_s.toFinset ⊆ hfin_z.toFinset ∪ orbit := by
      intro ⟨x, y, z⟩ ht
      have hs : (x, y, z) ∈ signedReps n := (hfin_s.mem_toFinset).mp ht
      by_cases hz : (x, y, z) ∈ zeroReps n
      · exact Finset.mem_union_left orbit ((hfin_z.mem_toFinset).mpr hz)
      · refine Finset.mem_union_right hfin_z.toFinset ?_
        have hx0 : x ≠ 0 := fun h => hz ⟨hs, Or.inl h⟩
        have hy0 : y ≠ 0 := fun h => hz ⟨hs, Or.inr (Or.inl h)⟩
        have hz0 : z ≠ 0 := fun h => hz ⟨hs, Or.inr (Or.inr h)⟩
        set u := x.natAbs
        set v := y.natAbs
        set w := z.natAbs
        have hu : 0 < u := Int.natAbs_pos.mpr hx0
        have hv : 0 < v := Int.natAbs_pos.mpr hy0
        have hw : 0 < w := Int.natAbs_pos.mpr hz0
        have hsq_eq : ∀ t : ℤ, ((t.natAbs : ℕ) : ℤ) ^ 2 = t ^ 2 := by
          intro t
          rcases Int.natAbs_eq t with h | h <;> nlinarith
        have hsum : u ^ 2 + v ^ 2 + w ^ 2 = n := by
          have h1 : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = (n : ℤ) := by
            rw [hsq_eq x, hsq_eq y, hsq_eq z]
            exact hs.1
          exact_mod_cast h1
        have hgcd : Nat.gcd u (Nat.gcd v w) = 1 := hs.2
        have hmem_eq : ∀ p q r : ℕ, (p, q, r) ∈ reps n → p = a ∧ q = b ∧ r = c := by
          intro p q r hp
          have hp' : (p, q, r) = (a, b, c) := Set.mem_singleton_iff.mp (hreps ▸ hp)
          exact ⟨congrArg Prod.fst hp',
            congrArg (fun t => t.2.1) hp',
            congrArg (fun t => t.2.2) hp'⟩
        have hperm : ∃ i : Fin 6, perm i = ((u : ℤ), (v : ℤ), (w : ℤ)) := by
          rcases le_total u v with huv | hvu
          · rcases le_total v w with hvw | hwv
            · obtain ⟨h1, h2, h3⟩ := hmem_eq u v w ⟨hu, huv, hvw, hsum, hgcd⟩
              refine ⟨⟨0, by decide⟩, ?_⟩
              change ((a : ℤ), (b : ℤ), (c : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
              rw [h1, h2, h3]
            · rcases le_total u w with huw | hwu
              · obtain ⟨h1, h2, h3⟩ := hmem_eq u w v
                  ⟨hu, huw, hwv, by linarith, gcd3_swap23 hgcd⟩
                refine ⟨⟨1, by decide⟩, ?_⟩
                change ((a : ℤ), (c : ℤ), (b : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
                rw [h1, h2, h3]
              · obtain ⟨h1, h2, h3⟩ := hmem_eq w u v
                  ⟨hw, hwu, huv, by linarith, gcd3_swap12 (gcd3_swap23 hgcd)⟩
                refine ⟨⟨3, by decide⟩, ?_⟩
                change ((b : ℤ), (c : ℤ), (a : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
                rw [h1, h2, h3]
          · rcases le_total u w with huw | hwu
            · obtain ⟨h1, h2, h3⟩ := hmem_eq v u w
                ⟨hv, hvu, huw, by linarith, gcd3_swap12 hgcd⟩
              refine ⟨⟨2, by decide⟩, ?_⟩
              change ((b : ℤ), (a : ℤ), (c : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
              rw [h1, h2, h3]
            · rcases le_total v w with hvw | hwv
              · obtain ⟨h1, h2, h3⟩ := hmem_eq v w u
                  ⟨hv, hvw, hwu, by linarith, gcd3_swap23 (gcd3_swap12 hgcd)⟩
                refine ⟨⟨4, by decide⟩, ?_⟩
                change ((c : ℤ), (a : ℤ), (b : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
                rw [h1, h2, h3]
              · obtain ⟨h1, h2, h3⟩ := hmem_eq w v u
                  ⟨hw, hwv, hvu, by linarith, gcd3_swap12 (gcd3_swap23 (gcd3_swap12 hgcd))⟩
                refine ⟨⟨5, by decide⟩, ?_⟩
                change ((c : ℤ), (b : ℤ), (a : ℤ)) = ((u : ℤ), (v : ℤ), (w : ℤ))
                rw [h1, h2, h3]
        have hsign : ∀ t : ℤ, ∃ s : Bool, (if s then -(t.natAbs : ℤ) else (t.natAbs : ℤ)) = t := by
          intro t
          rcases Int.natAbs_eq t with h | h
          · exact ⟨false, h.symm⟩
          · exact ⟨true, h.symm⟩
        obtain ⟨i, hi⟩ := hperm
        obtain ⟨sx, hsx⟩ := hsign x
        obtain ⟨sy, hsy⟩ := hsign y
        obtain ⟨sz, hsz⟩ := hsign z
        refine Finset.mem_image.mpr ⟨(i, sx, sy, sz), Finset.mem_univ _, ?_⟩
        have hp1 : (perm i).1 = (u : ℤ) := congrArg Prod.fst hi
        have hp2 : (perm i).2.1 = (v : ℤ) := congrArg (fun t => t.2.1) hi
        have hp3 : (perm i).2.2 = (w : ℤ) := congrArg (fun t => t.2.2) hi
        change (if sx then -(perm i).1 else (perm i).1,
                if sy then -(perm i).2.1 else (perm i).2.1,
                if sz then -(perm i).2.2 else (perm i).2.2) = (x, y, z)
        rw [hp1, hp2, hp3, hsx, hsy, hsz]
    calc hfin_s.toFinset.card
        ≤ (hfin_z.toFinset ∪ orbit).card := Finset.card_le_card hsub
      _ ≤ hfin_z.toFinset.card + orbit.card := Finset.card_union_le _ _
      _ ≤ hfin_z.toFinset.card + 48 := Nat.add_le_add_left horbit_card _

private lemma not_isTerm_of_mod_eight_3 {n : ℕ} (hn : 3000 < n) (h3' : n % 8 = 3)
    (h2 : H2) (h4 : H4) : ¬ IsTerm n := by
  intro hterm
  have hn3 : 3 < n := by omega
  obtain ⟨z, s, hz, hs, _, hle⟩ := signedReps_encard_bounds hterm
  have hemp : zeroReps n = ∅ := zeroReps_empty_of_mod_four_eq_three (by omega)
  have hz0 : z = 0 := by
    have hz0_enc : (z : ℕ∞) = 0 := by
      calc (z : ℕ∞) = (zeroReps n).encard := hz.symm
        _ = (∅ : Set (ℤ × ℤ × ℤ)).encard := congrArg Set.encard hemp
        _ = 0 := Set.encard_empty
    exact_mod_cast hz0_enc
  have hfin := reducedForms_finite n
  set h := hfin.toFinset.card
  have hh : (reducedForms n).encard = (h : ℕ∞) :=
    Eq.trans (congrArg Set.encard hfin.coe_toFinset.symm)
      (Set.encard_coe_eq_coe_finsetCard hfin.toFinset)
  have hgauss_enc : (signedReps n).encard = 24 * (reducedForms n).encard :=
    (h2 n hn3).1 h3'
  have hgauss : s = 24 * h := by
    have hcast : (s : ℕ∞) = ((24 * h : ℕ) : ℕ∞) := by
      calc (s : ℕ∞) = (signedReps n).encard := hs.symm
        _ = 24 * (reducedForms n).encard := hgauss_enc
        _ = 24 * (h : ℕ∞) := congrArg (24 * ·) hh
        _ = ((24 * h : ℕ) : ℕ∞) := by push_cast; rfl
    exact ENat.coe_inj.mp hcast
  have hgt_enc : (2 : ℕ∞) < (reducedForms n).encard := (h4 n hn).1 h3'
  have hgt : 2 < h := by exact_mod_cast (hh ▸ hgt_enc)
  omega

private lemma not_isTerm_of_mod_eight_1256 {n : ℕ} (hn : 3000 < n)
    (hm : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (h2 : H2) (h3 : H3) (h4 : H4) : ¬ IsTerm n := by
  intro hterm
  have hn3 : 3 < n := by omega
  obtain ⟨z, s, hz, hs, hlt, hle⟩ := signedReps_encard_bounds hterm
  have hfin := reducedForms_finite (4 * n)
  set h := hfin.toFinset.card
  have hh : (reducedForms (4 * n)).encard = (h : ℕ∞) :=
    Eq.trans (congrArg Set.encard hfin.coe_toFinset.symm)
      (Set.encard_coe_eq_coe_finsetCard hfin.toFinset)
  have hgauss_enc : (signedReps n).encard = 12 * (reducedForms (4 * n)).encard :=
    (h2 n hn3).2 hm
  have hgauss : s = 12 * h := by
    have hcast : (s : ℕ∞) = ((12 * h : ℕ) : ℕ∞) := by
      calc (s : ℕ∞) = (signedReps n).encard := hs.symm
        _ = 12 * (reducedForms (4 * n)).encard := hgauss_enc
        _ = 12 * (h : ℕ∞) := congrArg (12 * ·) hh
        _ = ((12 * h : ℕ) : ℕ∞) := by push_cast; rfl
    exact ENat.coe_inj.mp hcast
  have hgt_enc : (8 : ℕ∞) < (reducedForms (4 * n)).encard := (h4 n hn).2 hm
  have hgt : 8 < h := by exact_mod_cast (hh ▸ hgt_enc)
  have h3_inst : (zeroReps n).encard = 0 ∨
      ∃ m : ℕ, 12 * (reducedForms (4 * n)).encard = (m : ℕ∞) * (zeroReps n).encard :=
    h3 n hn3 hm
  rcases h3_inst with hz0_enc | ⟨m, hdiv_enc⟩
  · have hz0 : z = 0 := by exact_mod_cast (hz.symm.trans hz0_enc)
    omega
  · have hdiv : 12 * h = m * z := by
      have hcast : ((12 * h : ℕ) : ℕ∞) = ((m * z : ℕ) : ℕ∞) := by
        calc ((12 * h : ℕ) : ℕ∞) = 12 * (h : ℕ∞) := by push_cast; rfl
          _ = 12 * (reducedForms (4 * n)).encard := congrArg (12 * ·) hh.symm
          _ = (m : ℕ∞) * (zeroReps n).encard := hdiv_enc
          _ = (m : ℕ∞) * (z : ℕ∞) := congrArg ((m : ℕ∞) * ·) hz
          _ = ((m * z : ℕ) : ℕ∞) := (Nat.cast_mul m z).symm
      exact ENat.coe_inj.mp hcast
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m'
      · omega
      · omega
      · omega
    have h2z : 2 * z ≤ m * z := Nat.mul_le_mul_right z hm2
    omega

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a223732.main := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, fun n hterm => ?_⟩
  by_contra hle
  by_cases hB : n ≤ 3000
  · exact h1.2 n (by omega) hB hterm
  · have hn : 3000 < n := by omega
    have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hmod with h0 | h1' | h2' | h3' | h4' | h5' | h6' | h7'
    · exact not_isTerm_of_mod_four (by omega) hterm
    · exact not_isTerm_of_mod_eight_1256 hn (Or.inl h1') h2 h3 h4 hterm
    · exact not_isTerm_of_mod_eight_1256 hn (Or.inr (Or.inl h2')) h2 h3 h4 hterm
    · exact not_isTerm_of_mod_eight_3 hn h3' h2 h4 hterm
    · exact not_isTerm_of_mod_four (by omega) hterm
    · exact not_isTerm_of_mod_eight_1256 hn (Or.inr (Or.inr (Or.inl h5'))) h2 h3 h4 hterm
    · exact not_isTerm_of_mod_eight_1256 hn (Or.inr (Or.inr (Or.inr h6'))) h2 h3 h4 hterm
    · exact not_isTerm_of_mod_eight h7' hterm

end OMA.R_oeis_a223732_R2
