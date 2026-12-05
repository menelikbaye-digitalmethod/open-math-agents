import OMAReductions.R_opg_odd_incongruent_covering_systems_R1
import Mathlib

/-!
# Erdős Problem 7 — Ten-Odd-Prime Squarefree Exclusion via CRT-Box Union Bound

No strict covering system of `ℤ` can have all moduli odd, greater than `1`, squarefree, and
supported on at most `10` primes. Removing the single residue class `r p (mod p)` in each prime
coordinate leaves a CRT box of exact size `∏_{p ∈ P} (p - 1)` on which every prime modulus hits `0`
elements and each composite divisor `d = ∏_{p ∈ T} p` (`|T| ≥ 2`) hits at most `∏_{p ∈ P \ T} (p - 1)`
elements. Summing over `|T| ≥ 2` gives covered fraction at most
`∏_{p ∈ P} (1 + 1/(p - 1)) - 1 - ∑_{p ∈ P} 1/(p - 1)`, which at the ten smallest odd primes
`3, 5, 7, 11, 13, 17, 19, 23, 29, 31` equals `1918207783 / 2043740160 < 1` (leaving at least
`125532377 / 2043740160` of the box uncovered).
-/

namespace Gemini1OpgOddCoveringR1H1

/-- Product of `p` over `ps` (right-associated to match `· * p`). -/
def lprod : List ℕ → ℕ
  | [] => 1
  | p :: ps => lprod ps * p

/-- Product of `p - 1` over `ps`. -/
def lprodMinus1 : List ℕ → ℕ
  | [] => 1
  | p :: ps => lprodMinus1 ps * (p - 1)

/-- `(d, b)` for all nonempty subsets `T ⊆ ps`, where `d = ∏_{q∈T} q` and `b = ∏_{q∈ps\T} (q - 1)`. -/
def ntPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
      (ntPairs ps).map (fun db => (db.1, db.2 * (p - 1))) ++
      ((p, lprodMinus1 ps) :: (ntPairs ps).map (fun db => (db.1 * p, db.2)))

/-- `(d, b)` for all composite subsets `T ⊆ ps` (`|T| ≥ 2`). -/
def compPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
      (compPairs ps).map (fun db => (db.1, db.2 * (p - 1))) ++
      (ntPairs ps).map (fun db => (db.1 * p, db.2))

/-- Reduced CRT box in `[0, lprod ps)` avoiding `r q (mod q)` for every `q ∈ ps`. -/
def box (r : ℕ → ℤ) : List ℕ → Finset ℕ
  | [] => {0}
  | p :: ps =>
      ((box r ps ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
        (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - r p)

lemma lprod_pos {ps : List ℕ} (h : ∀ q ∈ ps, 0 < q) : 0 < lprod ps := by
  induction ps with
  | nil => simp [lprod]
  | cons p ps ih =>
    exact Nat.mul_pos (ih fun q hq => h q (List.mem_cons_of_mem p hq)) (h p List.mem_cons_self)

lemma lprodMinus1_pos {ps : List ℕ} (h : ∀ q ∈ ps, 2 ≤ q) : 0 < lprodMinus1 ps := by
  induction ps with
  | nil => simp [lprodMinus1]
  | cons p ps ih =>
    have hp : 2 ≤ p := h p List.mem_cons_self
    exact Nat.mul_pos (ih fun q hq => h q (List.mem_cons_of_mem p hq)) (by omega)

lemma dvd_lprod_of_mem {ps : List ℕ} {q : ℕ} (hq : q ∈ ps) : q ∣ lprod ps := by
  induction ps with
  | nil => exact absurd hq List.not_mem_nil
  | cons p ps ih =>
    simp only [lprod]
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact dvd_mul_left q (lprod ps)
    · exact dvd_mul_of_dvd_left (ih hqps) p

lemma fst_dvd_lprod_ntPairs {ps : List ℕ} : ∀ db ∈ ntPairs ps, db.1 ∣ lprod ps := by
  induction ps with
  | nil => simp [ntPairs]
  | cons p ps ih =>
    intro db hdb
    simp only [ntPairs, lprod, List.mem_append, List.mem_cons, List.mem_map] at hdb ⊢
    rcases hdb with ⟨db', hdb', rfl⟩ | rfl | ⟨db', hdb', rfl⟩
    · exact dvd_mul_of_dvd_left (ih db' hdb') p
    · exact dvd_mul_left p (lprod ps)
    · exact mul_dvd_mul_right (ih db' hdb') p

lemma coprime_lprod_of_prime {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hneq : ∀ q ∈ ps, q.Prime ∧ q ≠ p) : Nat.Coprime (lprod ps) p := by
  induction ps with
  | nil => simp [lprod]
  | cons q ps ih =>
    simp only [lprod]
    have hq := hneq q List.mem_cons_self
    have hqp : Nat.Coprime q p := (Nat.coprime_primes hq.1 hp).mpr hq.2
    exact Nat.Coprime.mul_left (ih fun r hr => hneq r (List.mem_cons_of_mem q hr)) hqp

lemma box_lt_lprod (r : ℕ → ℤ) : ∀ {ps : List ℕ}, (∀ q ∈ ps, 0 < q) → ∀ x ∈ box r ps, x < lprod ps
  | [], _, x, hx => by simp [box, lprod] at hx ⊢; omega
  | p :: ps, hpos, y, hy => by
    simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, _⟩ := hy
    have hxl := box_lt_lprod r (fun q hq => hpos q (List.mem_cons_of_mem p hq)) x hx
    have hL : 0 < lprod ps := lprod_pos fun q hq => hpos q (List.mem_cons_of_mem p hq)
    simp only [lprod]
    nlinarith

/-- Bézout existence of a lift `x + L * k₀` (`k₀ < p`) hitting `c (mod p)`. -/
lemma exists_lift_mod {L p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime L p) (x : ℕ) (c : ℤ) :
    ∃ k₀ < p, (p : ℤ) ∣ ((x + L * k₀ : ℕ) : ℤ) - c := by
  have hp_z : (0 : ℤ) < p := by exact_mod_cast hp
  let u : ℤ := c - (x : ℤ)
  let a : ℤ := Nat.gcdA L p
  let b : ℤ := Nat.gcdB L p
  let z : ℤ := (u * a) % (p : ℤ)
  let q : ℤ := (u * a) / (p : ℤ)
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hp_z.ne'
  have hzlt : z < p := Int.emod_lt_of_pos _ hp_z
  refine ⟨z.toNat, by omega, ?_⟩
  have hkz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hbz : (1 : ℤ) = (L : ℤ) * a + (p : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab L p
    rw [hcop.gcd_eq_one] at h
    simpa [a, b, mul_comm] using h
  have hdiv : z + (p : ℤ) * q = u * a := Int.emod_add_mul_ediv (u * a) (p : ℤ)
  refine ⟨-u * b - (L : ℤ) * q, ?_⟩
  push_cast
  rw [hkz]
  dsimp only [u] at hdiv ⊢
  linear_combination -(c - (x : ℤ)) * hbz + (L : ℤ) * hdiv

/-- Exact hit count (`= W.card`) and avoid count (`= W.card * (p - 1)`) for lifted fibers. -/
lemma lift_hit_and_avoid_card (W : Finset ℕ) (L p : ℕ) (hW : ∀ x ∈ W, x < L)
    (hp : 1 ≤ p) (hcop : Nat.Coprime L p) (c : ℤ) :
    (((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)).filter
        (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)).card = W.card ∧
    (((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)).filter
        (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = W.card * (p - 1) := by
  by_cases hW0 : W = ∅
  · simp [hW0]
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le x₀) (hW x₀ hx₀)
  let S₀ : Finset ℕ := (W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)
  have hS₀_card : S₀.card = W.card * p := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro ⟨x₁, k₁⟩ h₁ ⟨x₂, k₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hx₁ := hW x₁ h₁.1
    have hx₂ := hW x₂ h₂.1
    dsimp at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso; nlinarith
    · simp only [Prod.mk.injEq, and_true]; omega
    · exfalso; nlinarith
  let hit : Finset ℕ := S₀.filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)
  have hhit_le : hit.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun y => y % L)
    · intro y hy
      simp only [hit, S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hy ⊢
      obtain ⟨⟨⟨x, k⟩, ⟨hxW, _⟩, rfl⟩, _⟩ := hy
      dsimp only at hxW ⊢
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x hxW)]
      exact hxW
    · intro y₁ hy₁ y₂ hy₂ hmod
      simp only [hit, S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hy₁ hy₂
      obtain ⟨⟨⟨x₁, k₁⟩, ⟨hx₁, hk₁⟩, rfl⟩, hdvd₁⟩ := hy₁
      obtain ⟨⟨⟨x₂, k₂⟩, ⟨hx₂, hk₂⟩, rfl⟩, hdvd₂⟩ := hy₂
      dsimp only at hx₁ hk₁ hdvd₁ hx₂ hk₂ hdvd₂ hmod ⊢
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₁ hx₁),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₂ hx₂)] at hmod
      subst hmod
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this k₂ hk₂ hdvd₂ k₁ hk₁ hdvd₁ (le_of_not_ge hle)).symm
      have hdiff : (p : ℤ) ∣ ((L * (k₂ - k₁) : ℕ) : ℤ) := by
        have hsub := dvd_sub hdvd₂ hdvd₁
        have heq : ((x₁ + L * k₂ : ℕ) : ℤ) - c - (((x₁ + L * k₁ : ℕ) : ℤ) - c) =
            ((L * (k₂ - k₁) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle]; ring
        rwa [heq] at hsub
      have hpk : p ∣ k₂ - k₁ := hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdiff)
      have hk0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpk (by omega)
      have hkeq : k₁ = k₂ := by omega
      rw [hkeq]
  have hW_le : W.card ≤ hit.card := by
    let pick : ℕ → ℕ := fun x => x + L * Classical.choose (exists_lift_mod (by omega) hcop x c)
    apply Finset.card_le_card_of_injOn pick
    · intro x hx
      have hspec := Classical.choose_spec (exists_lift_mod (by omega) hcop x c)
      simp only [hit, S₀, pick, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hx ⊢
      exact ⟨⟨⟨x, _⟩, ⟨hx, hspec.1⟩, rfl⟩, hspec.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe] at hx₁ hx₂
      have hmod := congrArg (· % L) heq
      dsimp only [pick] at hmod
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₁ hx₁),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₂ hx₂)] at hmod
      exact hmod
  have hhit_eq : hit.card = W.card := le_antisymm hhit_le hW_le
  have hpart : hit.card + (S₀.filter (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = S₀.card :=
    Finset.card_filter_add_card_filter_not _
  have havoid_eq : (S₀.filter (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = W.card * (p - 1) := by
    have hmul : W.card * p = W.card + W.card * (p - 1) := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.mul_succ, add_comm]
    omega
  exact ⟨hhit_eq, havoid_eq⟩

lemma box_card (r : ℕ → ℤ) {ps : List ℕ} (hp_prime : ∀ q ∈ ps, q.Prime)
    (hnodup : ps.Nodup) : (box r ps).card = lprodMinus1 ps := by
  induction ps with
  | nil => simp [box, lprodMinus1]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    have hp : p.Prime := hp_prime p List.mem_cons_self
    have hps_p : ∀ q ∈ ps, q.Prime := fun q hq => hp_prime q (List.mem_cons_of_mem p hq)
    have hcop : Nat.Coprime (lprod ps) p :=
      coprime_lprod_of_prime hp fun q hq => ⟨hps_p q hq, fun hqp => hnodup.1 (hqp ▸ hq)⟩
    have hlt := box_lt_lprod r (fun q hq => (hps_p q hq).pos)
    have hstep := (lift_hit_and_avoid_card (box r ps) (lprod ps) p hlt hp.one_le hcop (r p)).2
    simp only [box, lprodMinus1]
    rw [hstep, ih hps_p hnodup.2]

/-- Every prime modulus `q ∈ ps` misses `box r ps` completely. -/
lemma box_avoids_prime (r : ℕ → ℤ) {ps : List ℕ} {q : ℕ} (hq : q ∈ ps) :
    ∀ y ∈ box r ps, ¬ (q : ℤ) ∣ (y : ℤ) - r q := by
  induction ps with
  | nil => exact absurd hq List.not_mem_nil
  | cons p ps ih =>
    intro y hy
    simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact hy.2
    · obtain ⟨⟨⟨x, k⟩, ⟨hx, _⟩, rfl⟩, _⟩ := hy
      intro hdvd
      have hqL : (q : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_lprod_of_mem hqps)) _
      have hqx : (q : ℤ) ∣ (x : ℤ) - r q := by
        have hsub := dvd_sub hdvd hqL
        have heq : ((x + lprod ps * k : ℕ) : ℤ) - r q - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - r q := by
          push_cast; ring
        rwa [heq] at hsub
      exact ih hqps x hx hqx

/-- Every pair `(d, b) ∈ ntPairs ps` hits at most `b` elements of `box r ps`. -/
lemma box_hit_le_ntPairs (r : ℕ → ℤ) {ps : List ℕ} (hp_prime : ∀ q ∈ ps, q.Prime)
    (hnodup : ps.Nodup) :
    ∀ db ∈ ntPairs ps, ∀ c : ℤ,
      ((box r ps).filter (fun y : ℕ => (db.1 : ℤ) ∣ (y : ℤ) - c)).card ≤ db.2 := by
  induction ps with
  | nil => simp [ntPairs]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    have hp : p.Prime := hp_prime p List.mem_cons_self
    have hps_p : ∀ q ∈ ps, q.Prime := fun q hq => hp_prime q (List.mem_cons_of_mem p hq)
    have hcop : Nat.Coprime (lprod ps) p :=
      coprime_lprod_of_prime hp fun q hq => ⟨hps_p q hq, fun hqp => hnodup.1 (hqp ▸ hq)⟩
    have hlt := box_lt_lprod r (fun q hq => (hps_p q hq).pos)
    have ih' := ih hps_p hnodup.2
    intro db hdb c
    simp only [ntPairs, List.mem_append, List.mem_cons, List.mem_map] at hdb
    rcases hdb with ⟨⟨d, b⟩, hdb', rfl⟩ | rfl | ⟨⟨d, b⟩, hdb', rfl⟩
    · -- Case 1: `(d, b * (p - 1))` with `d ∣ lprod ps`
      let W := (box r ps).filter (fun x : ℕ => (d : ℤ) ∣ (x : ℤ) - c)
      have hW_lt : ∀ x ∈ W, x < lprod ps := fun x hx => hlt x (Finset.mem_filter.mp hx).1
      have hdL : d ∣ lprod ps := fst_dvd_lprod_ntPairs (d, b) hdb'
      have hsub : (box r (p :: ps)).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ) - c) ⊆
          ((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - r p) := by
        intro y hy
        simp only [box, W, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range] at hy ⊢
        obtain ⟨⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, hnotp⟩, hdy⟩ := hy
        have hdLk : (d : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdL) _
        have hdx : (d : ℤ) ∣ (x : ℤ) - c := by
          have hsub' := dvd_sub hdy hdLk
          have heq : ((x + lprod ps * k : ℕ) : ℤ) - c - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - c := by
            push_cast; ring
          rwa [heq] at hsub'
        exact ⟨⟨⟨x, k⟩, ⟨⟨hx, hdx⟩, hkp⟩, rfl⟩, hnotp⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = W.card * (p - 1) :=
          (lift_hit_and_avoid_card W (lprod ps) p hW_lt hp.one_le hcop (r p)).2
        _ ≤ b * (p - 1) := Nat.mul_le_mul_right (p - 1) (ih' (d, b) hdb' c)
    · -- Case 2: `(p, lprodMinus1 ps)`
      have hsub : (box r (p :: ps)).filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) ⊆
          ((box r ps ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) := by
        intro y hy
        simp only [box, Finset.mem_filter] at hy ⊢
        exact ⟨hy.1.1, hy.2⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = (box r ps).card :=
          (lift_hit_and_avoid_card (box r ps) (lprod ps) p hlt hp.one_le hcop c).1
        _ = lprodMinus1 ps := box_card r hps_p hnodup.2
    · -- Case 3: `(d * p, b)`
      let W := (box r ps).filter (fun x : ℕ => (d : ℤ) ∣ (x : ℤ) - c)
      have hW_lt : ∀ x ∈ W, x < lprod ps := fun x hx => hlt x (Finset.mem_filter.mp hx).1
      have hdL : d ∣ lprod ps := fst_dvd_lprod_ntPairs (d, b) hdb'
      have hsub : (box r (p :: ps)).filter (fun y : ℕ => ((d * p : ℕ) : ℤ) ∣ (y : ℤ) - c) ⊆
          ((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) := by
        intro y hy
        simp only [box, W, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range] at hy ⊢
        obtain ⟨⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, _⟩, hdpy⟩ := hy
        have hdy : (d : ℤ) ∣ ((x + lprod ps * k : ℕ) : ℤ) - c :=
          dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hdpy
        have hpy : (p : ℤ) ∣ ((x + lprod ps * k : ℕ) : ℤ) - c :=
          dvd_trans ⟨(d : ℤ), by push_cast; ring⟩ hdpy
        have hdLk : (d : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdL) _
        have hdx : (d : ℤ) ∣ (x : ℤ) - c := by
          have hsub' := dvd_sub hdy hdLk
          have heq : ((x + lprod ps * k : ℕ) : ℤ) - c - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - c := by
            push_cast; ring
          rwa [heq] at hsub'
        exact ⟨⟨⟨x, k⟩, ⟨⟨hx, hdx⟩, hkp⟩, rfl⟩, hpy⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => ((d * p : ℕ) : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = W.card :=
          (lift_hit_and_avoid_card W (lprod ps) p hW_lt hp.one_le hcop c).1
        _ ≤ b := ih' (d, b) hdb' c

lemma compPairs_subset_ntPairs {ps : List ℕ} : ∀ db ∈ compPairs ps, db ∈ ntPairs ps := by
  induction ps with
  | nil => simp [compPairs]
  | cons p ps ih =>
    intro db hdb
    simp only [compPairs, ntPairs, List.mem_append, List.mem_cons, List.mem_map] at hdb ⊢
    rcases hdb with ⟨db', hdb', rfl⟩ | ⟨db', hdb', rfl⟩
    · exact Or.inl ⟨db', ih db' hdb', rfl⟩
    · exact Or.inr (Or.inr ⟨db', hdb', rfl⟩)

/-- Every nonempty subset product over `ps` is either a singleton prime in `ps` or in `compPairs ps`. -/
lemma prod_mem_primes_or_compPairs {ps : List ℕ} (hnodup : ps.Nodup) {S : Finset ℕ}
    (hS : S.Nonempty) (hsub : ∀ q ∈ S, q ∈ ps) :
    (∏ q ∈ S, q) ∈ ps ∨ ∃ b, (∏ q ∈ S, q, b) ∈ compPairs ps := by
  have helper : ∀ {ps : List ℕ}, ps.Nodup → ∀ {S : Finset ℕ}, S.Nonempty → (∀ q ∈ S, q ∈ ps) →
      (∃ b, (∏ q ∈ S, q, b) ∈ ntPairs ps) ∧
      ((∏ q ∈ S, q) ∈ ps ∨ ∃ b, (∏ q ∈ S, q, b) ∈ compPairs ps) := by
    intro ps hnd S hSne hSsub
    induction ps generalizing S with
    | nil =>
      obtain ⟨q, hq⟩ := hSne
      exact absurd (hSsub q hq) List.not_mem_nil
    | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      by_cases hpS : p ∈ S
      · have hsub' : ∀ q ∈ S.erase p, q ∈ ps := by
          intro q hq
          rcases List.mem_cons.mp (hSsub q (Finset.mem_of_mem_erase hq)) with rfl | hqps
          · exact absurd rfl (Finset.ne_of_mem_erase hq)
          · exact hqps
        have hprod : ∏ q ∈ S, q = (∏ q ∈ S.erase p, q) * p := by
          rw [mul_comm, ← Finset.mul_prod_erase S (fun x => x) hpS]
        rcases (S.erase p).eq_empty_or_nonempty with hemp | hne
        · have hp1 : ∏ q ∈ S, q = p := by rw [hprod, hemp]; simp
          rw [hp1]
          refine ⟨⟨lprodMinus1 ps, ?_⟩, Or.inl List.mem_cons_self⟩
          simp [ntPairs]
        · obtain ⟨⟨b, hb_nt⟩, _⟩ := ih hnd.2 hne hsub'
          rw [hprod]
          refine ⟨⟨b, ?_⟩, Or.inr ⟨b, ?_⟩⟩
          · simp only [ntPairs, List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr ⟨(_, b), hb_nt, rfl⟩)
          · simp only [compPairs, List.mem_append, List.mem_map]
            exact Or.inr ⟨(_, b), hb_nt, rfl⟩
      · have hsub' : ∀ q ∈ S, q ∈ ps := by
          intro q hq
          rcases List.mem_cons.mp (hSsub q hq) with rfl | hqps
          · exact absurd hq hpS
          · exact hqps
        obtain ⟨⟨b, hb_nt⟩, hdisj⟩ := ih hnd.2 hSne hsub'
        refine ⟨⟨b * (p - 1), ?_⟩, ?_⟩
        · simp only [ntPairs, List.mem_append, List.mem_map]
          exact Or.inl ⟨(_, b), hb_nt, rfl⟩
        · rcases hdisj with hmem_ps | ⟨b', hb_comp⟩
          · exact Or.inl (List.mem_cons_of_mem p hmem_ps)
          · refine Or.inr ⟨b' * (p - 1), ?_⟩
            simp only [compPairs, List.mem_append, List.mem_map]
            exact Or.inl ⟨(_, b'), hb_comp, rfl⟩
  exact (helper hnodup hS hsub).2

/-- Closed rational recurrences for `((ntPairs ps).map Prod.snd).sum / lprodMinus1 ps` and `compPairs`. -/
def sRat : List ℕ → ℚ
  | [] => 0
  | p :: ps => sRat ps + (1 + sRat ps) / ((p : ℚ) - 1)

def cRat : List ℕ → ℚ
  | [] => 0
  | p :: ps => cRat ps + sRat ps / ((p : ℚ) - 1)

lemma sum_snd_map_mul (l : List (ℕ × ℕ)) (m : ℕ) :
    ((l.map (fun db => (db.1, db.2 * m))).map Prod.snd).sum = (l.map Prod.snd).sum * m := by
  induction l with
  | nil => simp
  | cons db l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

lemma sum_snd_eq_rat {ps : List ℕ} (h : ∀ q ∈ ps, 2 ≤ q) :
    (((ntPairs ps).map Prod.snd).sum : ℚ) / lprodMinus1 ps = sRat ps ∧
    (((compPairs ps).map Prod.snd).sum : ℚ) / lprodMinus1 ps = cRat ps := by
  induction ps with
  | nil => simp [ntPairs, compPairs, lprodMinus1, sRat, cRat]
  | cons p ps ih =>
    have hp : 2 ≤ p := h p List.mem_cons_self
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => h q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_s, ih_c⟩ := ih hps
    have hB_pos : (0 : ℚ) < lprodMinus1 ps := by exact_mod_cast lprodMinus1_pos hps
    have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp
      linarith
    have hp1_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
    have hmap_id : ∀ l : List (ℕ × ℕ), ((l.map (fun db => (db.1 * p, db.2))).map Prod.snd).sum =
        (l.map Prod.snd).sum := by
      intro l; induction l with
      | nil => simp
      | cons db l ihl => simp only [List.map_cons, List.sum_cons, ihl]
    have hnt : ((ntPairs (p :: ps)).map Prod.snd).sum =
        ((ntPairs ps).map Prod.snd).sum * (p - 1) + lprodMinus1 ps + ((ntPairs ps).map Prod.snd).sum := by
      simp only [ntPairs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        sum_snd_map_mul, hmap_id]
      omega
    have hcomp : ((compPairs (p :: ps)).map Prod.snd).sum =
        ((compPairs ps).map Prod.snd).sum * (p - 1) + ((ntPairs ps).map Prod.snd).sum := by
      simp only [compPairs, List.map_append, List.sum_append, sum_snd_map_mul, hmap_id]
    refine ⟨?_, ?_⟩
    · rw [hnt, lprodMinus1, sRat, ← ih_s]
      push_cast [hp1_cast]
      field_simp [hB_pos.ne', hp1_pos.ne']
      ring
    · rw [hcomp, lprodMinus1, cRat, ← ih_c, ← ih_s]
      push_cast [hp1_cast]
      field_simp [hB_pos.ne', hp1_pos.ne']

/-- Pointwise dominance `w_i ≤ p_i` (`2 ≤ w_i`) makes `sRat ps ≤ sRat ws` and `cRat ps ≤ cRat ws`. -/
def Dom : List ℕ → List ℕ → Prop
  | [], [] => True
  | w :: ws, p :: ps => 2 ≤ w ∧ w ≤ p ∧ Dom ws ps
  | _, _ => False

lemma sRat_cRat_mono : ∀ {ws ps : List ℕ}, Dom ws ps →
    0 ≤ sRat ps ∧ sRat ps ≤ sRat ws ∧ cRat ps ≤ cRat ws
  | [], [], _ => by simp [sRat, cRat]
  | [], _ :: _, h => by simp [Dom] at h
  | _ :: _, [], h => by simp [Dom] at h
  | w :: ws, p :: ps, ⟨hw2, hwp, hdom⟩ => by
    obtain ⟨hs0, hs_le, hc_le⟩ := sRat_cRat_mono hdom
    have hw1 : (0 : ℚ) < (w : ℚ) - 1 := by
      have : (2 : ℚ) ≤ w := by exact_mod_cast hw2
      linarith
    have hwp1 : (w : ℚ) - 1 ≤ (p : ℚ) - 1 := by
      have : (w : ℚ) ≤ p := by exact_mod_cast hwp
      linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := lt_of_lt_of_le hw1 hwp1
    simp only [sRat, cRat]
    refine ⟨by positivity, ?_, ?_⟩
    · have h1 : (1 + sRat ps) / ((p : ℚ) - 1) ≤ (1 + sRat ws) / ((w : ℚ) - 1) :=
        calc (1 + sRat ps) / ((p : ℚ) - 1)
            ≤ (1 + sRat ws) / ((p : ℚ) - 1) := div_le_div_of_nonneg_right (by linarith) hp1.le
          _ ≤ (1 + sRat ws) / ((w : ℚ) - 1) := div_le_div_of_nonneg_left (by linarith) hw1 hwp1
      linarith
    · have h2 : sRat ps / ((p : ℚ) - 1) ≤ sRat ws / ((w : ℚ) - 1) :=
        calc sRat ps / ((p : ℚ) - 1)
            ≤ sRat ws / ((p : ℚ) - 1) := div_le_div_of_nonneg_right hs_le hp1.le
          _ ≤ sRat ws / ((w : ℚ) - 1) := div_le_div_of_nonneg_left (le_trans hs0 hs_le) hw1 hwp1
      linarith

lemma card_le_of_subset_list {α β : Type*} [DecidableEq α]
    (A : Finset α) (ds : List β) (F : β → Finset α)
    (h : ∀ a ∈ A, ∃ d ∈ ds, a ∈ F d) :
    A.card ≤ (ds.map (fun d => (F d).card)).sum := by
  have gen : ∀ (B : Finset α) (ds : List β), (∀ a ∈ A, a ∈ B ∨ ∃ d ∈ ds, a ∈ F d) →
      A.card ≤ B.card + (ds.map (fun d => (F d).card)).sum := by
    intro B ds
    induction ds generalizing B with
    | nil =>
      intro h0
      simp only [List.not_mem_nil, false_and, exists_false, or_false] at h0
      simpa using Finset.card_le_card h0
    | cons d ds ih =>
      intro h0
      have h' : ∀ a ∈ A, a ∈ B ∪ F d ∨ ∃ d' ∈ ds, a ∈ F d' := by
        intro a ha
        rcases h0 a ha with haB | ⟨d', hd', haF⟩
        · exact Or.inl (Finset.mem_union_left _ haB)
        · rcases List.mem_cons.mp hd' with rfl | hd's
          · exact Or.inl (Finset.mem_union_right _ haF)
          · exact Or.inr ⟨d', hd's, haF⟩
      have step := ih (B ∪ F d) h'
      have hu := Finset.card_union_le B (F d)
      simp only [List.map_cons, List.sum_cons]
      omega
  simpa using gen ∅ ds (fun a ha => Or.inr (h a ha))

/-- Extract strictly increasing elements from any `Finset ℕ` by iterated `min'`. -/
lemma finset_sorted_list (n : ℕ) :
    ∀ (S : Finset ℕ), S.card = n →
      ∃ l : List ℕ, l.length = n ∧ l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  induction n with
  | zero =>
    intro S hS
    refine ⟨[], rfl, List.Pairwise.nil, ?_⟩
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hcard' : (S.erase a).card = n := by
      rw [Finset.card_erase_of_mem ha, hS]; omega
    obtain ⟨l, hlen, hpw, hmem⟩ := ih (S.erase a) hcard'
    refine ⟨a :: l, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
    · intro b hb
      have hbS : b ∈ S.erase a := (hmem b).mp hb
      exact lt_of_le_of_ne (S.min'_le b (Finset.mem_of_mem_erase hbS))
        (Finset.ne_of_mem_erase hbS).symm
    · intro x
      simp only [List.mem_cons, hmem, Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]

/-- Core integer-tuple exclusion: no distinct odd squarefree moduli `> 1` on `≤ 10` primes cover `ℤ`. -/
theorem no_odd_squarefree_tuple_ten_primes :
    ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ) (P : Finset ℕ),
      P.card ≤ 10 ∧
      (∀ i, Odd (n i) ∧ 1 < n i ∧ Squarefree (n i) ∧ (n i).primeFactors ⊆ P) ∧
      Function.Injective n ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  classical
  rintro ⟨k, a, n, P, hPcard, hn_spec, hn_inj, hcov⟩
  let Q₀ : Finset ℕ := P.filter (fun p => p.Prime ∧ 3 ≤ p)
  have hQ₀_card : Q₀.card ≤ 10 := le_trans (Finset.card_filter_le _ _) hPcard
  let pool : Finset ℕ :=
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
  have hpool_prime : ∀ p ∈ pool, p.Prime ∧ 3 ≤ p := by decide
  have hpool_card : pool.card = 20 := by decide
  have hsdiff_card : 10 - Q₀.card ≤ (pool \ Q₀).card := by
    have := Finset.card_sdiff_add_card_inter pool Q₀
    have hinter : (pool ∩ Q₀).card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hsdiff_card
  let Q : Finset ℕ := Q₀ ∪ R
  have hdisj : Disjoint Q₀ R :=
    Finset.disjoint_left.mpr fun x hx₀ hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hx₀
  have hQ_card : Q.card = 10 := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  have hQ_prime : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp₀ | hpR
    · exact (Finset.mem_filter.mp hp₀).2
    · exact hpool_prime p (Finset.mem_sdiff.mp (hRsub hpR)).1
  obtain ⟨sorted, hlen, hsorted, hmem_sorted⟩ := finset_sorted_list 10 Q hQ_card
  have hpw_orig : sorted.Pairwise (· < ·) := hsorted
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, hlist⟩ :
      ∃ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀,
        sorted = [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀] := by
    rcases sorted with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨p₄, _ | ⟨p₅, _ |
      ⟨p₆, _ | ⟨p₇, _ | ⟨p₈, _ | ⟨p₉, _ | ⟨p₁₀, tl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, by simp [hlen]⟩
  rw [hlist] at hsorted
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hsorted
  have hp_mem : ∀ p ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀], p.Prime ∧ 3 ≤ p :=
    fun p hp => hQ_prime p ((hmem_sorted p).mp (hlist ▸ hp))
  have odd_of_mem : ∀ p ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀], p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hp3⟩ := hp_mem p hp
    exact Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have ho1 := odd_of_mem p₁ (by simp); have ho2 := odd_of_mem p₂ (by simp)
  have ho3 := odd_of_mem p₃ (by simp); have ho4 := odd_of_mem p₄ (by simp)
  have ho5 := odd_of_mem p₅ (by simp); have ho6 := odd_of_mem p₆ (by simp)
  have ho7 := odd_of_mem p₇ (by simp); have ho8 := odd_of_mem p₈ (by simp)
  have ho9 := odd_of_mem p₉ (by simp); have ho10 := odd_of_mem p₁₀ (by simp)
  have h1_ge : 3 ≤ p₁ := (hp_mem p₁ (by simp)).2
  have h2_ge : 5 ≤ p₂ := by have := hsorted.1.1; omega
  have h3_ge : 7 ≤ p₃ := by have := hsorted.2.1.1; omega
  have hnot9 : p₄ ≠ 9 := by rintro rfl; exact absurd (hp_mem 9 (by simp)).1 (by decide)
  have h4_ge : 11 ≤ p₄ := by have := hsorted.2.2.1.1; omega
  have h5_ge : 13 ≤ p₅ := by have := hsorted.2.2.2.1.1; omega
  have hnot15 : p₆ ≠ 15 := by rintro rfl; exact absurd (hp_mem 15 (by simp)).1 (by decide)
  have h6_ge : 17 ≤ p₆ := by have := hsorted.2.2.2.2.1.1; omega
  have h7_ge : 19 ≤ p₇ := by have := hsorted.2.2.2.2.2.1.1; omega
  have hnot21 : p₈ ≠ 21 := by rintro rfl; exact absurd (hp_mem 21 (by simp)).1 (by decide)
  have h8_ge : 23 ≤ p₈ := by have := hsorted.2.2.2.2.2.2.1.1; omega
  have hnot25 : p₉ ≠ 25 := by rintro rfl; exact absurd (hp_mem 25 (by simp)).1 (by decide)
  have hnot27 : p₉ ≠ 27 := by rintro rfl; exact absurd (hp_mem 27 (by simp)).1 (by decide)
  have h9_ge : 29 ≤ p₉ := by have := hsorted.2.2.2.2.2.2.2.1.1; omega
  have h10_ge : 31 ≤ p₁₀ := by have := hsorted.2.2.2.2.2.2.2.2; omega

  let ps := [p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
  let ws := [31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
  have hps_rev : ps = [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀].reverse := rfl
  have hps_nodup : ps.Nodup := by
    rw [hps_rev, List.nodup_reverse, ← hlist]
    exact hpw_orig.imp ne_of_lt
  have hps_prime : ∀ q ∈ ps, q.Prime := by
    intro q hq
    rw [hps_rev, List.mem_reverse] at hq
    exact (hp_mem q hq).1
  have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => (hps_prime q hq).two_le
  have hdom : Dom ws ps :=
    ⟨by decide, h10_ge, by decide, h9_ge, by decide, h8_ge, by decide, h7_ge, by decide, h6_ge,
     by decide, h5_ge, by decide, h4_ge, by decide, h3_ge, by decide, h2_ge, by decide, h1_ge,
     trivial⟩
  let r : ℕ → ℤ := fun d => if h : ∃ i, n i = d then a (Classical.choose h) else 0
  -- Every `x ∈ box r ps` is covered by some `(d, b) ∈ compPairs ps`
  let F : ℕ × ℕ → Finset ℕ := fun db => (box r ps).filter (fun y : ℕ => (db.1 : ℤ) ∣ (y : ℤ) - r db.1)
  have hbox_cov : ∀ x ∈ box r ps, ∃ db ∈ compPairs ps, x ∈ F db := by
    intro x hx
    obtain ⟨i, hmod⟩ := hcov (x : ℤ)
    have hdvd : ((n i) : ℤ) ∣ (x : ℤ) - a i := by
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨t, ht⟩ := hmod
      exact ⟨-t, by linarith⟩
    have hr_eq : r (n i) = a i := by
      have hex : ∃ j, n j = n i := ⟨i, rfl⟩
      simp only [r, dif_pos hex]
      rw [hn_inj (Classical.choose_spec hex)]
    have hdvd_r : ((n i) : ℤ) ∣ (x : ℤ) - r (n i) := hr_eq ▸ hdvd
    have hpf_ne : (n i).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hn_spec i).2.1
    have hpf_sub : ∀ q ∈ (n i).primeFactors, q ∈ ps := by
      intro q hq
      have hqP : q ∈ P := (hn_spec i).2.2.2 hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqdvd : q ∣ n i := Nat.dvd_of_mem_primeFactors hq
      have hqne2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨m₀, hm₀⟩ := (hn_spec i).1
        obtain ⟨m₁, hm₁⟩ := hqdvd
        omega
      have hqQ₀ : q ∈ Q₀ := Finset.mem_filter.mpr ⟨hqP, hqprime, by have := hqprime.two_le; omega⟩
      have hqQ : q ∈ Q := Finset.mem_union_left R hqQ₀
      have hqsorted : q ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀] :=
        hlist ▸ (hmem_sorted q).mpr hqQ
      rwa [hps_rev, List.mem_reverse]
    have hprod_eq : ∏ q ∈ (n i).primeFactors, q = n i :=
      Nat.prod_primeFactors_of_squarefree (hn_spec i).2.2.1
    rcases prod_mem_primes_or_compPairs hps_nodup hpf_ne hpf_sub with hmem_ps | ⟨b, hb_comp⟩
    · rw [hprod_eq] at hmem_ps
      exact absurd hdvd_r (box_avoids_prime r hmem_ps x hx)
    · rw [hprod_eq] at hb_comp
      exact ⟨(n i, b), hb_comp, Finset.mem_filter.mpr ⟨hx, hdvd_r⟩⟩
  have hunion := card_le_of_subset_list (box r ps) (compPairs ps) F hbox_cov
  have hF_le : ((compPairs ps).map (fun db => (F db).card)).sum ≤
      ((compPairs ps).map Prod.snd).sum := by
    have hall : ∀ db ∈ compPairs ps, (F db).card ≤ db.2 := fun db hdb =>
      box_hit_le_ntPairs r hps_prime hps_nodup db (compPairs_subset_ntPairs db hdb) (r db.1)
    suffices ∀ l : List (ℕ × ℕ), (∀ db ∈ l, (F db).card ≤ db.2) →
        (l.map (fun db => (F db).card)).sum ≤ (l.map Prod.snd).sum from this (compPairs ps) hall
    intro l hl
    induction l with
    | nil => simp
    | cons db ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hl db List.mem_cons_self
      have h2 := ih fun x hx => hl x (List.mem_cons_of_mem db hx)
      omega
  have hcard_le : lprodMinus1 ps ≤ ((compPairs ps).map Prod.snd).sum := by
    rw [← box_card r hps_prime hps_nodup]
    omega
  have hB_pos : (0 : ℚ) < lprodMinus1 ps := by exact_mod_cast lprodMinus1_pos hps_ge2
  have h1_le_c : (1 : ℚ) ≤ cRat ps := by
    rw [← (sum_snd_eq_rat hps_ge2).2, one_le_div hB_pos]
    exact_mod_cast hcard_le
  have hc_le_ws : cRat ps ≤ cRat ws := (sRat_cRat_mono hdom).2.2
  have hc_ws_lt : cRat ws < 1 := by
    dsimp only [ws, cRat, sRat]
    norm_num
  linarith

end Gemini1OpgOddCoveringR1H1

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R1.H1 :=
  Gemini1OpgOddCoveringR1H1.no_odd_squarefree_tuple_ten_primes
