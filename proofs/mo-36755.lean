import OMAStatements.S_mo_36755
import Mathlib

/-
Proof of `OMA.S_mo_36755.main` (MathOverflow 36755, alternating bilinear forms over `Z/p^k`).

Write `R = ZMod (p ^ k)`. Every element of `R` is a unit times a power `p ^ r` with `r ≤ k`
(`exists_unit_mul_pow`), and `p ^ r = 0` in `R` exactly when `k ≤ r`.

Existence (`exists_shape`), by strong induction on the number `n` of generators `g i` of a
submodule `N`:
* if all pairings `b (g i) (g j)` vanish, every generator is degenerate on `N` and we are done;
* otherwise choose a pair `(a1, c1)` whose pairing `b (g a1) (g c1) = u0 * p ^ r0` has the least
  exponent `r0 < k`; put `ga = g a1` and `gb = u0⁻¹ • g c1`, so that `b ga gb = p ^ r0`. Every
  other pairing is a multiple of `p ^ r0`, so each remaining generator `g i` can be corrected by
  multiples of `ga` and `gb` to a vector `g' i` orthogonal to both `ga` and `gb`. The `n - 2`
  vectors `g' i` span a submodule `N'` orthogonal to `ga, gb`, with `N = R ga + R gb + N'`.
  The induction hypothesis applied to the `g' i` gives degenerate vectors and pairs for `N'`;
  adding the pair `(ga, gb)` gives the family for `N`. The family has exactly `n` vectors.
For `N = M` this is the generating family of the statement. If `M` is free we start from a basis
with `n = finrank` elements; the resulting family spans `M` and has `finrank` elements, hence it
is linearly independent (`linearIndependent_of_top_le_span_of_card_eq_finrank`).

Invariance (`sum_invariant`), by counting. `M` is finite. For `i ≤ k` let `Rad i` be the set of
`m` with `b m y` divisible by `p ^ i` for all `y`; it depends only on `b`. Given a generating
family, the linear combination map `Ψ : R^(s + 2t) → M` is onto, so the preimage of `Rad i` has
`|Rad i| * |ker Ψ|` elements (`card_preimage`). The pairing formulas (`pair_d`, `pair_e`,
`pair_f`) show that this preimage is a box: the coordinate `x` along `e j` or `f j` must
satisfy `p ^ i ∣ x * p ^ (r j)`, and the coordinates along the `d i` are free (`mem_rad_iff`).
The number of `x` in `R` with `p ^ i ∣ x * p ^ ρ` is `p ^ (k - (i - ρ))` (`card_filter_dvd`).
Comparing with the case `i = 0`, where `Rad 0 = M`, gives
`|M| = |Rad i| * p ^ (2 * ∑ j, (i - r j))` (`index_formula`), with truncated subtraction. Hence
`∑ j, (i - r j)` is the same for any two generating families, for every `i ≤ k`. Finally the
number of `j` with `r j = m` is recovered from these sums by second differences
(`card_eq_zero_G`, `card_eq_succ_G`), and it is zero on both sides when `m ≥ k`.
-/

universe u

namespace MO36755

open Finset OMA.S_mo_36755

/- Counting lemmas about the exponents -/

lemma card_eq_zero_G {t : ℕ} (r : Fin t → ℕ) :
    (univ.filter fun j : Fin t => r j = 0).card = ∑ j, (1 - r j) := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

lemma card_eq_succ_G {t : ℕ} (r : Fin t → ℕ) (m : ℕ) :
    ∑ j, (m + 2 - r j) + ∑ j, (m - r j)
      = 2 * ∑ j, (m + 1 - r j) + (univ.filter fun j : Fin t => r j = m + 1).card := by
  rw [card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

/- Arithmetic of `ZMod (p ^ k)` -/

variable {p k : ℕ}

lemma pcast_pow_eq_zero_iff (hp : p.Prime) (r : ℕ) :
    (p : ZMod (p ^ k)) ^ r = 0 ↔ k ≤ r := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow_iff_le_right hp.one_lt

lemma exists_unit_mul_pow (hp : p.Prime) (x : ZMod (p ^ k)) :
    ∃ (u : (ZMod (p ^ k))ˣ) (r : ℕ), r ≤ k ∧ x = (u : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ r := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  by_cases hx : x = 0
  · refine ⟨1, k, le_rfl, ?_⟩
    rw [hx, (pcast_pow_eq_zero_iff hp k).2 le_rfl, mul_zero]
  · have hv : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).1 h)
    obtain ⟨r, m, hm, hvm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv p hp.ne_one
    have hcop : Nat.Coprime m (p ^ k) :=
      Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
    refine ⟨ZMod.unitOfCoprime m hcop, r, ?_, ?_⟩
    · have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
      have h1 : p ^ r ≤ x.val := by rw [hvm]; exact Nat.le_mul_of_pos_right _ hm0
      have h2 : x.val < p ^ k := ZMod.val_lt x
      exact le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt h1 h2))
    · rw [ZMod.coe_unitOfCoprime]
      conv_lhs => rw [← ZMod.natCast_zmod_val x, hvm]
      push_cast
      ring

lemma natCast_dvd_natCast_iff {N d a : ℕ} (hd : d ∣ N) [NeZero N] :
    ((d : ZMod N) ∣ (a : ZMod N)) ↔ d ∣ a := by
  constructor
  · rintro ⟨c, hc⟩
    have h : (a : ZMod N) = ((d * c.val : ℕ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hc
    rw [ZMod.natCast_eq_natCast_iff] at h
    exact (h.dvd_iff hd).2 (dvd_mul_right d _)
  · rintro ⟨c, rfl⟩
    exact ⟨(c : ZMod N), by push_cast; rfl⟩

lemma dvd_mul_pow_iff (hp : p.Prime) {i : ℕ} (hi : i ≤ k) (ρ : ℕ) (x : ZMod (p ^ k)) :
    ((p : ZMod (p ^ k)) ^ i ∣ x * (p : ZMod (p ^ k)) ^ ρ) ↔ p ^ (i - ρ) ∣ x.val := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1 : ((p : ZMod (p ^ k)) ^ i ∣ x * (p : ZMod (p ^ k)) ^ ρ) ↔ p ^ i ∣ x.val * p ^ ρ := by
    rw [← natCast_dvd_natCast_iff (N := p ^ k) (pow_dvd_pow p hi)]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h1]
  rcases le_total ρ i with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm (p ^ ρ) (p ^ n)]
    exact Nat.mul_dvd_mul_iff_right (pow_pos hp.pos ρ)
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => Dvd.dvd.mul_left (pow_dvd_pow p h) _⟩

open Classical in
lemma card_filter_dvd (hp : p.Prime) [NeZero (p ^ k)] {i : ℕ} (hi : i ≤ k) (ρ : ℕ) :
    (univ.filter fun x : ZMod (p ^ k) =>
        (p : ZMod (p ^ k)) ^ i ∣ x * (p : ZMod (p ^ k)) ^ ρ).card = p ^ (k - (i - ρ)) := by
  have hn : i - ρ ≤ k := le_trans (Nat.sub_le _ _) hi
  have hfilter : (univ.filter fun x : ZMod (p ^ k) =>
        (p : ZMod (p ^ k)) ^ i ∣ x * (p : ZMod (p ^ k)) ^ ρ)
      = univ.filter fun x : ZMod (p ^ k) => p ^ (i - ρ) ∣ x.val := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact dvd_mul_pow_iff hp hi ρ x
  rw [hfilter]
  generalize i - ρ = n at hn ⊢
  have hpk : p ^ n * p ^ (k - n) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hn]
  have hval : ∀ y, y < p ^ (k - n) → ((p ^ n * y : ℕ) : ZMod (p ^ k)).val = p ^ n * y := by
    intro y hy
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    calc p ^ n * y < p ^ n * p ^ (k - n) := (Nat.mul_lt_mul_left (pow_pos hp.pos n)).2 hy
      _ = p ^ k := hpk
  rw [← card_range (p ^ (k - n))]
  symm
  refine card_nbij' (fun y => ((p ^ n * y : ℕ) : ZMod (p ^ k))) (fun x => x.val / p ^ n)
    ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_range, mem_filter, mem_univ, true_and] at hy ⊢
    rw [hval y hy]
    exact dvd_mul_right _ _
  · intro x hx
    simp only [mem_coe, mem_range, mem_filter, mem_univ, true_and] at hx ⊢
    apply Nat.div_lt_of_lt_mul
    rw [hpk]
    exact ZMod.val_lt x
  · intro y hy
    simp only [mem_coe, mem_range] at hy
    show ((p ^ n * y : ℕ) : ZMod (p ^ k)).val / p ^ n = y
    rw [hval y hy, Nat.mul_div_cancel_left _ (pow_pos hp.pos n)]
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    show ((p ^ n * (x.val / p ^ n) : ℕ) : ZMod (p ^ k)) = x
    rw [Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]

/- Fibres of a surjective linear map -/

open Classical in
lemma card_preimage {R A B : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [Module R A]
    [Module R B] [Fintype A] (φ : A →ₗ[R] B) (hφ : Function.Surjective φ) (S : Finset B) :
    (univ.filter fun a => φ a ∈ S).card = S.card * (univ.filter fun a => φ a = 0).card := by
  rw [card_eq_sum_card_fiberwise (f := φ) (s := univ.filter fun a => φ a ∈ S) (t := S)
    (fun a ha => by simpa using ha), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨a0, rfl⟩ := hφ m
  refine card_nbij' (fun a => a - a0) (fun a => a + a0) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    rw [map_sub, ha.2, sub_self]
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    rw [map_add, ha, zero_add]
    exact ⟨hm, rfl⟩
  · intro a _
    simp
  · intro a _
    simp

/- The invariance of the exponents -/

section invariance

variable {M : Type u} [AddCommGroup M] [Module (ZMod (p ^ k)) M]

lemma pairing_formula (b : LinearMap.BilinForm (ZMod (p ^ k)) M) {s t : ℕ}
    (d : Fin s → M) (e f : Fin t → M) (x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k)) (y : M) :
    b (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x) y =
      ∑ i, x (Sum.inl i) * b (d i) y + (∑ j, x (Sum.inr (Sum.inl j)) * b (e j) y
        + ∑ j, x (Sum.inr (Sum.inr j)) * b (f j) y) := by
  rw [Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

variable {b : LinearMap.BilinForm (ZMod (p ^ k)) M} {s t : ℕ}
  {d : Fin s → M} {e f : Fin t → M} {r : Fin t → ℕ}

lemma pair_d (hb : b.IsAlt) (h : IsSympGen p k b d e f r)
    (x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k)) (i' : Fin s) :
    b (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x) (d i') = 0 := by
  obtain ⟨-, hd, -, -, -⟩ := h
  have hskew : ∀ y : M, b y (d i') = 0 := fun y => by
    have h1 := hb.neg_eq (d i') y
    rw [hd, neg_zero] at h1
    exact h1.symm
  rw [pairing_formula]
  simp [hskew]

lemma pair_e (h : IsSympGen p k b d e f r)
    (x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k)) (l : Fin t) :
    b (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x) (e l)
      = -(x (Sum.inr (Sum.inr l)) * (p : ZMod (p ^ k)) ^ r l) := by
  obtain ⟨-, hd, -, hpair, hcross⟩ := h
  rw [pairing_formula]
  have h1 : ∑ i, x (Sum.inl i) * b (d i) (e l) = 0 :=
    sum_eq_zero fun i _ => by rw [hd, mul_zero]
  have h2 : ∑ j, x (Sum.inr (Sum.inl j)) * b (e j) (e l) = 0 :=
    sum_eq_zero fun j _ => by
      by_cases hjl : j = l
      · rw [hjl, (hpair l).1, mul_zero]
      · rw [(hcross j l hjl).1, mul_zero]
  have h3 : ∑ j, x (Sum.inr (Sum.inr j)) * b (f j) (e l)
      = x (Sum.inr (Sum.inr l)) * b (f l) (e l) :=
    sum_eq_single l (fun j _ hjl => by rw [(hcross j l hjl).2.2.1, mul_zero])
      (fun hl => absurd (mem_univ l) hl)
  rw [h1, h2, h3, (hpair l).2.2.1]
  ring

lemma pair_f (h : IsSympGen p k b d e f r)
    (x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k)) (l : Fin t) :
    b (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x) (f l)
      = x (Sum.inr (Sum.inl l)) * (p : ZMod (p ^ k)) ^ r l := by
  obtain ⟨-, hd, -, hpair, hcross⟩ := h
  rw [pairing_formula]
  have h1 : ∑ i, x (Sum.inl i) * b (d i) (f l) = 0 :=
    sum_eq_zero fun i _ => by rw [hd, mul_zero]
  have h2 : ∑ j, x (Sum.inr (Sum.inr j)) * b (f j) (f l) = 0 :=
    sum_eq_zero fun j _ => by
      by_cases hjl : j = l
      · rw [hjl, (hpair l).2.2.2, mul_zero]
      · rw [(hcross j l hjl).2.2.2, mul_zero]
  have h3 : ∑ j, x (Sum.inr (Sum.inl j)) * b (e j) (f l)
      = x (Sum.inr (Sum.inl l)) * b (e l) (f l) :=
    sum_eq_single l (fun j _ hjl => by rw [(hcross j l hjl).2.1, mul_zero])
      (fun hl => absurd (mem_univ l) hl)
  rw [h1, h2, h3, (hpair l).2.1]
  ring

lemma surj_of_isSympGen (h : IsSympGen p k b d e f r) :
    Function.Surjective (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f))) := by
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, Set.Sum.elim_range,
    Set.Sum.elim_range, ← Set.union_assoc]
  exact h.1

lemma mem_rad_iff (hp : p.Prime) (hb : b.IsAlt) (h : IsSympGen p k b d e f r) (i : ℕ)
    (x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k)) :
    (∀ y, (p : ZMod (p ^ k)) ^ i ∣
        b (Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x) y) ↔
      ∀ a, (p : ZMod (p ^ k)) ^ i ∣
        x a * (p : ZMod (p ^ k)) ^ (Sum.elim (fun _ => k) (Sum.elim r r) a) := by
  constructor
  · intro H a
    rcases a with i' | j | j
    · simp only [Sum.elim_inl]
      rw [(pcast_pow_eq_zero_iff hp k).2 le_rfl, mul_zero]
      exact dvd_zero _
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have := H (f j)
      rwa [pair_f h] at this
    · simp only [Sum.elim_inr]
      have := H (e j)
      rw [pair_e h] at this
      exact (dvd_neg).1 this
  · intro H y
    obtain ⟨x', rfl⟩ := surj_of_isSympGen h y
    rw [Fintype.linearCombination_apply (v := Sum.elim d (Sum.elim e f)) (f := x'), map_sum]
    refine dvd_sum fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    apply Dvd.dvd.mul_left
    rcases a with i' | j | j
    · simp only [Sum.elim_inl]
      rw [pair_d hb h]
      exact dvd_zero _
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [pair_e h]
      exact (dvd_neg).2 (H (Sum.inr (Sum.inr j)))
    · simp only [Sum.elim_inr]
      rw [pair_f h]
      exact H (Sum.inr (Sum.inl j))

open Classical in
lemma index_formula (hp : p.Prime) [NeZero (p ^ k)] [Fintype M] (hb : b.IsAlt)
    (h : IsSympGen p k b d e f r) {i : ℕ} (hi : i ≤ k) :
    Fintype.card M = (univ.filter fun m : M => ∀ y, (p : ZMod (p ^ k)) ^ i ∣ b m y).card
      * p ^ (2 * ∑ j, (i - r j)) := by
  have hsurj := surj_of_isSympGen h
  have hκpos : 0 < (univ.filter fun x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k) =>
      Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x = 0).card :=
    card_pos.2 ⟨0, by simp⟩
  have hcount : ∀ i', i' ≤ k →
      (univ.filter fun m : M => ∀ y, (p : ZMod (p ^ k)) ^ i' ∣ b m y).card *
        (univ.filter fun x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k) =>
          Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x = 0).card
      = ∏ a : Fin s ⊕ (Fin t ⊕ Fin t),
          p ^ (k - (i' - Sum.elim (fun _ => k) (Sum.elim r r) a)) := by
    intro i' hi'
    rw [← card_preimage _ hsurj]
    have hset : (univ.filter fun x : Fin s ⊕ (Fin t ⊕ Fin t) → ZMod (p ^ k) =>
          Fintype.linearCombination (ZMod (p ^ k)) (Sum.elim d (Sum.elim e f)) x ∈
            univ.filter fun m : M => ∀ y, (p : ZMod (p ^ k)) ^ i' ∣ b m y)
        = Fintype.piFinset fun a => univ.filter fun z : ZMod (p ^ k) =>
            (p : ZMod (p ^ k)) ^ i' ∣
              z * (p : ZMod (p ^ k)) ^ (Sum.elim (fun _ => k) (Sum.elim r r) a) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact mem_rad_iff hp hb h i' x
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun a _ => card_filter_dvd hp hi' _
  have h0 := hcount 0 (Nat.zero_le k)
  have hi' := hcount i hi
  have huniv : (univ.filter fun m : M => ∀ y, (p : ZMod (p ^ k)) ^ 0 ∣ b m y) = univ := by
    ext m
    simp
  rw [huniv, card_univ] at h0
  have hprod : ∏ a : Fin s ⊕ (Fin t ⊕ Fin t),
        p ^ (k - (0 - Sum.elim (fun _ => k) (Sum.elim r r) a))
      = (∏ a : Fin s ⊕ (Fin t ⊕ Fin t),
          p ^ (k - (i - Sum.elim (fun _ => k) (Sum.elim r r) a))) * p ^ (2 * ∑ j, (i - r j)) := by
    have e1 : ∀ a : Fin s ⊕ (Fin t ⊕ Fin t),
        p ^ (k - (0 - Sum.elim (fun _ => k) (Sum.elim r r) a))
          = p ^ (k - (i - Sum.elim (fun _ => k) (Sum.elim r r) a))
            * p ^ (i - Sum.elim (fun _ => k) (Sum.elim r r) a) := by
      intro a
      rw [← pow_add]
      congr 1
      omega
    rw [prod_congr rfl fun a _ => e1 a, prod_mul_distrib]
    congr 1
    rw [prod_pow_eq_pow_sum]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hz : ∑ _x : Fin s, (i - k) = 0 := by
      rw [Nat.sub_eq_zero_of_le hi]
      simp
    rw [hz]
    ring
  rw [hprod, ← hi'] at h0
  refine Nat.eq_of_mul_eq_mul_right hκpos ?_
  rw [h0]
  ring

lemma sum_invariant (hp : p.Prime) [Finite M] (hb : b.IsAlt)
    (h : IsSympGen p k b d e f r) {s' t' : ℕ} {d' : Fin s' → M} {e' f' : Fin t' → M}
    {r' : Fin t' → ℕ} (h' : IsSympGen p k b d' e' f' r') {i : ℕ} (hi : i ≤ k) :
    ∑ j, (i - r j) = ∑ j, (i - r' j) := by
  classical
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  letI := Fintype.ofFinite M
  have h1 := index_formula hp hb h hi
  have h2 := index_formula hp hb h' hi
  rw [h1] at h2
  have hpos : 0 < (univ.filter fun m : M => ∀ y, (p : ZMod (p ^ k)) ^ i ∣ b m y).card :=
    card_pos.2 ⟨0, by simp⟩
  have h3 := Nat.eq_of_mul_eq_mul_left hpos h2
  have h4 := Nat.pow_right_injective hp.two_le h3
  omega

end invariance

/- Existence -/

section existence

variable {M : Type u} [AddCommGroup M] [Module (ZMod (p ^ k)) M]

/-- The shape of the question's generating family, relative to a submodule `N`. -/
def Shape (p k : ℕ) {M : Type u} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    (b : LinearMap.BilinForm (ZMod (p ^ k)) M) (N : Submodule (ZMod (p ^ k)) M) {s t : ℕ}
    (d : Fin s → M) (e f : Fin t → M) (r : Fin t → ℕ) : Prop :=
  Submodule.span (ZMod (p ^ k)) (Set.range d ∪ Set.range e ∪ Set.range f) = N ∧
  (∀ (i : Fin s), ∀ x ∈ N, b (d i) x = 0) ∧
  (∀ j : Fin t, r j < k) ∧
  (∀ j : Fin t, b (e j) (e j) = 0 ∧ b (e j) (f j) = (p : ZMod (p ^ k)) ^ r j ∧
    b (f j) (e j) = -(p : ZMod (p ^ k)) ^ r j ∧ b (f j) (f j) = 0) ∧
  (∀ j l : Fin t, j ≠ l →
    b (e j) (e l) = 0 ∧ b (e j) (f l) = 0 ∧ b (f j) (e l) = 0 ∧ b (f j) (f l) = 0)

lemma exists_shape (hp : p.Prime) (b : LinearMap.BilinForm (ZMod (p ^ k)) M) (hb : b.IsAlt) :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ g : ι → M,
      ∃ (s t : ℕ) (d : Fin s → M) (e f : Fin t → M) (r : Fin t → ℕ),
        s + 2 * t = n ∧ Shape p k b (Submodule.span (ZMod (p ^ k)) (Set.range g)) d e f r := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard g
  have hskew : ∀ x y : M, b x y = -b y x := fun x y => (hb.neg_eq y x).symm
  choose u ν hν hx using exists_unit_mul_pow (k := k) hp
  by_cases hall : ∀ a c, b (g a) (g c) = 0
  · -- all pairings vanish: every generator is degenerate
    refine ⟨n, 0, g ∘ (Fintype.equivFinOfCardEq hcard).symm, Fin.elim0, Fin.elim0, Fin.elim0,
      by omega, ?_, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    · have h1 : Set.range (Fin.elim0 : Fin 0 → M) = ∅ := Set.range_eq_empty _
      rw [h1, Set.union_empty, Set.union_empty,
        (Fintype.equivFinOfCardEq hcard).symm.surjective.range_comp g]
    · intro i x hx'
      have hle : Submodule.span (ZMod (p ^ k)) (Set.range g)
          ≤ LinearMap.ker (b ((g ∘ (Fintype.equivFinOfCardEq hcard).symm) i)) := by
        rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        exact hall _ _
      exact hle hx'
  · simp only [not_forall] at hall
    obtain ⟨a0, c0, hne0⟩ := hall
    obtain ⟨⟨a1, c1⟩, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ι × ι))
      (fun q => ν (b (g q.1) (g q.2))) ⟨(a0, c0), Finset.mem_univ _⟩
    -- a nonzero element has exponent below `k`
    have hνlt : ∀ x : ZMod (p ^ k), x ≠ 0 → ν x < k := by
      intro x hx0
      by_contra hcon
      apply hx0
      rw [hx x, (pcast_pow_eq_zero_iff hp _).2 (not_lt.1 hcon), mul_zero]
    have hβ := hx (b (g a1) (g c1))
    have hr0k : ν (b (g a1) (g c1)) < k :=
      lt_of_le_of_lt (hmin (a0, c0) (Finset.mem_univ _)) (hνlt _ hne0)
    have hdiv : ∀ a c, ∃ z, b (g a) (g c) = z * (p : ZMod (p ^ k)) ^ ν (b (g a1) (g c1)) := by
      intro a c
      refine ⟨(u (b (g a) (g c)) : ZMod (p ^ k)) *
        (p : ZMod (p ^ k)) ^ (ν (b (g a) (g c)) - ν (b (g a1) (g c1))), ?_⟩
      rw [mul_assoc, pow_sub_mul_pow _ (hmin (a, c) (Finset.mem_univ _))]
      exact hx _
    choose z hz using hdiv
    generalize ν (b (g a1) (g c1)) = r0 at hβ hr0k hz
    generalize u (b (g a1) (g c1)) = u0 at hβ
    have hpr0 : (p : ZMod (p ^ k)) ^ r0 ≠ 0 := fun h0 =>
      absurd ((pcast_pow_eq_zero_iff hp r0).1 h0) (not_le.2 hr0k)
    have hne : a1 ≠ c1 := by
      rintro rfl
      rw [hb.self_eq_zero] at hβ
      exact hpr0 ((Units.mul_right_eq_zero u0).1 hβ.symm)
    -- the new hyperbolic pair
    obtain ⟨ga, hga⟩ : ∃ ga : M, ga = g a1 := ⟨_, rfl⟩
    obtain ⟨gb, hgb⟩ : ∃ gb : M, gb = ((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) • g c1 :=
      ⟨_, rfl⟩
    have hgab : b ga gb = (p : ZMod (p ^ k)) ^ r0 := by
      rw [hga, hgb, map_smul, smul_eq_mul, hβ, Units.inv_mul_cancel_left]
    have hgba : b gb ga = -(p : ZMod (p ^ k)) ^ r0 := by rw [hskew, hgab]
    have hgc1 : g c1 = (u0 : ZMod (p ^ k)) • gb := by
      rw [hgb, smul_smul, Units.mul_inv, one_smul]
    -- the corrected remaining generators
    let ι' := {i : ι // i ≠ a1 ∧ i ≠ c1}
    let g' : ι' → M := fun i =>
      g i.1 + z i.1 a1 • gb - (((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * z i.1 c1) • ga
    have h1 : ∀ i : ι', b (g' i) ga = 0 := by
      intro i
      simp only [g', map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hgba, hb.self_eq_zero, hga, hz i.1 a1]
      ring
    have h2 : ∀ i : ι', b (g' i) gb = 0 := by
      intro i
      simp only [g', map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hgab, hb.self_eq_zero]
      have h3 : b (g i.1) gb = ((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * z i.1 c1
          * (p : ZMod (p ^ k)) ^ r0 := by
        rw [hgb, map_smul, smul_eq_mul, hz i.1 c1, mul_assoc]
      rw [h3]
      ring
    have hN'a : ∀ x ∈ Submodule.span (ZMod (p ^ k)) (Set.range g'), b x ga = 0 := by
      intro x hx'
      induction hx' using Submodule.span_induction with
      | mem x hx'' => obtain ⟨i, rfl⟩ := hx''; exact h1 i
      | zero => simp
      | add x y _ _ hx1 hy1 => rw [map_add, LinearMap.add_apply, hx1, hy1, add_zero]
      | smul c x _ hx1 => rw [map_smul, LinearMap.smul_apply, hx1, smul_zero]
    have hN'b : ∀ x ∈ Submodule.span (ZMod (p ^ k)) (Set.range g'), b x gb = 0 := by
      intro x hx'
      induction hx' using Submodule.span_induction with
      | mem x hx'' => obtain ⟨i, rfl⟩ := hx''; exact h2 i
      | zero => simp
      | add x y _ _ hx1 hy1 => rw [map_add, LinearMap.add_apply, hx1, hy1, add_zero]
      | smul c x _ hx1 => rw [map_smul, LinearMap.smul_apply, hx1, smul_zero]
    have hcard' : Fintype.card ι' + 2 = n := by
      have hfil : (Finset.univ.filter fun i : ι => i ≠ a1 ∧ i ≠ c1)
          = (Finset.univ.erase a1).erase c1 := by
        ext i
        simp [and_comm]
      have h2n : 2 ≤ n := by
        rw [← hcard]
        exact Fintype.one_lt_card_iff.2 ⟨a1, c1, hne⟩
      rw [Fintype.card_subtype, hfil,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    obtain ⟨s, t, d, e, f, r, hst, hspan, hdeg, hrk, hpair, hcross⟩ :=
      ih (Fintype.card ι') (by omega) ι' rfl g'
    have hd_mem : ∀ i, d i ∈ Submodule.span (ZMod (p ^ k)) (Set.range g') := fun i =>
      hspan.le (Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    have he_mem : ∀ j, e j ∈ Submodule.span (ZMod (p ^ k)) (Set.range g') := fun j =>
      hspan.le (Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    have hf_mem : ∀ j, f j ∈ Submodule.span (ZMod (p ^ k)) (Set.range g') := fun j =>
      hspan.le (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    -- every old generator is a combination of the new pair and the corrected generators
    have hkey : ∀ i : ι, ∃ (c1' c2' : ZMod (p ^ k)) (y : M),
        y ∈ Submodule.span (ZMod (p ^ k)) (Set.range g') ∧ g i = c1' • ga + c2' • gb + y := by
      intro i
      by_cases hia : i = a1
      · exact ⟨1, 0, 0, Submodule.zero_mem _, by rw [hia, hga]; simp⟩
      by_cases hic : i = c1
      · exact ⟨0, u0, 0, Submodule.zero_mem _, by rw [hic, zero_smul, zero_add, add_zero, hgc1]⟩
      · refine ⟨((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * z i c1, -z i a1, g' ⟨i, hia, hic⟩,
          Submodule.subset_span ⟨_, rfl⟩, ?_⟩
        simp only [g', neg_smul]
        abel
    have hga_mem : ga ∈ Submodule.span (ZMod (p ^ k)) (Set.range g) := by
      rw [hga]
      exact Submodule.subset_span ⟨a1, rfl⟩
    have hgb_mem : gb ∈ Submodule.span (ZMod (p ^ k)) (Set.range g) := by
      rw [hgb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c1, rfl⟩)
    have hN'le : Submodule.span (ZMod (p ^ k)) (Set.range g')
        ≤ Submodule.span (ZMod (p ^ k)) (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨i.1, rfl⟩)
        (Submodule.smul_mem _ _ hgb_mem)) (Submodule.smul_mem _ _ hga_mem)
    refine ⟨s, t + 1, d, Fin.cons ga e, Fin.cons gb f, Fin.cons r0 r, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · -- the span
      have hga2 : ga ∈ Submodule.span (ZMod (p ^ k))
          (Set.range d ∪ Set.range (Fin.cons ga e : Fin (t + 1) → M)
            ∪ Set.range (Fin.cons gb f : Fin (t + 1) → M)) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨0, by simp⟩))
      have hgb2 : gb ∈ Submodule.span (ZMod (p ^ k))
          (Set.range d ∪ Set.range (Fin.cons ga e : Fin (t + 1) → M)
            ∪ Set.range (Fin.cons gb f : Fin (t + 1) → M)) :=
        Submodule.subset_span (Or.inr ⟨0, by simp⟩)
      have hN'2 : Submodule.span (ZMod (p ^ k)) (Set.range g') ≤ Submodule.span (ZMod (p ^ k))
          (Set.range d ∪ Set.range (Fin.cons ga e : Fin (t + 1) → M)
            ∪ Set.range (Fin.cons gb f : Fin (t + 1) → M)) := by
        rw [← hspan]
        apply Submodule.span_mono
        rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inl (Or.inr ⟨j.succ, by simp⟩)
        · exact Or.inr ⟨j.succ, by simp⟩
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · exact hN'le (hd_mem i)
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa using hga_mem
          · simpa using hN'le (he_mem j)
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa using hgb_mem
          · simpa using hN'le (hf_mem j)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        obtain ⟨c1', c2', y, hy, hgi⟩ := hkey i
        rw [hgi]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hga2)
          (Submodule.smul_mem _ _ hgb2)) (hN'2 hy)
    · -- degenerate vectors
      intro i x hx'
      have hle : Submodule.span (ZMod (p ^ k)) (Set.range g) ≤ LinearMap.ker (b (d i)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i', rfl⟩
        obtain ⟨c1', c2', y, hy, hgi⟩ := hkey i'
        show b (d i) (g i') = 0
        rw [hgi, map_add, map_add, map_smul, map_smul, hN'a _ (hd_mem i), hN'b _ (hd_mem i),
          hdeg i y hy]
        simp
      exact hle hx'
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · simpa using hr0k
      · simpa using hrk j
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · simp only [Fin.cons_zero]
        exact ⟨hb.self_eq_zero ga, hgab, hgba, hb.self_eq_zero gb⟩
      · simp only [Fin.cons_succ]
        exact hpair j
    · intro j l hjl
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
      · exact absurd rfl hjl
      · simp only [Fin.cons_zero, Fin.cons_succ]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hskew, hN'a _ (he_mem l), neg_zero]
        · rw [hskew, hN'a _ (hf_mem l), neg_zero]
        · rw [hskew, hN'b _ (he_mem l), neg_zero]
        · rw [hskew, hN'b _ (hf_mem l), neg_zero]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact ⟨hN'a _ (he_mem j), hN'b _ (he_mem j), hN'a _ (hf_mem j), hN'b _ (hf_mem j)⟩
      · simp only [Fin.cons_succ]
        exact hcross j l (fun h => hjl (by rw [h]))

end existence

end MO36755

theorem OMA.solution : type_of% @OMA.S_mo_36755.main := by
  intro p k hp hk M _ _ _ b hb
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  refine ⟨?_, ?_⟩
  · -- existence
    by_cases hfree : Module.Free (ZMod (p ^ k)) M
    · obtain ⟨s, t, d, e, f, r, hst, hspan, hdeg, hrk, hpair, hcross⟩ :=
        MO36755.exists_shape hp b hb (Module.finrank (ZMod (p ^ k)) M)
          (Fin (Module.finrank (ZMod (p ^ k)) M)) (Fintype.card_fin _)
          (Module.finBasis (ZMod (p ^ k)) M)
      rw [Module.Basis.span_eq] at hspan hdeg
      refine ⟨s, t, d, e, f, r,
        ⟨hspan, fun i x => hdeg i x Submodule.mem_top, hrk, hpair, hcross⟩, fun _ => ?_⟩
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc, hspan]
      · simp only [Fintype.card_sum, Fintype.card_fin]
        omega
    · obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ZMod (p ^ k)) (M := M)
      obtain ⟨s, t, d, e, f, r, hst, hspan, hdeg, hrk, hpair, hcross⟩ :=
        MO36755.exists_shape hp b hb n (Fin n) (Fintype.card_fin _) g
      rw [hg] at hspan hdeg
      exact ⟨s, t, d, e, f, r,
        ⟨hspan, fun i x => hdeg i x Submodule.mem_top, hrk, hpair, hcross⟩,
        fun h => absurd h hfree⟩
  · -- invariance of the exponents
    intro s t d e f r s' t' d' e' f' r' h h' m
    have : Finite M := Module.finite_of_finite (ZMod (p ^ k))
    have key : ∀ i, i ≤ k → ∑ j, (i - r j) = ∑ j, (i - r' j) := fun i hi =>
      MO36755.sum_invariant hp hb h h' hi
    rcases lt_or_ge m k with hm | hm
    · cases m with
      | zero =>
        rw [MO36755.card_eq_zero_G, MO36755.card_eq_zero_G]
        exact key 1 hk
      | succ m =>
        have hA := MO36755.card_eq_succ_G r m
        have hB := MO36755.card_eq_succ_G r' m
        rw [key (m + 2) (by omega), key m (by omega), key (m + 1) (by omega)] at hA
        omega
    · have e1 : (Finset.univ.filter fun j : Fin t => r j = m) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro j _ hj
        have := h.2.2.1 j
        omega
      have e2 : (Finset.univ.filter fun j : Fin t' => r' j = m) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro j _ hj
        have := h'.2.2.1 j
        omega
      rw [e1, e2, Finset.card_empty, Finset.card_empty]
