import OMAStatements.S_oeis_a065486
import Mathlib

/-!
# The mean of gcd(ab, a+b) / gcd(a, b)

With g = gcd(a,b), a = g a', b = g b', the quotient is gcd(g, a'+b').  Expanding by
Euler's function and the Moebius function gives a sum over triples (d, m, e) with g = d m,
to which dominated convergence applies; the limit is an Euler product.
-/

open Finset Filter Topology

namespace GcdMean

def T (Y d e : ℕ) : ℕ := ((Icc 1 Y ×ˢ Icc 1 Y).filter (fun p : ℕ × ℕ => d ∣ e * (p.1 + p.2))).card

noncomputable def mu (n : ℕ) : ℤ := ArithmeticFunction.moebius n

/-! ### the identity -/

lemma f_eq (g a b : ℕ) (hg : 0 < g) (hab : Nat.Coprime a b) : OMA.S_oeis_a065486.f (g * a) (g * b) = Nat.gcd g (a + b) := by
  unfold OMA.S_oeis_a065486.f
  have h1 : Nat.gcd (g * a) (g * b) = g := by rw [Nat.gcd_mul_left, hab, mul_one]
  have h2 : Nat.gcd (g * a * (g * b)) (g * a + g * b) = g * Nat.gcd (g * (a * b)) (a + b) := by
    rw [show g * a * (g * b) = g * (g * (a * b)) by ring, show g * a + g * b = g * (a + b) by ring, Nat.gcd_mul_left]
  have h3 : Nat.Coprime (a * b) (a + b) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · simpa using hab
    · simpa using hab.symm
  rw [h1, h2, Nat.mul_div_cancel_left _ hg]
  exact Nat.Coprime.gcd_mul_right_cancel g h3

lemma gcd_sum (g n N : ℕ) (hg : 0 < g) (hgN : g ≤ N) : Nat.gcd g n = ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ g ∧ d ∣ n), Nat.totient d := by
  rw [← Nat.sum_totient (Nat.gcd g n)]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, _⟩
    have h1 := h.trans (Nat.gcd_dvd_left g n)
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hg, (Nat.le_of_dvd hg h1).trans hgN⟩, h1, h.trans (Nat.gcd_dvd_right g n)⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨Nat.dvd_gcd h1 h2, (Nat.gcd_pos_of_pos_left _ hg).ne'⟩

lemma cop_ind (a b N : ℕ) (ha : 0 < a) (haN : a ≤ N) : (if Nat.Coprime a b then (1:ℤ) else 0) = ∑ e ∈ (Icc 1 N).filter (fun e => e ∣ a ∧ e ∣ b), mu e := by
  have h : ∑ e ∈ (Nat.gcd a b).divisors, ArithmeticFunction.moebius e = if Nat.gcd a b = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have e : (Icc 1 N).filter (fun e => e ∣ a ∧ e ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.dvd_gcd h1 h2, (Nat.gcd_pos_of_pos_left _ ha).ne'⟩
    · rintro ⟨h, _⟩
      have h1 := h.trans (Nat.gcd_dvd_left a b)
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 ha, (Nat.le_of_dvd ha h1).trans haN⟩, h1, h.trans (Nat.gcd_dvd_right a b)⟩
  rw [e]; unfold mu; rw [h]

/-- Grouping by the gcd. -/
lemma S_group (x : ℕ) : OMA.S_oeis_a065486.S x = ∑ g ∈ Icc 1 x, ∑ p ∈ (Icc 1 (x / g) ×ˢ Icc 1 (x / g)).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2), Nat.gcd g (p.1 + p.2) := by
  unfold OMA.S_oeis_a065486.S
  rw [← sum_product' (Icc 1 x) (Icc 1 x) (fun a b => OMA.S_oeis_a065486.f a b)]
  have hm : ∀ p ∈ Icc 1 x ×ˢ Icc 1 x, Nat.gcd p.1 p.2 ∈ Icc 1 x := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp ⊢
    exact ⟨Nat.gcd_pos_of_pos_left _ hp.1.1, (Nat.gcd_le_left _ hp.1.1).trans hp.1.2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun g hg => ?_
  rw [mem_Icc] at hg
  symm
  refine sum_bij (fun p _ => (g * p.1, g * p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
    refine ⟨⟨⟨Nat.mul_pos hg.1 h1, ?_⟩, Nat.mul_pos hg.1 h3, ?_⟩, ?_⟩
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg.1).1 h2
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg.1).1 h4
    · rw [Nat.gcd_mul_left, h5, mul_one]
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hg.1 h.1, Nat.eq_of_mul_eq_mul_left hg.1 h.2⟩
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
    obtain ⟨a', ha⟩ : g ∣ a := h5 ▸ Nat.gcd_dvd_left a b
    obtain ⟨b', hb⟩ : g ∣ b := h5 ▸ Nat.gcd_dvd_right a b
    subst ha hb
    refine ⟨(a', b'), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    rw [Nat.gcd_mul_left] at h5
    refine ⟨⟨⟨Nat.pos_of_mul_pos_left h1, ?_⟩, Nat.pos_of_mul_pos_left h3, ?_⟩, Nat.eq_of_mul_eq_mul_left hg.1 (by rw [h5, mul_one])⟩
    · rw [Nat.le_div_iff_mul_le hg.1, mul_comm]; exact h2
    · rw [Nat.le_div_iff_mul_le hg.1, mul_comm]; exact h4
  · rintro ⟨a, b⟩ hp
    rw [mem_filter] at hp
    exact (f_eq g a b hg.1 hp.2).symm

lemma inner (y g N : ℕ) (hg : 0 < g) (hgN : g ≤ N) (hy : y ≤ N) :
    ((∑ p ∈ (Icc 1 y ×ˢ Icc 1 y).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2), Nat.gcd g (p.1 + p.2) : ℕ) : ℤ)
     = ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ g), ∑ e ∈ Icc 1 N, (Nat.totient d : ℤ) * mu e * T (y / e) d e := by
  have h1 : ((∑ p ∈ (Icc 1 y ×ˢ Icc 1 y).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2), Nat.gcd g (p.1 + p.2) : ℕ) : ℤ)
      = ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ g), ∑ e ∈ Icc 1 N,
        (if d ∣ p.1 + p.2 then (Nat.totient d : ℤ) else 0) * (if e ∣ p.1 ∧ e ∣ p.2 then mu e else 0) := by
    rw [sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_product, mem_Icc] at hp
    have hc := cop_ind p.1 p.2 N hp.1.1 (hp.1.2.trans hy)
    have hgs := gcd_sum g (p.1 + p.2) N hg hgN
    have e1 : ((if Nat.Coprime p.1 p.2 then Nat.gcd g (p.1 + p.2) else 0 : ℕ) : ℤ) = (Nat.gcd g (p.1 + p.2) : ℤ) * (if Nat.Coprime p.1 p.2 then (1:ℤ) else 0) := by
      split_ifs <;> simp
    rw [e1, hc, hgs, sum_filter (p := fun e => e ∣ p.1 ∧ e ∣ p.2), ← filter_filter, sum_filter (p := fun d => d ∣ p.1 + p.2)]
    push_cast
    rw [sum_mul_sum]
  rw [h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [mem_Icc] at he
  have h2 : ∀ p : ℕ × ℕ, (if d ∣ p.1 + p.2 then (Nat.totient d : ℤ) else 0) * (if e ∣ p.1 ∧ e ∣ p.2 then mu e else 0)
      = if (e ∣ p.1 ∧ e ∣ p.2) ∧ d ∣ p.1 + p.2 then (Nat.totient d : ℤ) * mu e else 0 := by
    intro p; by_cases a : d ∣ p.1 + p.2 <;> by_cases b : e ∣ p.1 ∧ e ∣ p.2 <;> simp [a, b]
  simp_rw [h2]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  unfold T
  have h3 : ((Icc 1 (y / e) ×ˢ Icc 1 (y / e)).filter (fun p : ℕ × ℕ => d ∣ e * (p.1 + p.2))).card = ((Icc 1 y ×ˢ Icc 1 y).filter (fun p : ℕ × ℕ => (e ∣ p.1 ∧ e ∣ p.2) ∧ d ∣ p.1 + p.2)).card := by
    refine card_bij (fun p _ => (e * p.1, e * p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
      obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := hp
      refine ⟨⟨⟨Nat.mul_pos he.1 a1, ?_⟩, Nat.mul_pos he.1 a3, ?_⟩, ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩, by rwa [← mul_add]⟩
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le he.1).1 a2
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le he.1).1 a4
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨Nat.eq_of_mul_eq_mul_left he.1 h.1, Nat.eq_of_mul_eq_mul_left he.1 h.2⟩
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨a', ha⟩, b', hb⟩, a5⟩ := hp
      subst ha hb
      refine ⟨(a', b'), ?_, rfl⟩
      simp only [mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨Nat.pos_of_mul_pos_left a1, ?_⟩, Nat.pos_of_mul_pos_left a3, ?_⟩, by rwa [mul_add]⟩
      · rw [Nat.le_div_iff_mul_le he.1, mul_comm]; exact a2
      · rw [Nat.le_div_iff_mul_le he.1, mul_comm]; exact a4
  rw [h3]

/-- The expansion over triples. -/
lemma S_triples (x : ℕ) : (OMA.S_oeis_a065486.S x : ℤ) = ∑ d ∈ Icc 1 x, ∑ m ∈ Icc 1 x, ∑ e ∈ Icc 1 x, (Nat.totient d : ℤ) * mu e * T (x / (d * m * e)) d e := by
  rw [S_group, Nat.cast_sum]
  rw [sum_congr rfl fun g hg => inner (x / g) g x (mem_Icc.1 hg).1 (mem_Icc.1 hg).2 (Nat.div_le_self _ _)]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Icc] at hd
  rw [← sum_filter]
  have hz : ∀ m ∈ Icc 1 x, m ∉ Icc 1 (x / d) → ∑ e ∈ Icc 1 x, (Nat.totient d : ℤ) * mu e * T (x / (d * m * e)) d e = 0 := by
    intro m hm hn
    rw [mem_Icc] at hm hn
    refine sum_eq_zero fun e he => ?_
    have h1 : x / d < m := by omega
    have h2 : x / (d * m * e) = 0 := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt h1, Nat.zero_div]
    rw [h2]
    unfold T; simp
  rw [← sum_subset (Icc_subset_Icc_right (Nat.div_le_self x d)) hz]
  symm
  refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc] at hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd.1 hm.1, ?_⟩, Dvd.intro _ rfl⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd.1).1 hm.2
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd.1 h
  · intro g hg
    rw [mem_filter, mem_Icc] at hg
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hg
    refine ⟨m, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left h1, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hd.1, mul_comm]; exact h2
  · intro m _
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.div_div_eq_div_mul]

/-! ### bounds for T -/

lemma T_iff (Y d e : ℕ) (hd : 0 < d) : T Y d e = ((Icc 1 Y ×ˢ Icc 1 Y).filter (fun p : ℕ × ℕ => d / Nat.gcd d e ∣ p.1 + p.2)).card := by
  unfold T
  congr 1
  ext p
  simp only [mem_filter, and_congr_right_iff]
  intro _
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hd
  have hc := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    refine hc.dvd_of_dvd_mul_left ?_
    obtain ⟨c, hcc⟩ := h
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d e), Nat.mul_div_cancel' (Nat.gcd_dvd_left d e), hcc]
  · rintro ⟨c, hcc⟩
    obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d e
    obtain ⟨e', he'⟩ := Nat.gcd_dvd_right d e
    generalize Nat.gcd d e = G at *
    have : d / G = d' := by rw [hd', Nat.mul_div_cancel_left _ hg]
    rw [this] at hcc
    exact ⟨e' * c, by rw [hcc, he', hd']; ring⟩

lemma res_card (Y q a : ℕ) (hq : 0 < q) : |(((Icc 1 Y).filter (fun b => q ∣ a + b)).card : ℝ) - Y / q| ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ, q ∣ a + v := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact ⟨k * a, a, by ring⟩
  have e : ((Icc 1 Y).filter (fun b => q ∣ a + b)).card = ((Ioc 0 Y).filter (fun b => b ≡ v [MOD q])).card := by
    have : (Icc 1 Y).filter (fun b => q ∣ a + b) = (Ioc 0 Y).filter (fun b => b ≡ v [MOD q]) := by
      ext b
      simp only [mem_filter, mem_Icc, mem_Ioc]
      refine and_congr (by omega) ?_
      constructor
      · intro h
        exact Nat.ModEq.add_left_cancel' a (((Nat.modEq_zero_iff_dvd).2 h).trans ((Nat.modEq_zero_iff_dvd).2 hv).symm)
      · intro h
        exact (Nat.modEq_zero_iff_dvd).1 ((Nat.ModEq.add_left a h).trans ((Nat.modEq_zero_iff_dvd).2 hv))
    rw [this]
  rw [e]
  have hc := Nat.Ioc_filter_modEq_card 0 Y hq v
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hcz : ((((Ioc 0 Y).filter (fun b => b ≡ v [MOD q])).card : ℤ) : ℝ) = (((max (⌊((Y:ℚ) - v) / q⌋ - ⌊(((0:ℕ):ℚ) - v) / q⌋) 0 : ℤ)) : ℝ) := by rw [hc]
  set A := ⌊((Y:ℚ) - v) / q⌋ with hA
  set B := ⌊(((0:ℕ):ℚ) - v) / q⌋ with hB
  have a1 : (A:ℝ) ≤ ((Y:ℝ) - v) / q := by have := Int.floor_le (((Y:ℚ) - v) / q); rw [← hA] at this; exact_mod_cast this
  have a2 : ((Y:ℝ) - v) / q < A + 1 := by have := Int.lt_floor_add_one (((Y:ℚ) - v) / q); rw [← hA] at this; exact_mod_cast this
  have b1 : (B:ℝ) ≤ (0 - v) / q := by have := Int.floor_le ((((0:ℕ):ℚ) - v) / q); rw [← hB] at this; exact_mod_cast this
  have b2 : (0 - v) / q < (B:ℝ) + 1 := by have := Int.lt_floor_add_one ((((0:ℕ):ℚ) - v) / q); rw [← hB] at this; exact_mod_cast this
  have e2 : ((Y:ℝ) - v) / q - (0 - v) / q = Y / q := by ring
  have hAB : B ≤ A := Int.floor_le_floor (by gcongr; push_cast; positivity)
  rw [max_eq_left (by omega)] at hcz
  push_cast at hcz
  rw [hcz, abs_le]
  constructor <;> linarith

lemma T_est (Y d e : ℕ) (hd : 0 < d) : |(T Y d e : ℝ) - (Y:ℝ) ^ 2 * (Nat.gcd d e / d)| ≤ Y := by
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hd
  have hq : 0 < d / Nat.gcd d e := Nat.div_pos (Nat.gcd_le_left _ hd) hg
  have hqr : ((d / Nat.gcd d e : ℕ) : ℝ) = d / Nat.gcd d e := Nat.cast_div (Nat.gcd_dvd_left d e) (by exact_mod_cast hg.ne')
  have e1 : (T Y d e : ℝ) = ∑ a ∈ Icc 1 Y, (((Icc 1 Y).filter (fun b => d / Nat.gcd d e ∣ a + b)).card : ℝ) := by
    rw [T_iff Y d e hd, card_filter, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
  have e2 : (Y:ℝ) ^ 2 * (Nat.gcd d e / d) = ∑ a ∈ Icc 1 Y, (Y:ℝ) / ((d / Nat.gcd d e : ℕ) : ℝ) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hqr]
    have : (0:ℝ) < d := by exact_mod_cast hd
    have : (0:ℝ) < Nat.gcd d e := by exact_mod_cast hg
    field_simp
  rw [e1, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ a ∈ Icc 1 Y, (1:ℝ) := sum_le_sum fun a _ => res_card Y _ a hq
    _ = Y := by simp

lemma T_le (Y d e : ℕ) (hd : 0 < d) : (T Y d e : ℝ) ≤ 3 * (Y:ℝ) ^ 2 * (Nat.gcd d e / d) := by
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hd
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hgr : (0:ℝ) < Nat.gcd d e := by exact_mod_cast hg
  have hqr : ((d / Nat.gcd d e : ℕ) : ℝ) = d / Nat.gcd d e := Nat.cast_div (Nat.gcd_dvd_left d e) hgr.ne'
  by_cases hc : 2 * Y < d / Nat.gcd d e
  · have : T Y d e = 0 := by
      rw [T_iff Y d e hd, card_eq_zero, filter_eq_empty_iff]
      rintro ⟨a, b⟩ hp hdv
      simp only [mem_product, mem_Icc] at hp
      have := Nat.le_of_dvd (by omega) hdv
      omega
    rw [this]; push_cast; positivity
  · have h1 := (abs_le.1 (T_est Y d e hd)).2
    have h2 : (d:ℝ) / Nat.gcd d e ≤ 2 * Y := by rw [← hqr]; exact_mod_cast not_lt.1 hc
    have h3 : (Y:ℝ) ≤ 2 * (Y:ℝ) ^ 2 * (Nat.gcd d e / d) := by
      have : 1 ≤ 2 * (Y:ℝ) * (Nat.gcd d e / d) := by
        rw [div_le_iff₀ hgr] at h2
        rw [← mul_div_assoc, le_div_iff₀ hdr]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) Y]
    linarith

/-! ### the limit -/

noncomputable def F (x : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  (Nat.totient (t.1 + 1) : ℝ) * mu (t.2.2 + 1) * T (x / ((t.1 + 1) * (t.2.1 + 1) * (t.2.2 + 1))) (t.1 + 1) (t.2.2 + 1) / (x:ℝ) ^ 2

noncomputable def G (t : ℕ × ℕ × ℕ) : ℝ :=
  (Nat.totient (t.1 + 1) : ℝ) * mu (t.2.2 + 1) * (Nat.gcd (t.1 + 1) (t.2.2 + 1) / (((t.1 + 1 : ℕ):ℝ) ^ 3 * ((t.2.1 + 1 : ℕ):ℝ) ^ 2 * ((t.2.2 + 1 : ℕ):ℝ) ^ 2))

noncomputable def bnd (t : ℕ × ℕ × ℕ) : ℝ := 3 * (((t.1 + 1 : ℕ):ℝ) ^ (-(3/2) : ℝ) * (((t.2.1 + 1 : ℕ):ℝ) ^ (-2 : ℝ) * ((t.2.2 + 1 : ℕ):ℝ) ^ (-(3/2) : ℝ)))

lemma bnd_summable : Summable bnd := by
  have h1 : ∀ p : ℝ, 1 < p → Summable (fun n : ℕ => ((n + 1 : ℕ):ℝ) ^ (-p)) := fun p hp =>
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have a := (h1 (3/2) (by norm_num))
  have b := (h1 2 (by norm_num))
  have hbc := b.mul_of_nonneg a (fun _ => by positivity) (fun _ => by positivity)
  exact ((a.mul_of_nonneg hbc (fun _ => by positivity) (fun _ => by positivity)).mul_left 3)

lemma mu_abs (n : ℕ) : |(mu n : ℝ)| ≤ 1 := by
  unfold mu
  have := ArithmeticFunction.abs_moebius_le_one (n := n)
  exact_mod_cast this

lemma gcd_bd (d e : ℕ) (hd : 0 < d) (he : 0 < e) : (Nat.gcd d e : ℝ) ≤ (d:ℝ) ^ (1/2 : ℝ) * (e:ℝ) ^ (1/2 : ℝ) := by
  have h1 : (Nat.gcd d e : ℝ) ≤ d := by exact_mod_cast Nat.gcd_le_left _ hd
  have h2 : (Nat.gcd d e : ℝ) ≤ e := by exact_mod_cast Nat.gcd_le_right _ he
  have hg : (0:ℝ) ≤ Nat.gcd d e := by positivity
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

lemma F_bd (x : ℕ) (t : ℕ × ℕ × ℕ) : ‖F x t‖ ≤ bnd t := by
  obtain ⟨d0, m0, e0⟩ := t
  unfold F bnd
  simp only
  obtain ⟨d, hd⟩ : ∃ d, d = d0 + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = m0 + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = e0 + 1 := ⟨_, rfl⟩
  rw [← hd, ← hm, ← he]
  have hd0 : 0 < d := by omega
  have hdr : (0:ℝ) < d := by exact_mod_cast hd0
  have hmr : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have her : (0:ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hT := T_le (x / (d * m * e)) d e hd0
  have hY : ((x / (d * m * e) : ℕ):ℝ) ≤ x / (d * m * e) := by
    have : ((x / (d * m * e) : ℕ):ℝ) ≤ x / ((d * m * e : ℕ):ℝ) := Nat.cast_div_le
    push_cast at this; exact this
  have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hg := gcd_bd d e hd0 (by omega)
  have hT0 : (0:ℝ) ≤ T (x / (d * m * e)) d e := by positivity
  rw [norm_div, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ Nat.totient d), Real.norm_of_nonneg hT0, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (x:ℝ) ^ 2), Real.norm_eq_abs]
  have h1 : (Nat.totient d : ℝ) * |(mu e : ℝ)| * T (x / (d * m * e)) d e ≤ d * 1 * (3 * ((x:ℝ) / (d * m * e)) ^ 2 * (((d:ℝ) ^ (1/2 : ℝ) * (e:ℝ) ^ (1/2 : ℝ)) / d)) := by
    refine mul_le_mul (mul_le_mul hφ (mu_abs e) (abs_nonneg _) hdr.le) (hT.trans ?_) hT0 (by positivity)
    gcongr
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp; positivity
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  have r1 : (d:ℝ) ^ (-(3/2) : ℝ) = (d:ℝ) ^ (1/2 : ℝ) / d ^ 2 := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_sub hdr]; norm_num
  have r2 : (e:ℝ) ^ (-(3/2) : ℝ) = (e:ℝ) ^ (1/2 : ℝ) / e ^ 2 := by
    rw [← Real.rpow_natCast e 2, ← Real.rpow_sub her]; norm_num
  have r3 : (m:ℝ) ^ (-2 : ℝ) = 1 / m ^ 2 := by
    rw [Real.rpow_neg hmr.le, Real.rpow_two, one_div]
  rw [r1, r2, r3]
  field_simp

lemma F_lim (t : ℕ × ℕ × ℕ) : Tendsto (fun x => F x t) atTop (𝓝 (G t)) := by
  obtain ⟨d0, m0, e0⟩ := t
  unfold F G
  simp only
  obtain ⟨d, hd⟩ : ∃ d, d = d0 + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = m0 + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = e0 + 1 := ⟨_, rfl⟩
  rw [← hd, ← hm, ← he]
  have hd0 : 0 < d := by omega
  have hdr : (0:ℝ) < d := by exact_mod_cast hd0
  have hmr : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have her : (0:ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = d * m * e := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Nat.mul_pos (Nat.mul_pos hd0 (by omega)) (by omega)
  have hcr : (0:ℝ) < c := by exact_mod_cast hc0
  rw [← hc]
  have hdiv : Tendsto (fun x : ℕ => ((x / c : ℕ):ℝ) / x) atTop (𝓝 (1 / c)) := by
    have h1 : Tendsto (fun x : ℕ => 1 / (c:ℝ) - 1 / (x:ℝ)) atTop (𝓝 (1 / c - 0)) := tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hxr : (0:ℝ) < x := by exact_mod_cast hx
      rw [le_div_iff₀ hxr]
      have := Nat.lt_div_mul_add (a := x) (b := c) hc0
      have h2 : (x:ℝ) < (x / c : ℕ) * c + c := by exact_mod_cast this
      have e1 : (1 / (c:ℝ) - 1 / x) * x = x / c - 1 := by field_simp
      rw [e1, sub_le_iff_le_add, div_le_iff₀ hcr]; linarith
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hxr : (0:ℝ) < x := by exact_mod_cast hx
      rw [div_le_iff₀ hxr, one_div_mul_eq_div]; exact Nat.cast_div_le
  have hT : Tendsto (fun x : ℕ => (T (x / c) d e : ℝ) / (x:ℝ) ^ 2) atTop (𝓝 ((1 / (c:ℝ)) ^ 2 * (Nat.gcd d e / d))) := by
    have h1 : Tendsto (fun x : ℕ => (((x / c : ℕ):ℝ) / x) ^ 2 * (Nat.gcd d e / d)) atTop (𝓝 ((1 / (c:ℝ)) ^ 2 * (Nat.gcd d e / d))) := (hdiv.pow 2).mul_const _
    have h2 : Tendsto (fun x : ℕ => (T (x / c) d e : ℝ) / (x:ℝ) ^ 2 - (((x / c : ℕ):ℝ) / x) ^ 2 * (Nat.gcd d e / d)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hxr : (0:ℝ) < x := by exact_mod_cast hx
      have := T_est (x / c) d e hd0
      have e1 : (T (x / c) d e : ℝ) / (x:ℝ) ^ 2 - (((x / c : ℕ):ℝ) / x) ^ 2 * (Nat.gcd d e / d) = ((T (x / c) d e : ℝ) - ((x / c : ℕ):ℝ) ^ 2 * (Nat.gcd d e / d)) / (x:ℝ) ^ 2 := by field_simp
      rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (x:ℝ) ^ 2), div_le_div_iff₀ (by positivity) hxr]
      have h3 : ((x / c : ℕ):ℝ) ≤ x := by exact_mod_cast Nat.div_le_self x c
      calc _ ≤ ((x / c : ℕ):ℝ) * x := mul_le_mul_of_nonneg_right this hxr.le
        _ ≤ x * x := mul_le_mul_of_nonneg_right h3 hxr.le
        _ = _ := by ring
    have := h2.add h1
    rw [zero_add] at this
    refine this.congr fun x => by ring
  have := hT.const_mul ((Nat.totient d : ℝ) * mu e)
  have e2 : (Nat.totient d : ℝ) * mu e * ((1 / (c:ℝ)) ^ 2 * (Nat.gcd d e / d)) = (Nat.totient d : ℝ) * mu e * (Nat.gcd d e / ((d:ℝ) ^ 3 * (m:ℝ) ^ 2 * (e:ℝ) ^ 2)) := by
    rw [hc]; push_cast; field_simp
  rw [e2] at this
  refine this.congr fun x => by ring

lemma S_tsum (x : ℕ) : (OMA.S_oeis_a065486.S x : ℝ) / (x:ℝ) ^ 2 = ∑' t, F x t := by
  have hz : ∀ t ∉ (range x ×ˢ range x ×ˢ range x), F x t = 0 := by
    rintro ⟨d, m, e⟩ ht
    simp only [mem_product, mem_range, not_and_or, not_lt] at ht
    have : x / ((d + 1) * (m + 1) * (e + 1)) = 0 := by
      apply Nat.div_eq_of_lt
      have a1 : d + 1 ≤ (d + 1) * (m + 1) * (e + 1) := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have a2 : m + 1 ≤ (d + 1) * (m + 1) * (e + 1) := by rw [mul_comm (d + 1), mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have a3 : e + 1 ≤ (d + 1) * (m + 1) * (e + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      rcases ht with h | h | h <;> omega
    unfold F
    simp only
    rw [this]
    unfold T; simp
  rw [tsum_eq_sum hz, sum_product]
  have hS := congrArg (Int.cast (R := ℝ)) (S_triples x)
  have hI : ∀ f : ℕ → ℝ, ∑ d ∈ Icc 1 x, f d = ∑ d ∈ range x, f (d + 1) := by
    intro f
    rw [range_eq_Ico, sum_Ico_add' f 0 x 1]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_Icc, mem_Ico]; omega
  rw [Int.cast_natCast] at hS
  rw [hS]
  push_cast
  rw [hI, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_product, hI, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [hI, sum_div]
  rfl

theorem S_lim : Tendsto (fun x : ℕ => (OMA.S_oeis_a065486.S x : ℝ) / (x:ℝ) ^ 2) atTop (𝓝 (∑' t, G t)) := by
  simp_rw [S_tsum]
  exact tendsto_tsum_of_dominated_convergence bnd_summable F_lim (Eventually.of_forall fun x t => F_bd x t)

/-! ### the constant -/

noncomputable def fe (d e : ℕ) : ℝ := (mu e : ℝ) * Nat.gcd d e / (e:ℝ) ^ 2
noncomputable def E (d : ℕ) : ℝ := ∑' e, fe d e

lemma fe_zero (d : ℕ) : fe d 0 = 0 := by unfold fe mu; simp

lemma fe_summable (d : ℕ) (hd : 0 < d) : Summable (fun e => ‖fe d e‖) := by
  have h : Summable (fun e : ℕ => (d:ℝ) * (1 / (e:ℝ) ^ 2)) := (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) h
  unfold fe
  rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc _ ≤ 1 * (d:ℝ) := mul_le_mul (mu_abs e) (by exact_mod_cast Nat.gcd_le_left _ hd) (by positivity) (by norm_num)
    _ = _ := one_mul _

lemma fe_mul (d : ℕ) {m n : ℕ} (h : Nat.Coprime m n) : fe d (m * n) = fe d m * fe d n := by
  unfold fe mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.Coprime.gcd_mul d h]
  push_cast
  rw [mul_pow, div_mul_div_comm]; congr 1; ring

lemma fe_prime (d p : ℕ) (hp : p.Prime) : ∑' k, fe d (p ^ k) = 1 - Nat.gcd d p / (p:ℝ) ^ 2 := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one]
    unfold fe mu
    rw [pow_zero, pow_one, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
    simp; ring
  · intro k hk
    rw [mem_range, not_lt] at hk
    unfold fe mu
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp

lemma E_prod (d : ℕ) (hd : 0 < d) : Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - Nat.gcd d p / (p:ℝ) ^ 2)) atTop (𝓝 (E d)) := by
  have h := EulerProduct.eulerProduct (f := fe d) (by unfold fe mu; simp) (fun h => fe_mul d h) (fe_summable d hd) (fe_zero d)
  refine h.congr fun n => prod_congr rfl fun p hp => ?_
  exact fe_prime d p (Nat.prime_of_mem_primesBelow hp)

noncomputable def R (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (p:ℝ) / (p + 1)

lemma E_eq (d : ℕ) (hd : 0 < d) : E d = E 1 * R d := by
  refine tendsto_nhds_unique (E_prod d hd) (((E_prod 1 one_pos).mul_const (R d)).congr' ?_)
  filter_upwards [eventually_gt_atTop d] with n hn
  have hsub : d.primeFactors ⊆ Nat.primesBelow n := by
    intro p hp
    rw [Nat.mem_primesBelow]
    exact ⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) hn, Nat.prime_of_mem_primeFactors hp⟩
  have hR : R d = ∏ p ∈ Nat.primesBelow n, if p ∈ d.primeFactors then (p:ℝ) / (p + 1) else 1 := by
    unfold R
    rw [prod_ite_mem, inter_eq_right.2 hsub]
  rw [hR, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primesBelow hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  split_ifs with h
  · have : Nat.gcd d p = p := Nat.gcd_eq_right (Nat.dvd_of_mem_primeFactors h)
    rw [this, Nat.gcd_one_left]
    push_cast
    field_simp; ring
  · have : Nat.gcd d p = 1 := by
      have : ¬ p ∣ d := fun hd' => h (Nat.mem_primeFactors.2 ⟨hpp, hd', by omega⟩)
      exact ((Nat.Prime.coprime_iff_not_dvd hpp).2 this).symm
    rw [this, Nat.gcd_one_left, mul_one]

noncomputable def hh (d : ℕ) : ℝ := (Nat.totient d : ℝ) / (d:ℝ) ^ 3 * R d

lemma R_le (d : ℕ) : 0 ≤ R d ∧ R d ≤ 1 := by
  unfold R
  refine ⟨prod_nonneg fun p _ => by positivity, prod_le_one (fun p _ => by positivity) fun p _ => ?_⟩
  rw [div_le_one (by positivity)]; linarith

lemma hh_summable : Summable (fun d => ‖hh d‖) := by
  have h : Summable (fun e : ℕ => (1 / (e:ℝ) ^ 2)) := Real.summable_one_div_nat_pow.2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) h
  unfold hh
  have hR := R_le d
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hR.1)]
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simp
  have hdr : (0:ℝ) < d := by exact_mod_cast h0
  have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  calc _ ≤ (d:ℝ) / (d:ℝ) ^ 3 * 1 := mul_le_mul (by gcongr) hR.2 hR.1 (by positivity)
    _ = _ := by field_simp

lemma hh_mul {m n : ℕ} (h : Nat.Coprime m n) : hh (m * n) = hh m * hh n := by
  unfold hh R
  rw [Nat.totient_mul h, Nat.Coprime.primeFactors_mul h, prod_union (Nat.Coprime.disjoint_primeFactors h)]
  push_cast
  rw [mul_pow]
  ring

lemma hh_prime (p : ℕ) (hp : p.Prime) : ∑' k, hh (p ^ k) = 1 + 1 / ((p:ℝ) + 1) ^ 2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : hh (p ^ 0) = 1 := by unfold hh R; simp
  have hs : Summable (fun k => hh (p ^ k)) := by
    have : Function.Injective (fun k : ℕ => p ^ k) := Nat.pow_right_injective hp.two_le
    exact (hh_summable.of_norm).comp_injective this
  have h1 : ∀ k, hh (p ^ (k + 1)) = ((p:ℝ) - 1) / ((p:ℝ) ^ 2 * (p + 1)) * (1 / (p:ℝ) ^ 2) ^ k := by
    intro k
    unfold hh R
    rw [Nat.totient_prime_pow_succ hp, Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
    push_cast [Nat.cast_sub hp.one_le]
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ) + 1 ≠ 0 := by linarith
    have e : ((p:ℝ) ^ (k + 1)) ^ 3 = (p:ℝ) ^ k * ((p:ℝ) ^ 2) ^ k * p ^ 3 := by rw [← pow_mul, ← pow_mul]; ring
    rw [e, div_pow, one_pow]
    field_simp
  rw [hs.tsum_eq_zero_add, h0]
  congr 1
  simp_rw [h1]
  have hlt : 1 / (p:ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ) + 1 ≠ 0 := by linarith
  have hp3 : (p:ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp4 : (p:ℝ) - 1 ≠ 0 := by linarith
  have e : (1 - 1 / (p:ℝ) ^ 2)⁻¹ = (p:ℝ) ^ 2 / ((p - 1) * (p + 1)) := by
    rw [show (1 - 1 / (p:ℝ) ^ 2) = ((p - 1) * (p + 1)) / (p:ℝ) ^ 2 by field_simp; ring, inv_div]
  rw [e]
  field_simp

lemma hh_total : ∑' d, hh d = OMA.S_oeis_a065486.c := by
  unfold OMA.S_oeis_a065486.c
  rw [← EulerProduct.eulerProduct_tprod (f := hh) (by unfold hh R; simp) (fun h => hh_mul h) hh_summable (by unfold hh; simp)]
  exact tprod_congr fun p => hh_prime p p.2

lemma G_eq (d m e : ℕ) : G (d, m, e) = ((Nat.totient (d + 1) : ℝ) / ((d + 1 : ℕ):ℝ) ^ 3) * ((1 / ((m + 1 : ℕ):ℝ) ^ 2) * fe (d + 1) (e + 1)) := by
  unfold G fe
  simp only
  field_simp

lemma G_summable : Summable G := by
  refine Summable.of_norm_bounded bnd_summable fun t => ?_
  exact le_of_tendsto (F_lim t).norm (Eventually.of_forall fun x => F_bd x t)

lemma z2 : ∑' m : ℕ, 1 / ((m + 1 : ℕ):ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at this
  simp at this
  rw [this]; simp

lemma E_shift (d : ℕ) (hd : 0 < d) : ∑' e, fe d (e + 1) = E d := by
  unfold E
  rw [(fe_summable d hd).of_norm.tsum_eq_zero_add, fe_zero, zero_add]

lemma E_one : E 1 = 6 / Real.pi ^ 2 := by
  have h0 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num)] at h0
  have h : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = (riemannZeta 2)⁻¹ := eq_inv_of_mul_eq_one_right h0
  rw [riemannZeta_two] at h
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) := ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  unfold LSeries at h
  have e : ∀ m : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 m = ((fe 1 m : ℝ) : ℂ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; rw [LSeries.term_zero, fe_zero]; simp
    · rw [LSeries.term_of_ne_zero hm.ne']
      unfold fe mu
      have : ((m : ℕ) : ℂ) ^ (2:ℂ) = ((m : ℕ) : ℂ) ^ 2 := Complex.cpow_ofNat _ 2
      rw [this, Nat.gcd_one_left]
      push_cast
      ring
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  have h2 : ((∑' m : ℕ, fe 1 m : ℝ) : ℂ) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; rw [inv_div]
  unfold E
  exact_mod_cast h2

theorem G_total : ∑' t, G t = OMA.S_oeis_a065486.c := by
  have hs := G_summable
  rw [hs.tsum_prod]
  have h1 : ∀ d : ℕ, ∑' t : ℕ × ℕ, G (d, t) = hh (d + 1) := by
    intro d
    have hsd : Summable (fun t : ℕ × ℕ => G (d, t)) := hs.prod_factor d
    rw [hsd.tsum_prod]
    simp_rw [G_eq]
    simp_rw [tsum_mul_left]
    rw [E_shift (d + 1) (by omega), E_eq (d + 1) (by omega), E_one]
    simp_rw [mul_comm _ (6 / Real.pi ^ 2 * R (d + 1))]
    rw [tsum_mul_left, z2]
    unfold hh
    have := Real.pi_pos
    field_simp
  simp_rw [h1]
  have := hh_summable.of_norm.tsum_eq_zero_add
  rw [hh_total] at this
  rw [this]
  unfold hh; simp

end GcdMean

open GcdMean in
theorem OMA.solution : type_of% @OMA.S_oeis_a065486.main := by
  have h := S_lim
  rw [G_total] at h
  have hc : OMA.S_oeis_a065486.c ≠ 0 := by
    have h1 : (1:ℝ) ≤ OMA.S_oeis_a065486.c := by
      rw [← hh_total]
      have hn : ∀ d, 0 ≤ hh d := fun d => mul_nonneg (by positivity) (R_le d).1
      have := hh_summable.of_norm.le_tsum 1 (fun d _ => hn d)
      have e : hh 1 = 1 := by unfold hh R; simp
      linarith
    linarith
  have h2 := h.div_const OMA.S_oeis_a065486.c
  rw [div_self hc] at h2
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine h2.congr fun x => ?_
    simp only [Pi.div_apply]
    rw [div_div, mul_comm]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have : (0:ℝ) < x := by exact_mod_cast hx
    exact mul_ne_zero hc (by positivity)
