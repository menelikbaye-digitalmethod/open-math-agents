import OMAStatements.S_oeis_a399381
import Mathlib

/-!
# Squarefree hitting times: a common limit of the averages

For s = 1 or -1 let t(n) be the least k with k n + s squarefree.  The finite parts
min(t, A) have means which do not depend on s (periodic approximation and the
reflection n -> -n).  The tail is controlled by counting the triples (k, n, p) with
p ^ 2 dividing k n + s: for k up to N^(1/2 - d) by a first moment and the
divisor bound, in the window N^(1/2 - d) .. N^(1/2 + d) by an estimate of the number
of squares modulo k in a short interval (quadratic Gauss sums), and beyond
by the same estimate modulo n, which shows that t(n) is at most n^(1/2 + d).
-/

open Finset Filter Topology

namespace SqHit

/-! ### the divisor bound -/

lemma divisor_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n:ℝ) ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 1 + 1 / (ε * Real.log 2) with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 1 / (ε * Real.log 2) := by positivity
                         linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (2:ℝ) ^ (1/ε) ≤ B := exists_nat_ge _
  have hB0 : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨K ^ B, one_le_pow₀ hK1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have key : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ):ℝ) ≤ (if p < B then K else 1) * ((p:ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set a := n.factorization p
    rw [← Real.rpow_natCast (p:ℝ) a, ← Real.rpow_mul (by linarith)]
    split_ifs with h
    · have h1 : (2:ℝ) ^ ((a:ℝ) * ε) ≤ (p:ℝ) ^ ((a:ℝ) * ε) := Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have h2 : 1 + (a:ℝ) * ε * Real.log 2 ≤ (2:ℝ) ^ ((a:ℝ) * ε) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * ((a:ℝ) * ε))
        linarith
      have h3 : K * (1 + (a:ℝ) * ε * Real.log 2) = K + (a:ℝ) * (ε * Real.log 2) + a := by
        rw [hK]; field_simp; ring
      have h4 : K * (1 + (a:ℝ) * ε * Real.log 2) ≤ K * (p:ℝ) ^ ((a:ℝ) * ε) := mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
      have h5 : (0:ℝ) ≤ (a:ℝ) * (ε * Real.log 2) := by positivity
      push_cast; linarith
    · have h1 : (2:ℝ) ≤ (p:ℝ) ^ ε := by
        calc (2:ℝ) = ((2:ℝ) ^ (1/ε)) ^ ε := by rw [← Real.rpow_mul (by norm_num)]; field_simp; norm_num
          _ ≤ (B:ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hB hε.le
          _ ≤ _ := Real.rpow_le_rpow hB0.le (by exact_mod_cast not_lt.1 h) hε.le
      rw [one_mul, mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      calc ((a + 1 : ℕ):ℝ) ≤ (2:ℝ)^a := by exact_mod_cast Nat.lt_two_pow_self
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 a
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ):ℝ) ≤ ∏ p ∈ n.primeFactors, ((if p < B then K else 1) * ((p:ℝ) ^ (n.factorization p)) ^ ε) :=
        prod_le_prod (fun _ _ => by positivity) key
    _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) * (n:ℝ) ^ ε := by
        rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
        congr 2
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Finsupp.prod, Nat.cast_prod]; simp
    _ ≤ K ^ B * (n:ℝ) ^ ε := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← prod_filter, prod_const]
        refine pow_le_pow_right₀ hK1 ?_
        calc _ ≤ (range B).card := card_le_card fun p hp => by simp at hp ⊢; exact hp.2
          _ = B := card_range B
/-! ### squares modulo k in short intervals -/

section gauss
variable (k : ℕ) [NeZero k]

lemma orth (c : ZMod k) : ∑ h : ZMod k, ZMod.stdAddChar (N := k) (h * c) = if c = 0 then (k:ℂ) else 0 := by
  have := AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar k)
  rw [this]; split_ifs <;> simp

lemma nrm (c : ZMod k) : ‖ZMod.stdAddChar (N := k) c‖ = 1 := AddChar.norm_apply _ _

lemma conjpsi (c : ZMod k) : (starRingEnd ℂ) (ZMod.stdAddChar (N := k) c) = ZMod.stdAddChar (N := k) (-c) := by
  rw [AddChar.map_neg_eq_conj]

/-- Fourier count. -/
lemma fcount {ι : Type*} (s : Finset ι) (f : ι → ZMod k) :
    ((s.filter (fun i => f i = 0)).card : ℂ) * k = ∑ h : ZMod k, ∑ i ∈ s, ZMod.stdAddChar (N := k) (h * f i) := by
  rw [sum_comm]
  simp_rw [orth k]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

noncomputable def SS (L : ℕ) (h : ZMod k) : ℂ := ∑ u ∈ range L, ZMod.stdAddChar (N := k) (h * u)
noncomputable def GG (h : ZMod k) : ℂ := ∑ y : ZMod k, ZMod.stdAddChar (N := k) (h * y ^ 2)

lemma ker_card (q : ℕ) (hq : q ∣ k) (c : ZMod k) :
    (univ.filter (fun w : ZMod k => (q : ZMod k) * w = c)).card ≤ q := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq (NeZero.pos k)
  obtain ⟨g, hg⟩ := hq
  have hg0 : 0 < g := by rcases Nat.eq_zero_or_pos g with h | h
                         · exact absurd (by rw [hg, h, mul_zero]) (NeZero.ne k)
                         · exact h
  by_contra hcon
  push Not at hcon
  have hmap : ∀ w ∈ univ.filter (fun w : ZMod k => (q : ZMod k) * w = c), w.val / g ∈ range q := by
    intro w _
    rw [mem_range, Nat.div_lt_iff_lt_mul hg0, ← hg]; exact ZMod.val_lt w
  obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by rwa [card_range]) hmap
  simp only [mem_filter, mem_univ, true_and] at hx hy
  apply hxy
  have h1 : (q * x.val : ℕ) ≡ q * y.val [MOD q * g] := by
    rw [← hg, ← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hx, hy]
  have h2 : x.val ≡ y.val [MOD g] := Nat.ModEq.mul_left_cancel' hq0.ne' h1
  apply ZMod.val_injective k
  rw [← Nat.div_add_mod x.val g, ← Nat.div_add_mod y.val g, he, h2]

lemma ker_card2 (h : ZMod k) : ((univ.filter (fun t : ZMod k => h * t = 0)).card) * addOrderOf h ≤ k := by
  set q := addOrderOf h with hq
  have hq0 : 0 < q := addOrderOf_pos h
  have hqk : q ∣ k := by
    rw [hq]; have := addOrderOf_dvd_card (x := h); rwa [ZMod.card] at this
  obtain ⟨g, hg⟩ := hqk
  have : (univ.filter (fun t : ZMod k => h * t = 0)).card ≤ (range g).card := by
    refine card_le_card_of_injOn (fun t => t.val / q) ?_ ?_
    · intro t _
      simp only [coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul hq0, mul_comm, ← hg]; exact ZMod.val_lt t
    · intro x hx y hy he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have dv : ∀ t : ZMod k, h * t = 0 → q ∣ t.val := by
        intro t ht
        rw [hq, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, ht]
      apply ZMod.val_injective k
      rw [← Nat.div_mul_cancel (dv x hx), ← Nat.div_mul_cancel (dv y hy)]
      simp only at he; rw [he]
  rw [card_range] at this
  calc _ ≤ g * q := Nat.mul_le_mul_right _ this
    _ = k := by rw [mul_comm, ← hg]

lemma gauss_sq (h : ZMod k) : ‖GG k h‖ ^ 2 ≤ k * (univ.filter (fun t : ZMod k => h * 2 * t = 0)).card := by
  have e : GG k h * (starRingEnd ℂ) (GG k h) = ∑ t : ZMod k, ZMod.stdAddChar (N := k) (h * t ^ 2) * ∑ y : ZMod k, ZMod.stdAddChar (N := k) (y * (h * 2 * t)) := by
    unfold GG
    rw [map_sum, sum_mul_sum, sum_comm]
    have : ∀ y : ZMod k, ∑ x : ZMod k, ZMod.stdAddChar (N := k) (h * x ^ 2) * (starRingEnd ℂ) (ZMod.stdAddChar (N := k) (h * y ^ 2)) = ∑ t : ZMod k, ZMod.stdAddChar (N := k) (h * t ^ 2) * ZMod.stdAddChar (N := k) (y * (h * 2 * t)) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      refine sum_congr rfl fun t _ => ?_
      rw [conjpsi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; simp only [Equiv.coe_addRight]; ring
    rw [sum_congr rfl fun y _ => this y, sum_comm]
    simp_rw [mul_sum]
  have e2 : ‖GG k h‖ ^ 2 = ‖GG k h * (starRingEnd ℂ) (GG k h)‖ := by
    rw [norm_mul, RCLike.norm_conj, sq]
  rw [e2, e]
  simp_rw [orth k]
  calc _ ≤ ∑ t : ZMod k, ‖ZMod.stdAddChar (N := k) (h * t ^ 2) * (if h * 2 * t = 0 then (k:ℂ) else 0)‖ := norm_sum_le _ _
    _ = ∑ t : ZMod k, if h * 2 * t = 0 then (k:ℝ) else 0 := by
        refine sum_congr rfl fun t _ => ?_
        rw [norm_mul, nrm, one_mul]; split_ifs <;> simp
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma gauss_le (h : ZMod k) : ‖GG k h‖ ≤ k * Real.sqrt (2 / addOrderOf h) := by
  have h1 := gauss_sq k h
  have h2 := ker_card2 k (h * 2)
  set c := (univ.filter (fun t : ZMod k => h * 2 * t = 0)).card
  have hq0 : 0 < addOrderOf h := addOrderOf_pos h
  have h3 : addOrderOf h ≤ 2 * addOrderOf (h * 2) := by
    refine Nat.le_of_dvd (Nat.mul_pos two_pos (addOrderOf_pos _)) ?_
    have e : (2 * addOrderOf (h * 2)) • h = addOrderOf (h * 2) • (h * 2) := by
      rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, e, addOrderOf_nsmul_eq_zero]
  have h4 : (c:ℝ) * addOrderOf h ≤ 2 * k := by
    have : c * addOrderOf h ≤ 2 * k := by nlinarith
    exact_mod_cast this
  have hqr : (0:ℝ) < addOrderOf h := by exact_mod_cast hq0
  have h5 : (c:ℝ) ≤ 2 * k / addOrderOf h := by rw [le_div_iff₀ hqr]; exact h4
  have hk : (0:ℝ) ≤ k := by positivity
  rw [← abs_of_nonneg (norm_nonneg (GG k h)), ← abs_of_nonneg (show 0 ≤ (k:ℝ) * Real.sqrt (2 / addOrderOf h) by positivity)]
  rw [← sq_le_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ (k:ℝ) * c := h1
    _ ≤ k * (2 * k / addOrderOf h) := mul_le_mul_of_nonneg_left h5 hk
    _ = _ := by ring

lemma SS_sq (L : ℕ) (h : ZMod k) : ((‖SS k L h‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ range L ×ˢ range L, ZMod.stdAddChar (N := k) (h * ((p.1 : ZMod k) - p.2)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', SS, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [conjpsi, ← AddChar.map_add_eq_mul]; congr 1; ring

lemma modcount (L q : ℕ) (hq : 0 < q) : (((range L ×ˢ range L).filter (fun p : ℕ × ℕ => (p.1 : ZMod q) = p.2)).card : ℝ) ≤ L * (L / q + 1) := by
  have h1 : ∀ v ∈ range L, ((range L).filter (fun u : ℕ => (u : ZMod q) = v)).card ≤ L / q + 1 := by
    intro v _
    have := Nat.count_modEq_card L hq v
    have e : ((range L).filter (fun u : ℕ => (u : ZMod q) = v)).card = Nat.count (· ≡ v [MOD q]) L := by
      rw [Nat.count_eq_card_filter_range]; congr 1
      ext u; simp only [mem_filter, ZMod.natCast_eq_natCast_iff]
    rw [e, this]; split_ifs <;> omega
  have h2 : ((range L ×ˢ range L).filter (fun p : ℕ × ℕ => (p.1 : ZMod q) = p.2)).card = ∑ v ∈ range L, ((range L).filter (fun u : ℕ => (u : ZMod q) = v)).card := by
    simp only [card_filter]; rw [sum_product_right]
  rw [h2]
  have h3 : ∑ v ∈ range L, ((range L).filter (fun u : ℕ => (u : ZMod q) = v)).card ≤ L * (L / q + 1) := by
    calc _ ≤ ∑ v ∈ range L, (L / q + 1) := sum_le_sum h1
      _ = _ := by simp
  have h4 : ((L / q : ℕ):ℝ) ≤ L / q := Nat.cast_div_le
  calc _ ≤ ((L * (L / q + 1) : ℕ):ℝ) := by exact_mod_cast h3
    _ = (L:ℝ) * (((L / q : ℕ):ℝ) + 1) := by push_cast; rfl
    _ ≤ _ := by gcongr

lemma SS_sub (L q : ℕ) (hq : q ∣ k) : ∑ h ∈ univ.filter (fun h : ZMod k => (q : ZMod k) * h = 0), ‖SS k L h‖ ^ 2 ≤ (L:ℝ) ^ 2 + q * L := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq (NeZero.pos k)
  have e : (((∑ h ∈ univ.filter (fun h : ZMod k => (q : ZMod k) * h = 0), ‖SS k L h‖ ^ 2) * k : ℝ) : ℂ)
      = (((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) + q * p.2 = 0)).card * k := by
    rw [fcount k]
    simp_rw [sum_product (range L ×ˢ range L)]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, sum_filter, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    have : ∀ p : ℕ × ℕ, ∑ w : ZMod k, ZMod.stdAddChar (N := k) (h * (((p.1 : ZMod k) - p.2) + q * w)) = ZMod.stdAddChar (N := k) (h * ((p.1 : ZMod k) - p.2)) * (if (q:ZMod k) * h = 0 then (k:ℂ) else 0) := by
      intro p
      rw [← orth k, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [this, ← sum_mul]
    rw [← SS_sq]
    split_ifs <;> simp
  have e2 : (∑ h ∈ univ.filter (fun h : ZMod k => (q : ZMod k) * h = 0), ‖SS k L h‖ ^ 2) = (((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) + q * p.2 = 0)).card := by
    have : (∑ h ∈ univ.filter (fun h : ZMod k => (q : ZMod k) * h = 0), ‖SS k L h‖ ^ 2) * k = (((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) + q * p.2 = 0)).card * (k:ℝ) := by
      exact_mod_cast e
    exact mul_right_cancel₀ hk0 this
  rw [e2]
  have h3 : (((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) + q * p.2 = 0)).card ≤ q * ((range L ×ˢ range L).filter (fun p : ℕ × ℕ => (p.1 : ZMod q) = p.2)).card := by
    rw [card_filter, sum_product, card_filter, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← card_filter]
    by_cases hp : (p.1 : ZMod q) = p.2
    · rw [if_pos hp, mul_one]
      refine le_trans (card_le_card ?_) (ker_card k q hq (-((p.1 : ZMod k) - p.2)))
      intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
      linear_combination hw
    · rw [if_neg hp, mul_zero, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      apply hp
      have := congrArg (ZMod.castHom hq (ZMod q)) hw
      simp only [map_add, map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, map_zero] at this
      exact sub_eq_zero.1 this
  have h4 := modcount L q hq0
  have hqr : (0:ℝ) < q := by exact_mod_cast hq0
  calc _ ≤ (q:ℝ) * ((range L ×ˢ range L).filter (fun p : ℕ × ℕ => (p.1 : ZMod q) = p.2)).card := by exact_mod_cast h3
    _ ≤ q * (L * (L / q + 1)) := mul_le_mul_of_nonneg_left h4 hqr.le
    _ = _ := by field_simp

lemma Wbound (L : ℕ) (a : ZMod k) (ha : a * a = 1) :
    ((((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) - a * p.2 ^ 2 = 0)).card : ℝ)
     ≤ ∑ q ∈ k.divisors, Real.sqrt (2 / q) * ((L:ℝ) ^ 2 + q * L) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  set W := (((range L ×ˢ range L) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) - a * p.2 ^ 2 = 0)).card with hW
  have e : (W:ℂ) * k = ∑ h : ZMod k, ((‖SS k L h‖ ^ 2 : ℝ) : ℂ) * GG k (-(h * a)) := by
    rw [hW, fcount k]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_product, SS_sq, GG, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hord : ∀ h : ZMod k, addOrderOf (-(h * a)) = addOrderOf h := by
    intro h
    rw [addOrderOf_neg]
    refine Nat.dvd_antisymm ?_ ?_
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, zero_mul]
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
      have h1 : (addOrderOf (h * a) : ZMod k) * (h * a) = 0 := by rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
      linear_combination a * h1 - (addOrderOf (h * a) : ZMod k) * h * ha
  have h1 : (W:ℝ) * k ≤ ∑ h : ZMod k, ‖SS k L h‖ ^ 2 * (k * Real.sqrt (2 / addOrderOf h)) := by
    have : (W:ℝ) * k = ‖(W:ℂ) * k‖ := by simp
    rw [this, e]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
    rw [norm_mul]
    have := gauss_le k (-(h * a))
    rw [hord] at this
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  have h2 : ∑ h : ZMod k, ‖SS k L h‖ ^ 2 * (k * Real.sqrt (2 / addOrderOf h)) ≤ ∑ q ∈ k.divisors, k * (Real.sqrt (2 / q) * ((L:ℝ) ^ 2 + q * L)) := by
    have hm : ∀ h ∈ (univ : Finset (ZMod k)), addOrderOf h ∈ k.divisors := by
      intro h _
      rw [Nat.mem_divisors]
      refine ⟨?_, NeZero.ne k⟩
      have := addOrderOf_dvd_card (x := h); rwa [ZMod.card] at this
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun q hq => ?_
    have hqk := (Nat.mem_divisors.1 hq).1
    calc ∑ h ∈ univ.filter (fun h : ZMod k => addOrderOf h = q), ‖SS k L h‖ ^ 2 * (k * Real.sqrt (2 / addOrderOf h))
        = (k * Real.sqrt (2 / q)) * ∑ h ∈ univ.filter (fun h : ZMod k => addOrderOf h = q), ‖SS k L h‖ ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun h hh => ?_
          rw [(mem_filter.1 hh).2]; ring
      _ ≤ (k * Real.sqrt (2 / q)) * ∑ h ∈ univ.filter (fun h : ZMod k => (q : ZMod k) * h = 0), ‖SS k L h‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
          intro h hh
          simp only [mem_filter, mem_univ, true_and] at hh ⊢
          rw [← hh, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
      _ ≤ (k * Real.sqrt (2 / q)) * ((L:ℝ) ^ 2 + q * L) := mul_le_mul_of_nonneg_left (SS_sub k L q hqk) (by positivity)
      _ = _ := by ring
  rw [← mul_sum] at h2
  have := h1.trans h2
  rw [mul_comm] at this
  exact le_of_mul_le_mul_left this hk0

/-- The number of solutions of m y ^ 2 = a with 1 ≤ m ≤ M. -/
noncomputable def RR (M : ℕ) (a : ZMod k) : ℕ :=
  ((Icc 1 M ×ˢ (univ : Finset (ZMod k))).filter (fun p => (p.1 : ZMod k) * p.2 ^ 2 = a)).card

noncomputable def sg (k : ℕ) : ℝ := ∑ q ∈ k.divisors, 1 / Real.sqrt q

lemma Rbound (M : ℕ) (a : ZMod k) (ha : a * a = 1) :
    (RR k M a : ℝ) ≤ 6 * M * sg k + 3 * Real.sqrt k * k.divisors.card := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have : RR k 0 a = 0 := by unfold RR; simp
    rw [this]
    have : 0 ≤ sg k := sum_nonneg fun _ _ => by positivity
    push_cast; positivity
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : RR k M a * M ≤ (((range (2*M) ×ˢ range (2*M)) ×ˢ (univ : Finset (ZMod k))).filter (fun p => ((p.1.1 : ZMod k) - p.1.2) - a * p.2 ^ 2 = 0)).card := by
    unfold RR
    rw [← card_range M, ← card_product, card_range]
    refine card_le_card_of_injOn (fun p => ((p.1.1 + p.2, p.2), a * p.1.1 * p.1.2)) ?_ ?_
    · rintro ⟨⟨m, y⟩, j⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_product, mem_Icc, mem_univ, and_true, true_and, mem_range] at hp ⊢
      obtain ⟨⟨⟨hm1, hm2⟩, hy⟩, hj⟩ := hp
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      linear_combination (-(a ^ 3 * (m : ZMod k))) * hy - (m : ZMod k) * (a * a + 1) * ha
    · rintro ⟨⟨m, y⟩, j⟩ hp ⟨⟨m', y'⟩, j'⟩ hp' he
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_product, mem_Icc, mem_univ, and_true, true_and, mem_range] at hp hp'
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨he1, he2⟩, he3⟩ := he
      subst he2
      have hmm : m = m' := by omega
      subst hmm
      have : y = y' := by
        have a1 : y * (a * m * y) = 1 := by linear_combination a * hp.1.2 + ha
        have a2 : y' * (a * m * y') = 1 := by linear_combination a * hp'.1.2 + ha
        rw [he3] at a1
        linear_combination (-y) * a2 + y' * a1
      rw [this]
  have h2 := Wbound k (2*M) a ha
  have h3 : ∑ q ∈ k.divisors, Real.sqrt (2 / q) * (((2*M : ℕ):ℝ) ^ 2 + q * (2*M : ℕ)) ≤ M * (6 * M * sg k + 3 * Real.sqrt k * k.divisors.card) := by
    have : M * (6 * M * sg k + 3 * Real.sqrt k * k.divisors.card) = ∑ q ∈ k.divisors, M * (6 * M * (1 / Real.sqrt q) + 3 * Real.sqrt k) := by
      unfold sg; rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    rw [this]
    refine sum_le_sum fun q hq => ?_
    have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_mem_divisors hq
    have hqk : (q:ℝ) ≤ k := by exact_mod_cast Nat.divisor_le hq
    have hs2 : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
    have hs3 : Real.sqrt q ≤ Real.sqrt k := Real.sqrt_le_sqrt hqk
    rw [Real.sqrt_div (by norm_num)]
    push_cast
    have e1 : Real.sqrt 2 / Real.sqrt q * ((2 * (M:ℝ)) ^ 2 + q * (2 * M)) = M * (4 * M * Real.sqrt 2 * (1 / Real.sqrt q) + 2 * Real.sqrt 2 * Real.sqrt q) := by
      have : (q:ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
      field_simp
      rw [Real.sq_sqrt hq0.le]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hMr.le
    have i1 : 4 * M * Real.sqrt 2 * (1 / Real.sqrt q) ≤ 6 * M * (1 / Real.sqrt q) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    have i2 : 2 * Real.sqrt 2 * Real.sqrt q ≤ 3 * Real.sqrt k := by
      have := Real.sqrt_nonneg 2
      nlinarith
    linarith
  have h4 : (RR k M a : ℝ) * M ≤ M * (6 * M * sg k + 3 * Real.sqrt k * k.divisors.card) := by
    refine le_trans ?_ (h2.trans h3)
    exact_mod_cast h1
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hMr

end gauss
/-! ### elementary counting -/

lemma cls (S : Finset ℕ) (a T q : ℕ) (hq : 0 < q) (hS : ∀ x ∈ S, a < x ∧ x ≤ a + T)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (q:ℤ) ∣ (x:ℤ) - y) : S.card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  refine card_le_card_of_injOn (fun x => (x - a - 1) / q) ?_ ?_
  · intro x hx
    have := hS x hx
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy he
    simp only at he
    have h1 := hS x hx
    have h2 := hS y hy
    have h3 := Nat.div_add_mod (x - a - 1) q
    have h4 := Nat.div_add_mod (y - a - 1) q
    have h5 := Nat.mod_lt (x - a - 1) hq
    have h6 := Nat.mod_lt (y - a - 1) hq
    rw [he] at h3
    have h7 : |(x:ℤ) - y| < q := by rw [abs_lt]; constructor <;> omega
    have h8 := Int.eq_zero_of_abs_lt_dvd (hc x hx y hy) h7
    omega

lemma dvd_diff (q k k' n s : ℤ) (hs : s * s = 1) (h : q ∣ k * n + s) (h' : q ∣ k' * n + s) : q ∣ k - k' := by
  have : k - k' = s * ((k * n + s) * (k - k') - k * ((k * n + s) - (k' * n + s))) := by linear_combination (-(k - k')) * hs
  rw [this]
  exact Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_left (dvd_sub h h') _)) _

lemma inv_sq_sum (a : ℕ) (ha : 1 ≤ a) (b : ℕ) : ∑ x ∈ Ioc a b, 1 / (x:ℝ) ^ 2 ≤ 1 / (a:ℝ) := by
  have har : (0:ℝ) < a := by exact_mod_cast ha
  rcases le_total b a with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  · have : ∑ x ∈ Ioc a b, 1 / (x:ℝ) ^ 2 ≤ 1 / (a:ℝ) - 1 / (b:ℝ) := by
      induction b, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp)]
        have hbr : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have : 1 / ((b + 1 : ℕ):ℝ) ^ 2 ≤ 1 / (b:ℝ) - 1 / ((b + 1 : ℕ):ℝ) := by
          push_cast
          rw [div_sub_div _ _ hbr.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have h2 : (0:ℝ) ≤ 1 / (b:ℝ) := by positivity
    linarith

lemma prime_sq_sum (j : ℕ) : ∑ p ∈ (Icc 1 (2 * j + 4)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 1/2 - 1 / (4 * (j:ℝ) + 8) := by
  induction j with
  | zero =>
    have : (Icc 1 (2 * 0 + 4)).filter Nat.Prime = {2, 3} := by decide +kernel
    rw [this]; norm_num
  | succ j ih =>
    have e : (Icc 1 (2 * (j + 1) + 4)).filter Nat.Prime ⊆ insert (2 * j + 5) ((Icc 1 (2 * j + 4)).filter Nat.Prime) := by
      intro p hp
      simp only [mem_filter, mem_Icc, mem_insert] at hp ⊢
      by_cases h : p = 2 * j + 5
      · exact Or.inl h
      · refine Or.inr ⟨⟨hp.1.1, ?_⟩, hp.2⟩
        rcases hp.2.eq_two_or_odd with h2 | h2 <;> omega
    calc _ ≤ ∑ p ∈ insert (2 * j + 5) ((Icc 1 (2 * j + 4)).filter Nat.Prime), 1 / (p:ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg e fun _ _ _ => by positivity
      _ = 1 / ((2 * j + 5 : ℕ):ℝ) ^ 2 + ∑ p ∈ (Icc 1 (2 * j + 4)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 := by
          rw [sum_insert]; simp only [mem_filter, mem_Icc, not_and]; omega
      _ ≤ _ := by
          have : 1 / ((2 * j + 5 : ℕ):ℝ) ^ 2 ≤ 1 / (4 * (j:ℝ) + 8) - 1 / (4 * ((j + 1 : ℕ):ℝ) + 8) := by
            push_cast
            rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
            have : (0:ℝ) ≤ j := by positivity
            nlinarith
          linarith

lemma prime_sq_sum' (z : ℕ) : ∑ p ∈ (Icc 1 z).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ (1:ℝ)/2 := by
  have h := prime_sq_sum z
  have : (0:ℝ) ≤ 1 / (4 * (z:ℝ) + 8) := by positivity
  refine le_trans (b := ∑ p ∈ (Icc 1 (2 * z + 4)).filter Nat.Prime, 1 / (p:ℝ) ^ 2) (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by linarith)
  exact filter_subset_filter _ (Icc_subset_Icc_right (by omega))

/-- All small multipliers fail. -/
def bad (s : ℤ) (T n : ℕ) : Prop := ∀ k ∈ Icc 1 T, ∃ p : ℕ, p.Prime ∧ ((p:ℤ) ^ 2 ∣ (k:ℤ) * n + s)

open Classical in
noncomputable def XP (s : ℤ) (T z U n : ℕ) : ℕ :=
  ((Icc 1 T ×ˢ Ioc z U).filter (fun p : ℕ × ℕ => p.2.Prime ∧ ((p.2:ℤ) ^ 2 ∣ (p.1:ℤ) * n + s))).card

lemma card_k (s : ℤ) (hs : s * s = 1) (T n x : ℕ) (hx : 0 < x) :
    ((Icc 1 T).filter (fun k : ℕ => (x:ℤ) ^ 2 ∣ (k:ℤ) * n + s)).card ≤ T / x ^ 2 + 1 := by
  refine cls _ 0 T _ (by positivity) ?_ ?_
  · intro k hk; simp only [mem_filter, mem_Icc] at hk; omega
  · intro k hk k' hk'
    simp only [mem_filter] at hk hk'
    push_cast
    exact dvd_diff _ _ _ _ _ hs hk.2 hk'.2

lemma card_n (s : ℤ) (hs : s * s = 1) (N k x : ℕ) (hx : 0 < x) :
    ((Icc 1 N).filter (fun n : ℕ => (x:ℤ) ^ 2 ∣ (k:ℤ) * n + s)).card ≤ N / x ^ 2 + 1 := by
  refine cls _ 0 N _ (by positivity) ?_ ?_
  · intro k hk; simp only [mem_filter, mem_Icc] at hk; omega
  · intro n hn n' hn'
    simp only [mem_filter] at hn hn'
    push_cast
    refine dvd_diff _ _ _ (k:ℤ) _ hs ?_ ?_
    · rw [mul_comm]; exact hn.2
    · rw [mul_comm]; exact hn'.2

lemma val_pos (s : ℤ) (hs : s = 1 ∨ s = -1) (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) : 1 ≤ (k:ℤ) * n + s ∧ (k:ℤ) * n + s ≤ k * n + 1 := by
  have : (2:ℤ) ≤ k * n := by exact_mod_cast (by nlinarith : 2 ≤ k * n)
  rcases hs with h | h <;> subst h <;> constructor <;> linarith

lemma sq_one (s : ℤ) (hs : s = 1 ∨ s = -1) : s * s = 1 := by rcases hs with h | h <;> subst h <;> norm_num

lemma bad_XP (s : ℤ) (hs : s = 1 ∨ s = -1) (T z U n : ℕ) (hn : 2 ≤ n) (hz : 4 * z.primeCounting ≤ T) (hU : T * n + 1 ≤ U)
    (hb : bad s T n) : (T:ℝ) / 4 ≤ XP s T z U n := by
  classical
  have hs1 := sq_one s hs
  have hsub : Icc 1 T ⊆ ((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s)) ∪
      ((Icc 1 T ×ˢ Ioc z U).filter (fun p : ℕ × ℕ => p.2.Prime ∧ ((p.2:ℤ) ^ 2 ∣ (p.1:ℤ) * n + s))).image Prod.fst := by
    intro k hk
    obtain ⟨p, hp, hd⟩ := hb k hk
    rw [mem_union]
    by_cases h : p ≤ z
    · left; rw [mem_biUnion]
      exact ⟨p, mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, h⟩, hp⟩, mem_filter.2 ⟨hk, hd⟩⟩
    · right; rw [mem_image]
      have hv := val_pos s hs n k hn (mem_Icc.1 hk).1
      have h1 : (p:ℤ) ^ 2 ≤ k * n + s := Int.le_of_dvd (by linarith) hd
      have h2 : (p:ℤ) ≤ (p:ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero p
      have h3 : (p:ℤ) ≤ k * n + 1 := by linarith
      have h4 : p ≤ k * n + 1 := by exact_mod_cast h3
      have h5 : k * n ≤ T * n := Nat.mul_le_mul_right _ (mem_Icc.1 hk).2
      exact ⟨(k, p), mem_filter.2 ⟨mem_product.2 ⟨hk, mem_Ioc.2 ⟨not_le.1 h, by omega⟩⟩, hp, hd⟩, rfl⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 := card_union_le (((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))) (((Icc 1 T ×ˢ Ioc z U).filter (fun p : ℕ × ℕ => p.2.Prime ∧ ((p.2:ℤ) ^ 2 ∣ (p.1:ℤ) * n + s))).image Prod.fst)
  have h3 : (((Icc 1 T ×ˢ Ioc z U).filter (fun p : ℕ × ℕ => p.2.Prime ∧ ((p.2:ℤ) ^ 2 ∣ (p.1:ℤ) * n + s))).image Prod.fst).card ≤ XP s T z U n := by
    unfold XP; convert card_image_le
  have h4 : ((((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))).card : ℝ) ≤ T / 2 + T / 4 := by
    have a1 : (((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))).card ≤ ∑ p ∈ (Icc 1 z).filter Nat.Prime, (T / p ^ 2 + 1) :=
      card_biUnion_le.trans (sum_le_sum fun p hp => card_k s hs1 T n p (mem_filter.1 hp).2.pos)
    have a2 : (((∑ p ∈ (Icc 1 z).filter Nat.Prime, (T / p ^ 2 + 1) : ℕ)):ℝ) ≤ ∑ p ∈ (Icc 1 z).filter Nat.Prime, (T * (1 / (p:ℝ) ^ 2) + 1) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p _ => ?_
      have : ((T / p ^ 2 : ℕ):ℝ) ≤ T / ((p ^ 2 : ℕ):ℝ) := Nat.cast_div_le
      push_cast at this ⊢
      rw [mul_one_div]; linarith
    rw [sum_add_distrib (f := fun p : ℕ => (T:ℝ) * (1 / (p:ℝ) ^ 2)), ← mul_sum, sum_const, nsmul_one] at a2
    have a3 := prime_sq_sum' z
    have a4 : ((Icc 1 z).filter Nat.Prime).card = z.primeCounting := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1; ext p; simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨b.one_lt.le, by omega⟩, b⟩
    rw [a4] at a2
    have a5 : (4:ℝ) * z.primeCounting ≤ T := by exact_mod_cast hz
    have a6 : (T:ℝ) * ∑ p ∈ (Icc 1 z).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ T * (1/2) := mul_le_mul_of_nonneg_left a3 (by positivity)
    have a7 : ((((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))).card : ℝ) ≤ ((∑ p ∈ (Icc 1 z).filter Nat.Prime, (T / p ^ 2 + 1) : ℕ):ℝ) := by exact_mod_cast a1
    linarith
  have h5 : (T:ℝ) ≤ (((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))).card + XP s T z U n := by
    exact_mod_cast (by omega : T ≤ (((Icc 1 z).filter Nat.Prime).biUnion (fun p => (Icc 1 T).filter (fun k : ℕ => (p:ℤ) ^ 2 ∣ (k:ℤ) * n + s))).card + XP s T z U n)
  linarith

/-! ### triples -/

noncomputable def Tr (s : ℤ) (N T a b : ℕ) : ℕ :=
  ((Icc 2 N ×ˢ Icc 1 T ×ˢ Ioc a b).filter (fun p : ℕ × ℕ × ℕ => (p.2.2:ℤ) ^ 2 ∣ (p.2.1:ℤ) * p.1 + s)).card

noncomputable def TrP (s : ℤ) (N T a b : ℕ) : ℕ :=
  ((Icc 2 N ×ˢ Icc 1 T ×ˢ Ioc a b).filter (fun p : ℕ × ℕ × ℕ => p.2.2.Prime ∧ (p.2.2:ℤ) ^ 2 ∣ (p.2.1:ℤ) * p.1 + s)).card

lemma TrP_le (s : ℤ) (N T a b : ℕ) : TrP s N T a b ≤ Tr s N T a b :=
  card_le_card fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩

lemma TrP_split (s : ℤ) (N T a b c : ℕ) : TrP s N T a c ≤ TrP s N T a b + TrP s N T b c := by
  unfold TrP
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
  intro p hp
  simp only [mem_filter, mem_product, mem_Ioc, mem_union] at hp ⊢
  by_cases h : p.2.2 ≤ b
  · left; exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, h⟩, hp.2⟩
  · right; exact ⟨⟨hp.1.1, hp.1.2.1, not_le.1 h, hp.1.2.2.2⟩, hp.2⟩

lemma Tr_split (s : ℤ) (N T a b c : ℕ) : Tr s N T a c ≤ Tr s N T a b + Tr s N T b c := by
  unfold Tr
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
  intro p hp
  simp only [mem_filter, mem_product, mem_Ioc, mem_union] at hp ⊢
  by_cases h : p.2.2 ≤ b
  · left; exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, h⟩, hp.2⟩
  · right; exact ⟨⟨hp.1.1, hp.1.2.1, not_le.1 h, hp.1.2.2.2⟩, hp.2⟩

lemma TrP_sum (s : ℤ) (N T z U : ℕ) : TrP s N T z U = ∑ n ∈ Icc 2 N, XP s T z U n := by
  classical
  unfold TrP XP
  rw [card_filter, sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [← card_filter]

/-- Primes whose square is at most N. -/
lemma TrP_small (s : ℤ) (hs : s * s = 1) (N T z Y : ℕ) (hY : Y ^ 2 ≤ N) :
    (TrP s N T z Y : ℝ) ≤ 2 * N * T * ∑ p ∈ (Ioc z Y).filter Nat.Prime, 1 / (p:ℝ) ^ 2 := by
  have h1 : TrP s N T z Y ≤ ∑ k ∈ Icc 1 T, ∑ p ∈ (Ioc z Y).filter Nat.Prime, (N / p ^ 2 + 1) := by
    unfold TrP
    rw [card_filter, sum_product, sum_comm, sum_product]
    refine sum_le_sum fun k _ => ?_
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split_ifs with h
    · refine le_trans ?_ (card_n s hs N k p h.pos)
      rw [card_filter]
      simp only [h, true_and]
      refine sum_le_sum_of_subset (Icc_subset_Icc_left (by norm_num))
    · simp [h]
  have h2 : ((∑ k ∈ Icc 1 T, ∑ p ∈ (Ioc z Y).filter Nat.Prime, (N / p ^ 2 + 1) : ℕ):ℝ) ≤ T * ∑ p ∈ (Ioc z Y).filter Nat.Prime, 2 * N * (1 / (p:ℝ) ^ 2) := by
    rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    have hp0 : 0 < p := hp.2.pos
    have a1 : ((N / p ^ 2 : ℕ):ℝ) ≤ N / ((p ^ 2 : ℕ):ℝ) := Nat.cast_div_le
    have a2 : (1:ℝ) ≤ N / ((p ^ 2 : ℕ):ℝ) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (Nat.pow_le_pow_left hp.1.2 2).trans hY
    push_cast at a1 a2 ⊢
    rw [mul_one_div, mul_div_assoc]; linarith
  calc _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2
    _ = _ := by rw [← mul_sum]; ring

/-- Divisor bound for large x. -/
lemma Tr_large (s : ℤ) (hs : s = 1 ∨ s = -1) (N T P U : ℕ) (hP : 1 ≤ P) (D : ℝ)
    (hD : ∀ v, 1 ≤ v → v ≤ N * T → (v.divisors.card : ℝ) ≤ D) (hN : 1 ≤ N) (hT : 1 ≤ T) :
    (Tr s N T P U : ℝ) ≤ 2 * D * N * T / P := by
  have hs1 := sq_one s hs
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 1 le_rfl (by nlinarith))
  have hNT : 1 ≤ N * T := by nlinarith
  have fib : ∀ x ∈ Ioc P U, (((Icc 2 N ×ˢ Icc 1 T).filter (fun p : ℕ × ℕ => (x:ℤ) ^ 2 ∣ (p.2:ℤ) * p.1 + s)).card : ℝ) ≤ 2 * D * N * T * (1 / (x:ℝ)^2) := by
    intro x hx
    rw [mem_Ioc] at hx
    have hx0 : 0 < x := by omega
    set S := (Icc 2 N ×ˢ Icc 1 T).filter (fun p : ℕ × ℕ => (x:ℤ) ^ 2 ∣ (p.2:ℤ) * p.1 + s) with hS
    set V := (Icc 1 (2 * (N * T) / x ^ 2)) with hV
    have hmaps : ∀ p ∈ S, (((p.2:ℤ) * p.1 + s) / (x:ℤ) ^ 2).toNat ∈ V := by
      intro p hp
      simp only [hS, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, m, hm⟩ := hp
      obtain ⟨v1, v2⟩ := val_pos s hs p.1 p.2 h1 h3
      have hx2 : (0:ℤ) < (x:ℤ) ^ 2 := by positivity
      rw [hm, Int.mul_ediv_cancel_left _ hx2.ne']
      have hm1 : 1 ≤ m := by
        by_contra hc; have : m ≤ 0 := by omega
        nlinarith
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
      rw [Int.toNat_natCast, hV, mem_Icc]
      refine ⟨by exact_mod_cast hm1, ?_⟩
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : p.2 * p.1 ≤ N * T := by rw [mul_comm]; exact Nat.mul_le_mul h2 h4
      have h6 : (x:ℤ) ^ 2 * (m':ℤ) ≤ (p.2 * p.1 : ℕ) + 1 := by push_cast; linarith
      have h7 : x ^ 2 * m' ≤ p.2 * p.1 + 1 := by exact_mod_cast h6
      rw [mul_comm]; omega
    have hfib : ∀ m ∈ V, ((S.filter (fun p => (((p.2:ℤ) * p.1 + s) / (x:ℤ) ^ 2).toNat = m)).card : ℝ) ≤ D := by
      intro m hm
      rcases (S.filter (fun p => (((p.2:ℤ) * p.1 + s) / (x:ℤ) ^ 2).toNat = m)).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
      · rw [he]; simpa using hD0
      have val : ∀ p ∈ S.filter (fun p => (((p.2:ℤ) * p.1 + s) / (x:ℤ) ^ 2).toNat = m), (p.2:ℤ) * p.1 + s = (x:ℤ)^2 * m ∧ (2 ≤ p.1 ∧ p.1 ≤ N) ∧ 1 ≤ p.2 ∧ p.2 ≤ T := by
        intro p hp
        simp only [hS, mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨h12, h34⟩, m', hm'⟩, he⟩ := hp
        obtain ⟨v1, v2⟩ := val_pos s hs p.1 p.2 h12.1 h34.1
        have hx2 : (0:ℤ) < (x:ℤ) ^ 2 := by positivity
        rw [hm', Int.mul_ediv_cancel_left _ hx2.ne'] at he
        have : 0 ≤ m' := by
          by_contra hc; have : m' < 0 := by omega
          nlinarith
        refine ⟨?_, h12, h34⟩
        rw [hm', ← he, Int.toNat_of_nonneg this]
      obtain ⟨e0, b1, b2⟩ := val p0 hp0
      have hv1 : 1 ≤ p0.2 * p0.1 := Nat.mul_pos (by omega) (by omega)
      have hv2 : p0.2 * p0.1 ≤ N * T := by rw [mul_comm]; exact Nat.mul_le_mul b1.2 b2.2
      refine le_trans ?_ (hD _ hv1 hv2)
      norm_cast
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨e, c1, c2⟩ := val p hp
        have : (p.2:ℤ) * p.1 = p0.2 * p0.1 := by linarith
        have : p.2 * p.1 = p0.2 * p0.1 := by exact_mod_cast this
        rw [mem_coe, Nat.mem_divisors]
        exact ⟨⟨p.2, by rw [← this, mul_comm]⟩, by omega⟩
      · intro p hp q hq he
        obtain ⟨e, c1, c2⟩ := val p hp
        obtain ⟨e', c1', c2'⟩ := val q hq
        have : (p.2:ℤ) * p.1 = q.2 * q.1 := by linarith
        have : p.2 * p.1 = q.2 * q.1 := by exact_mod_cast this
        replace he : p.1 = q.1 := he
        rw [he] at this
        exact Prod.ext he (Nat.eq_of_mul_eq_mul_right (by omega) this)
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    have hVc : (V.card : ℝ) ≤ 2 * (N * T) / (x:ℝ)^2 := by
      rw [hV, Nat.card_Icc, Nat.add_sub_cancel]
      have : ((2 * (N * T) / x ^ 2 : ℕ):ℝ) ≤ ((2 * (N * T) : ℕ):ℝ) / ((x ^ 2 : ℕ):ℝ) := Nat.cast_div_le
      push_cast at this; exact this
    calc _ ≤ ∑ m ∈ V, D := sum_le_sum hfib
      _ = V.card * D := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (N * T) / (x:ℝ)^2 * D := mul_le_mul_of_nonneg_right hVc hD0
      _ = _ := by ring
  have h1 : Tr s N T P U = ∑ x ∈ Ioc P U, ((Icc 2 N ×ˢ Icc 1 T).filter (fun p : ℕ × ℕ => (x:ℤ) ^ 2 ∣ (p.2:ℤ) * p.1 + s)).card := by
    unfold Tr
    simp only [card_filter, sum_product]
    rw [sum_congr rfl fun n _ => sum_comm, sum_comm]
  rw [h1, Nat.cast_sum]
  refine (sum_le_sum fib).trans ?_
  rw [← mul_sum]
  calc _ ≤ 2 * D * N * T * (1 / (P:ℝ)) := mul_le_mul_of_nonneg_left (inv_sq_sum P hP U) (by positivity)
    _ = _ := by ring
/-! ### the window and the pointwise bound -/

lemma quot (s : ℤ) (hs : s = 1 ∨ s = -1) (n k x : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (h : (x:ℤ) ^ 2 ∣ (k:ℤ) * n + s) :
    ∃ m : ℕ, 1 ≤ m ∧ (k:ℤ) * n + s = m * (x:ℤ) ^ 2 ∧ m * x ^ 2 ≤ k * n + 1 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨v1, v2⟩ := val_pos s hs n k hn hk
  have hm1 : 1 ≤ m := by
    by_contra hc; have : m ≤ 0 := by omega
    nlinarith [sq_nonneg (x:ℤ)]
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  refine ⟨m', by exact_mod_cast hm1, by rw [hm, mul_comm], ?_⟩
  have : (m' * x ^ 2 : ℤ) ≤ k * n + 1 := by rw [hm] at v2; linarith
  exact_mod_cast this

noncomputable def qq (s : ℤ) (n k x : ℕ) : ℕ := (((k:ℤ) * n + s) / (x:ℤ) ^ 2).toNat

lemma qq_spec (s : ℤ) (hs : s = 1 ∨ s = -1) (n k x : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hx : 1 ≤ x) (h : (x:ℤ) ^ 2 ∣ (k:ℤ) * n + s) :
    1 ≤ qq s n k x ∧ (k:ℤ) * n + s = qq s n k x * (x:ℤ) ^ 2 ∧ qq s n k x * x ^ 2 ≤ k * n + 1 := by
  obtain ⟨m, h1, h2, h3⟩ := quot s hs n k x hn hk h
  have : qq s n k x = m := by
    unfold qq
    have hx2 : (0:ℤ) < (x:ℤ) ^ 2 := by positivity
    rw [h2, Int.mul_ediv_cancel _ hx2.ne', Int.toNat_natCast]
  rw [this]; exact ⟨h1, h2, h3⟩

lemma window_k (s : ℤ) (hs : s = 1 ∨ s = -1) (N X k : ℕ) (hX : 1 ≤ X) [NeZero k] :
    ((Icc 2 N ×ˢ Ioc X (2 * X)).filter (fun p : ℕ × ℕ => (p.2:ℤ) ^ 2 ∣ (k:ℤ) * p.1 + s)).card ≤ (X / k + 1) * RR k (2 * k * N / X ^ 2) (s : ZMod k) := by
  have hk : 1 ≤ k := NeZero.pos k
  unfold RR
  refine card_le_mul_card_image_of_maps_to (f := fun p : ℕ × ℕ => (qq s p.1 k p.2, (p.2 : ZMod k))) ?_ _ ?_
  · rintro ⟨n, x⟩ hp
    simp only [mem_filter, mem_product, mem_Icc, mem_Ioc] at hp
    obtain ⟨h1, h2, h3⟩ := qq_spec s hs n k x hp.1.1.1 hk (by omega) hp.2
    simp only [mem_filter, mem_product, mem_Icc, mem_univ, and_true]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by positivity)]
      calc qq s n k x * X ^ 2 ≤ qq s n k x * x ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.1.2.1.le 2)
        _ ≤ k * n + 1 := h3
        _ ≤ k * N + 1 := by have := Nat.mul_le_mul_left k hp.1.1.2; omega
        _ ≤ 2 * k * N := by have : 1 ≤ k * N := Nat.mul_pos hk (by omega)
                            rw [mul_assoc]; omega
    · have := congrArg (Int.cast (R := ZMod k)) h2
      push_cast at this
      rw [← this]; simp
  · rintro ⟨m, y⟩ _
    set F := ((Icc 2 N ×ˢ Ioc X (2 * X)).filter (fun p : ℕ × ℕ => (p.2:ℤ) ^ 2 ∣ (k:ℤ) * p.1 + s)).filter (fun p : ℕ × ℕ => (qq s p.1 k p.2, (p.2 : ZMod k)) = (m, y)) with hF
    have hcl : (F.image Prod.snd).card ≤ X / k + 1 := by
      refine cls _ X X k hk ?_ ?_
      · intro x hx
        simp only [hF, mem_image, mem_filter, mem_product, mem_Ioc] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        omega
      · intro x hx x' hx'
        simp only [hF, mem_image, mem_filter, Prod.mk.injEq] at hx hx'
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨p', hp', rfl⟩ := hx'
        have : ((p.2 : ℤ) : ZMod k) = ((p'.2 : ℤ) : ZMod k) := by push_cast; rw [hp.2.2, hp'.2.2]
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
    rw [card_image_of_injOn] at hcl
    · exact hcl
    · rintro ⟨n, x⟩ hp ⟨n', x'⟩ hp' he
      simp only [hF, coe_filter, mem_filter, mem_product, mem_Icc, mem_Ioc, Prod.mk.injEq, Set.mem_ofPred_eq] at hp hp'
      replace he : x = x' := he
      subst he
      obtain ⟨_, h2, _⟩ := qq_spec s hs n k x hp.1.1.1.1 hk (by omega) hp.1.2
      obtain ⟨_, h2', _⟩ := qq_spec s hs n' k x hp'.1.1.1.1 hk (by omega) hp'.1.2
      rw [hp.2.1] at h2; rw [hp'.2.1] at h2'
      have h5 : (k:ℤ) * n = k * n' := by linarith
      have h6 : k * n = k * n' := by exact_mod_cast h5
      rw [Nat.eq_of_mul_eq_mul_left hk h6]

lemma sum32 (T : ℕ) : ∑ q ∈ Icc 1 T, 1 / ((q:ℝ) * Real.sqrt q) ≤ 3 := by
  rcases Nat.eq_zero_or_pos T with h | h
  · subst h; simp
  have : ∑ q ∈ Icc 1 T, 1 / ((q:ℝ) * Real.sqrt q) ≤ 3 - 2 / Real.sqrt T := by
    induction T, h using Nat.le_induction with
    | base => norm_num
    | succ T hT ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
      have hT0 : (0:ℝ) < T := by exact_mod_cast hT
      have ha : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
      have hb : 0 < Real.sqrt ((T + 1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
      have ha2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
      have hb2 : Real.sqrt ((T + 1 : ℕ):ℝ) ^ 2 = T + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have e : (((T + 1 : ℕ)):ℝ) = Real.sqrt ((T + 1 : ℕ):ℝ) ^ 2 := by rw [hb2]; push_cast; ring
      have key : 1 / ((((T + 1 : ℕ)):ℝ) * Real.sqrt ((T + 1 : ℕ):ℝ)) ≤ 2 / Real.sqrt T - 2 / Real.sqrt ((T + 1 : ℕ):ℝ) := by
        set b := Real.sqrt ((T + 1 : ℕ):ℝ)
        set a := Real.sqrt T
        rw [e]
        rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hab : b ^ 2 = a ^ 2 + 1 := by rw [ha2, hb2]
        have hle : a ≤ b := by nlinarith
        have h1 : (b - a) * (b + a) = 1 := by nlinarith
        have h2 : a ≤ 2 * b ^ 2 * (b - a) := by
          have : a * ((b - a) * (b + a)) ≤ 2 * b ^ 2 * (b - a) := by
            have h0 : 0 ≤ b - a := by linarith
            have : a * (b + a) ≤ 2 * b ^ 2 := by nlinarith
            nlinarith
          rw [h1] at this; linarith
        have := mul_le_mul_of_nonneg_left h2 hb.le
        nlinarith
      linarith
  have h2 : (0:ℝ) ≤ 2 / Real.sqrt T := by positivity
  linarith

lemma sum12 (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / Real.sqrt k ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have ha : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((T + 1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt ((T + 1 : ℕ):ℝ) ^ 2 = T + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 1 / Real.sqrt ((T + 1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((T + 1 : ℕ):ℝ) - 2 * Real.sqrt T := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((T + 1 : ℕ):ℝ) - Real.sqrt T)]
    linarith

lemma sum_sg (T : ℕ) : ∑ k ∈ Icc 1 T, sg k ≤ 3 * T := by
  have h1 : ∑ k ∈ Icc 1 T, sg k ≤ ∑ q ∈ Icc 1 T, ((T / q : ℕ):ℝ) * (1 / Real.sqrt q) := by
    have e : ∀ k ∈ Icc 1 T, sg k = ∑ q ∈ Icc 1 T, if q ∣ k then 1 / Real.sqrt q else 0 := by
      intro k hk
      rw [mem_Icc] at hk
      unfold sg
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    rw [sum_congr rfl e, sum_comm]
    refine sum_le_sum fun q hq => ?_
    rw [mem_Icc] at hq
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((Icc 1 T).filter (fun k => q ∣ k)).card = T / q := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]; rfl
    rw [this]
  refine h1.trans ?_
  calc _ ≤ ∑ q ∈ Icc 1 T, (T:ℝ) * (1 / ((q:ℝ) * Real.sqrt q)) := by
        refine sum_le_sum fun q hq => ?_
        rw [mem_Icc] at hq
        have hq0 : (0:ℝ) < q := by exact_mod_cast hq.1
        have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
        have : ((T / q : ℕ):ℝ) ≤ T / q := Nat.cast_div_le
        calc _ ≤ (T:ℝ) / q * (1 / Real.sqrt q) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by field_simp
    _ ≤ _ := by
        rw [← mul_sum, mul_comm (3:ℝ)]
        exact mul_le_mul_of_nonneg_left (sum32 T) (by positivity)

lemma Tr_window (s : ℤ) (hs : s = 1 ∨ s = -1) (N T X : ℕ) (hX : 1 ≤ X) (hTX : T ≤ X) (D : ℝ)
    (hD : ∀ v, 1 ≤ v → v ≤ T → (v.divisors.card : ℝ) ≤ D) :
    (Tr s N T X (2 * X) : ℝ) ≤ 72 * N * T / X + 12 * X * D * Real.sqrt T := by
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hs1 := sq_one s hs
  have h1 : Tr s N T X (2 * X) = ∑ k ∈ Icc 1 T, ((Icc 2 N ×ˢ Ioc X (2 * X)).filter (fun p : ℕ × ℕ => (p.2:ℤ) ^ 2 ∣ (k:ℤ) * p.1 + s)).card := by
    unfold Tr
    simp only [card_filter, sum_product]
    rw [sum_comm]
  rw [h1, Nat.cast_sum]
  have h2 : ∀ k ∈ Icc 1 T, (((Icc 2 N ×ˢ Ioc X (2 * X)).filter (fun p : ℕ × ℕ => (p.2:ℤ) ^ 2 ∣ (k:ℤ) * p.1 + s)).card : ℝ) ≤ 24 * N / X * sg k + 6 * X * D * (1 / Real.sqrt k) := by
    intro k hk
    rw [mem_Icc] at hk
    have : NeZero k := ⟨by omega⟩
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkX : (k:ℝ) ≤ X := by exact_mod_cast hk.2.trans hTX
    have b1 := window_k s hs N X k hX
    have b2 := Rbound k (2 * k * N / X ^ 2) (s : ZMod k) (by rw [← Int.cast_mul, hs1, Int.cast_one])
    have b3 : ((2 * k * N / X ^ 2 : ℕ):ℝ) ≤ 2 * k * N / (X:ℝ)^2 := by
      have : ((2 * k * N / X ^ 2 : ℕ):ℝ) ≤ ((2 * k * N : ℕ):ℝ) / ((X ^ 2 : ℕ):ℝ) := Nat.cast_div_le
      push_cast at this; exact this
    have b4 : ((X / k : ℕ):ℝ) ≤ X / k := Nat.cast_div_le
    have b5 : (1:ℝ) ≤ X / k := by rw [le_div_iff₀ hk0]; linarith
    have hsg : 0 ≤ sg k := sum_nonneg fun _ _ => by positivity
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
    have hDk := hD k hk.1 hk.2
    have c1 : (RR k (2 * k * N / X ^ 2) (s : ZMod k) : ℝ) ≤ 6 * (2 * k * N / (X:ℝ)^2) * sg k + 3 * Real.sqrt k * D := by
      refine b2.trans ?_
      gcongr
    calc _ ≤ (((X / k + 1) * RR k (2 * k * N / X ^ 2) (s : ZMod k) : ℕ):ℝ) := by exact_mod_cast b1
      _ = (((X / k : ℕ):ℝ) + 1) * RR k (2 * k * N / X ^ 2) (s : ZMod k) := by push_cast; ring
      _ ≤ (2 * (X / k)) * (6 * (2 * k * N / (X:ℝ)^2) * sg k + 3 * Real.sqrt k * D) := by
          refine mul_le_mul (by linarith) c1 (by positivity) (by positivity)
      _ = 24 * N / X * sg k + 6 * X * D * (Real.sqrt k / k) := by field_simp; ring
      _ = _ := by rw [Real.sqrt_div_self']
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hD0 : T = 0 ∨ 0 ≤ D := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by positivity) (hD 1 le_rfl h))
  rcases hD0 with h0 | hD0
  · subst h0; simp
  calc _ ≤ 24 * N / X * (3 * T) + 6 * X * D * (2 * Real.sqrt T) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_sg T) (by positivity)) (mul_le_mul_of_nonneg_left (sum12 T) (by positivity))
    _ = _ := by ring

lemma Tr_dyadic (s : ℤ) (hs : s = 1 ∨ s = -1) (N T z : ℕ) (hz : 1 ≤ z) (hTz : T ≤ z) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ v, 1 ≤ v → v ≤ T → (v.divisors.card : ℝ) ≤ D) (J : ℕ) :
    (Tr s N T z (2 ^ J * z) : ℝ) ≤ 144 * N * T / z * (1 - 1 / 2 ^ J) + 12 * (2 ^ J * z) * D * Real.sqrt T := by
  have hzr : (0:ℝ) < z := by exact_mod_cast hz
  induction J with
  | zero =>
    have : Tr s N T z (2 ^ 0 * z) = 0 := by unfold Tr; simp
    rw [this]; norm_num; positivity
  | succ J ih =>
    have h1 := Tr_split s N T z (2 ^ J * z) (2 ^ (J + 1) * z)
    have hX : 1 ≤ 2 ^ J * z := Nat.mul_pos (by positivity) hz
    have h2 := Tr_window s hs N T (2 ^ J * z) hX (hTz.trans (Nat.le_mul_of_pos_left _ (by positivity))) D hD
    rw [show 2 * (2 ^ J * z) = 2 ^ (J + 1) * z by ring] at h2
    have h3 : (Tr s N T z (2 ^ (J+1) * z) : ℝ) ≤ Tr s N T z (2 ^ J * z) + Tr s N T (2 ^ J * z) (2 ^ (J+1) * z) := by exact_mod_cast h1
    push_cast at h2
    refine h3.trans ((add_le_add ih h2).trans (le_of_eq ?_))
    have : (2:ℝ) ^ J ≠ 0 := by positivity
    rw [pow_succ]; field_simp; ring

lemma XP_point (s : ℤ) (hs : s = 1 ∨ s = -1) (T z U n : ℕ) (hn : 2 ≤ n) (hT : T + 1 ≤ n) [NeZero n] (hz : 1 ≤ z) :
    XP s T z U n ≤ RR n ((T * n + 1) / z ^ 2) (s : ZMod n) := by
  classical
  unfold XP RR
  have lt : ∀ k x : ℕ, 1 ≤ k → k ≤ T → (x:ℤ) ^ 2 ∣ (k:ℤ) * n + s → 1 ≤ x → x < n := by
    intro k x hk hkT hd hx
    obtain ⟨h1, h2, h3⟩ := qq_spec s hs n k x hn hk hx hd
    by_contra hc
    push Not at hc
    have a1 : x ^ 2 ≤ k * n + 1 := (Nat.le_mul_of_pos_left _ h1).trans h3
    have a2 : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hc 2
    have a3 : k * n ≤ T * n := Nat.mul_le_mul_right _ hkT
    nlinarith
  refine card_le_card_of_injOn (fun p : ℕ × ℕ => (qq s n p.1 p.2, (p.2 : ZMod n))) ?_ ?_
  · rintro ⟨k, x⟩ hp
    simp only [coe_filter, mem_product, mem_Icc, mem_Ioc, Set.mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := qq_spec s hs n k x hn hp.1.1.1 hp.2.1.one_lt.le hp.2.2
    simp only [coe_filter, mem_product, mem_Icc, mem_univ, and_true, Set.mem_ofPred_eq]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by positivity)]
      calc qq s n k x * z ^ 2 ≤ qq s n k x * x ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.1.2.1.le 2)
        _ ≤ k * n + 1 := h3
        _ ≤ T * n + 1 := by have := Nat.mul_le_mul_right n hp.1.1.2; omega
    · have := congrArg (Int.cast (R := ZMod n)) h2
      push_cast at this
      rw [← this]; simp
  · rintro ⟨k, x⟩ hp ⟨k', x'⟩ hp' he
    simp only [coe_filter, mem_product, mem_Icc, mem_Ioc, Set.mem_ofPred_eq] at hp hp'
    simp only [Prod.mk.injEq] at he
    have l1 := lt k x hp.1.1.1 hp.1.1.2 hp.2.2 hp.2.1.one_lt.le
    have l2 := lt k' x' hp'.1.1.1 hp'.1.1.2 hp'.2.2 hp'.2.1.one_lt.le
    have hx : x = x' := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he.2
      rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at this
    subst hx
    obtain ⟨_, h2, _⟩ := qq_spec s hs n k x hn hp.1.1.1 hp.2.1.one_lt.le hp.2.2
    obtain ⟨_, h2', _⟩ := qq_spec s hs n k' x hn hp'.1.1.1 hp.2.1.one_lt.le hp'.2.2
    rw [he.1] at h2
    have h5 : (k:ℤ) * n = k' * n := by linarith
    have h6 : k * n = k' * n := by exact_mod_cast h5
    rw [Nat.eq_of_mul_eq_mul_right (by omega) h6]
/-! ### choice of the cut -/

lemma pi_ev : ∃ z0 : ℕ, 3 ≤ z0 ∧ ∀ z : ℕ, z0 ≤ z → (z.primeCounting : ℝ) ≤ (5/2) * z / Real.log z := by
  have h := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1/10 by norm_num))
  obtain ⟨z1, hz1⟩ := eventually_atTop.1 h
  refine ⟨max z1 3, le_max_right _ _, fun z hz => ?_⟩
  have h1 := hz1 z ((le_max_left _ _).trans hz)
  have hz3 : (3:ℝ) ≤ z := by exact_mod_cast (le_max_right _ _).trans hz
  rw [Nat.floor_natCast] at h1
  refine h1.trans ?_
  have hl : 0 < Real.log z := Real.log_pos (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_lt_d9
  gcongr
  linarith

lemma prime_tail : ∃ z0 : ℕ, 3 ≤ z0 ∧ ∀ z : ℕ, z0 ≤ z → ∀ Y : ℕ, ∑ p ∈ (Ioc z Y).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 10 / (z * Real.log z) := by
  obtain ⟨z0, h3, hz0⟩ := pi_ev
  refine ⟨z0, h3, fun z hz Y => ?_⟩
  have hz3 : (3:ℝ) ≤ z := by exact_mod_cast h3.trans hz
  have hl : 0 < Real.log z := Real.log_pos (by linarith)
  have key : ∀ J : ℕ, ∑ p ∈ (Ioc z (2 ^ J * z)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 10 / (z * Real.log z) * (1 - 1 / 2 ^ J) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      set x := 2 ^ J * z with hx
      have hzx : z ≤ x := Nat.le_mul_of_pos_left _ (by positivity)
      have hxr : (z:ℝ) ≤ x := by exact_mod_cast hzx
      have hx0 : (0:ℝ) < x := by linarith
      have e : (2:ℕ) ^ (J+1) * z = 2 * x := by rw [hx]; ring
      rw [e]
      have hsub : (Ioc z (2 * x)).filter Nat.Prime ⊆ (Ioc z x).filter Nat.Prime ∪ (Ioc x (2 * x)).filter Nat.Prime := by
        intro p hp
        simp only [mem_filter, mem_Ioc, mem_union] at hp ⊢
        by_cases h : p ≤ x
        · left; exact ⟨⟨hp.1.1, h⟩, hp.2⟩
        · right; exact ⟨⟨not_le.1 h, hp.1.2⟩, hp.2⟩
      have hc : (((Ioc x (2 * x)).filter Nat.Prime).card : ℝ) ≤ (5/2) * (2 * x) / Real.log z := by
        have a1 : ((Ioc x (2 * x)).filter Nat.Prime).card ≤ (2 * x).primeCounting := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          refine card_le_card fun p hp => ?_
          simp only [mem_filter, mem_Ioc, mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        have a2 := hz0 (2 * x) (by omega)
        have a3 : Real.log z ≤ Real.log ((2 * x : ℕ):ℝ) := Real.log_le_log (by linarith) (by push_cast; linarith)
        calc _ ≤ ((2 * x).primeCounting : ℝ) := by exact_mod_cast a1
          _ ≤ _ := a2
          _ ≤ (5/2) * ((2 * x : ℕ):ℝ) / Real.log z := by gcongr
          _ = _ := by push_cast; ring
      have h2 : ∑ p ∈ (Ioc x (2 * x)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 5 / (x * Real.log z) := by
        calc _ ≤ ∑ p ∈ (Ioc x (2 * x)).filter Nat.Prime, 1 / (x:ℝ) ^ 2 := by
              refine sum_le_sum fun p hp => ?_
              simp only [mem_filter, mem_Ioc] at hp
              have : (x:ℝ) ≤ p := by exact_mod_cast hp.1.1.le
              gcongr
          _ = ((Ioc x (2 * x)).filter Nat.Prime).card * (1 / (x:ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (5/2) * (2 * x) / Real.log z * (1 / (x:ℝ) ^ 2) := by gcongr
          _ = _ := by field_simp
      have hxe : (x:ℝ) = 2 ^ J * z := by rw [hx]; push_cast; ring
      calc _ ≤ ∑ p ∈ (Ioc z x).filter Nat.Prime ∪ (Ioc x (2 * x)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ p ∈ (Ioc z x).filter Nat.Prime, 1 / (p:ℝ) ^ 2 + ∑ p ∈ (Ioc x (2 * x)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 := by
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
        _ ≤ 10 / (z * Real.log z) * (1 - 1 / 2 ^ J) + 5 / (x * Real.log z) := add_le_add ih h2
        _ = _ := by
            rw [hxe, pow_succ]
            have : (2:ℝ) ^ J ≠ 0 := by positivity
            have : (z:ℝ) ≠ 0 := by linarith
            field_simp; ring
  have hY : Y ≤ 2 ^ Y * z := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  calc _ ≤ ∑ p ∈ (Ioc z (2 ^ Y * z)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hY)) fun _ _ _ => by positivity
    _ ≤ 10 / (z * Real.log z) * (1 - 1 / 2 ^ Y) := key Y
    _ ≤ 10 / (z * Real.log z) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (0:ℝ) ≤ 1 / 2 ^ Y := by positivity
        linarith
    _ = _ := mul_one _

lemma cut : ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ T : ℕ, T0 ≤ T → ∃ z : ℕ, T ≤ z ∧ 4 * z.primeCounting ≤ T ∧ (z:ℝ) ≤ T * Real.log T ∧
    T * Real.log T / 80 ≤ z ∧ ∀ Y : ℕ, ∑ p ∈ (Ioc z Y).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 800 / (T * Real.log T ^ 2) := by
  obtain ⟨z0, h3, hz0⟩ := pi_ev
  obtain ⟨z1, h31, hz1⟩ := prime_tail
  have hlog : ∀ᶠ T : ℕ in atTop, (80:ℝ) ≤ Real.log T := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 80
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 hlog
  refine ⟨max (max z0 z1) (max T1 3), (le_max_right _ _).trans (le_max_right _ _), fun T hT => ?_⟩
  have hl := hT1 T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
  have hT3 : 3 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have a0 : z0 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have a1 : z1 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTr : (3:ℝ) ≤ T := by exact_mod_cast hT3
  set z := ⌊(T:ℝ) * Real.log T / 40⌋₊ with hz
  have hz2 : (z:ℝ) ≤ T * Real.log T / 40 := Nat.floor_le (by positivity)
  have hz3 : T * Real.log T / 40 - 1 < (z:ℝ) := by have := Nat.lt_floor_add_one ((T:ℝ) * Real.log T / 40); linarith
  have hTz' : (T:ℝ) ≤ z := by nlinarith
  have hTz : T ≤ z := by exact_mod_cast hTz'
  have hlz : Real.log T ≤ Real.log z := Real.log_le_log (by linarith) hTz'
  have hz4 : T * Real.log T / 80 ≤ z := by nlinarith
  refine ⟨z, hTz, ?_, by nlinarith, hz4, fun Y => ?_⟩
  · have h1 := hz0 z (a0.trans hTz)
    have h2 : (5/2) * (z:ℝ) / Real.log z ≤ T / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : (4:ℝ) * z.primeCounting ≤ T := by linarith
    exact_mod_cast this
  · refine (hz1 z (a1.trans hTz) Y).trans ?_
    have hzp : (0:ℝ) < z := by linarith
    have hlzp : 0 < Real.log z := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : T * Real.log T ^ 2 ≤ 80 * (z * Real.log z) := by
      have b1 : T * Real.log T ≤ 80 * z := by linarith
      calc T * Real.log T ^ 2 = T * Real.log T * Real.log T := by ring
        _ ≤ 80 * z * Real.log z := mul_le_mul b1 hlz (by linarith) (by positivity)
        _ = _ := by ring
    linarith

open Classical in
noncomputable def gc (s : ℤ) (n0 N T : ℕ) : ℕ := ((Icc n0 N).filter (fun n => bad s T n)).card

lemma gc_le (s : ℤ) (hs : s = 1 ∨ s = -1) (n0 N T z : ℕ) (hn0 : 2 ≤ n0) (hz : 4 * z.primeCounting ≤ T) :
    (T:ℝ) * gc s n0 N T ≤ 4 * TrP s N T z (N * T + 1) := by
  classical
  rw [TrP_sum, Nat.cast_sum]
  have h1 : (gc s n0 N T : ℝ) * (T / 4) ≤ ∑ n ∈ (Icc n0 N).filter (fun n => bad s T n), (XP s T z (N * T + 1) n : ℝ) := by
    unfold gc
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => ?_
    simp only [mem_filter, mem_Icc] at hn
    refine bad_XP s hs T z _ n (by omega) hz ?_ hn.2
    have := Nat.mul_le_mul_left T hn.1.2
    rw [mul_comm N T]; omega
  have h2 : ∑ n ∈ (Icc n0 N).filter (fun n => bad s T n), (XP s T z (N * T + 1) n : ℝ) ≤ ∑ n ∈ Icc 2 N, (XP s T z (N * T + 1) n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Icc_subset_Icc_left hn0)) fun _ _ _ => by positivity
  linarith

/-- Both regimes before inserting the size of T. -/
lemma regimes : ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n0 N T : ℕ, 2 ≤ n0 → 1 ≤ N → T0 ≤ T → ∀ D : ℝ,
    (∀ v, 1 ≤ v → v ≤ N * T → (v.divisors.card : ℝ) ≤ D) →
    ((T:ℝ) * gc s n0 N T ≤ 6400 * N / Real.log T ^ 2 + 8 * D * N * T / (Nat.sqrt N)) ∧
    (∀ J : ℕ, (T:ℝ) * gc s n0 N T ≤ 46080 * N / Real.log T + 48 * 2 ^ J * (T * Real.log T) * D * Real.sqrt T + 8 * D * N / 2 ^ J) := by
  obtain ⟨T0, h3, hT0⟩ := cut
  refine ⟨T0, h3, fun s hs n0 N T hn0 hN hT D hD => ?_⟩
  obtain ⟨z, hTz, hpi, hzu, hzl, htail⟩ := hT0 T hT
  have hT3 : (3:ℝ) ≤ T := by exact_mod_cast h3.trans hT
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hg := gc_le s hs n0 N T z hn0 hpi
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 1 le_rfl (Nat.mul_pos hN (by omega)))
  constructor
  · have hY : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.2 hN
    have h1 := TrP_split s N T z (Nat.sqrt N) (N * T + 1)
    have h2 := TrP_small s (sq_one s hs) N T z (Nat.sqrt N) (Nat.sqrt_le' N)
    have h4 := TrP_le s N T (Nat.sqrt N) (N * T + 1)
    have h5 := Tr_large s hs N T (Nat.sqrt N) (N * T + 1) hY D hD hN (by omega)
    have h6 : (TrP s N T z (N * T + 1) : ℝ) ≤ TrP s N T z (Nat.sqrt N) + Tr s N T (Nat.sqrt N) (N * T + 1) := by exact_mod_cast h1.trans (Nat.add_le_add_left h4 _)
    have h7 : 2 * (N:ℝ) * T * ∑ p ∈ (Ioc z (Nat.sqrt N)).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤ 2 * N * T * (800 / (T * Real.log T ^ 2)) :=
      mul_le_mul_of_nonneg_left (htail _) (by positivity)
    have h8 : 2 * (N:ℝ) * T * (800 / (T * Real.log T ^ 2)) = 1600 * N / Real.log T ^ 2 := by field_simp; norm_num
    have h9 : 8 * D * N * T / (Nat.sqrt N) = 4 * (2 * D * N * T / (Nat.sqrt N)) := by ring
    have h10 : 6400 * N / Real.log T ^ 2 = 4 * (1600 * N / Real.log T ^ 2) := by ring
    rw [h9, h10]; linarith
  · intro J
    have hz0 : (0:ℝ) < z := by have : (T:ℝ) ≤ z := by exact_mod_cast hTz
                               linarith
    have hz1 : 1 ≤ z := by omega
    have hp1 : 1 ≤ 2 ^ J * z := Nat.mul_pos (by positivity) hz1
    have h1 := Tr_split s N T z (2 ^ J * z) (N * T + 1)
    have h2 := Tr_dyadic s hs N T z hz1 hTz D hD0 (fun v h1 h2 => hD v h1 (h2.trans (Nat.le_mul_of_pos_left _ hN))) J
    have h4 := TrP_le s N T z (N * T + 1)
    have h5 := Tr_large s hs N T (2 ^ J * z) (N * T + 1) hp1 D hD hN (by omega)
    have h6 : (TrP s N T z (N * T + 1) : ℝ) ≤ Tr s N T z (2 ^ J * z) + Tr s N T (2 ^ J * z) (N * T + 1) := by exact_mod_cast h4.trans h1
    have c1 : 144 * (N:ℝ) * T / z * (1 - 1 / 2 ^ J) ≤ 11520 * N / Real.log T := by
      have : 144 * (N:ℝ) * T / z ≤ 11520 * N / Real.log T := by
        rw [div_le_div_iff₀ hz0 hl]
        nlinarith
      have h0 : (0:ℝ) ≤ 1 / 2 ^ J := by positivity
      have h00 : (0:ℝ) ≤ 144 * (N:ℝ) * T / z := by positivity
      nlinarith
    have c2 : 12 * (2 ^ J * (z:ℝ)) * D * Real.sqrt T ≤ 12 * (2 ^ J * (T * Real.log T)) * D * Real.sqrt T := by gcongr
    have c3 : 2 * D * N * T / ((2 ^ J * z : ℕ):ℝ) ≤ 2 * D * N / 2 ^ J := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (T:ℝ) ≤ z := by exact_mod_cast hTz
      calc 2 * D * N * T * 2 ^ J ≤ 2 * D * N * z * 2 ^ J := by gcongr
        _ = _ := by ring
    have e1 : 46080 * N / Real.log T = 4 * (11520 * N / Real.log T) := by ring
    have e2 : 8 * D * N / 2 ^ J = 4 * (2 * D * N / 2 ^ J) := by ring
    rw [e1, e2]; linarith

lemma pointwise (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/4) : ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n : ℕ, n0 ≤ n → ¬ bad s ⌊(n:ℝ) ^ (1/2 + δ)⌋₊ n := by
  obtain ⟨T0, h3, hT0⟩ := cut
  obtain ⟨C, hC1, hC⟩ := divisor_bound (δ/2) (by linarith)
  have l1 : ∀ᶠ n : ℕ in atTop, (T0:ℝ) + 1 ≤ (n:ℝ) ^ (1/2 + δ) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have l2 : ∀ᶠ n : ℕ in atTop, 240 * C < (n:ℝ) ^ (δ/2) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have l3 : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ (n:ℝ) ^ ((1:ℝ)/4) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (l1.and (l2.and l3))
  refine ⟨max n1 2, le_max_right _ _, fun s hs n hn hb => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hn1 n ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have : NeZero n := ⟨by omega⟩
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn2
  set T := ⌊(n:ℝ) ^ (1/2 + δ)⌋₊ with hT
  have t1 : (T:ℝ) ≤ (n:ℝ) ^ (1/2 + δ) := Nat.floor_le (by positivity)
  have t2 : (n:ℝ) ^ (1/2 + δ) - 1 < T := by have := Nat.lt_floor_add_one ((n:ℝ) ^ (1/2 + δ)); linarith
  have hTT : T0 ≤ T := by rw [hT]; exact Nat.le_floor (by linarith)
  obtain ⟨z, hTz, hpi, hzu, hzl, htail⟩ := hT0 T hTT
  have hT3 : (3:ℝ) ≤ T := by exact_mod_cast h3.trans hTT
  have tn : T + 1 ≤ n := by
    have a1 : (n:ℝ) ^ (1/2 + δ) ≤ (n:ℝ) ^ ((3:ℝ)/4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have a2 : (n:ℝ) = (n:ℝ) ^ ((3:ℝ)/4) * (n:ℝ) ^ ((1:ℝ)/4) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have a3 : 1 ≤ (n:ℝ) ^ ((3:ℝ)/4) := Real.one_le_rpow (by linarith) (by norm_num)
    have : (T:ℝ) + 1 ≤ n := by rw [a2]; nlinarith
    exact_mod_cast this
  have e1 := bad_XP s hs T z (T * n + 1) n hn2 hpi le_rfl hb
  have e2 := XP_point s hs T z (T * n + 1) n hn2 tn (by omega)
  have e3 := Rbound n ((T * n + 1) / z ^ 2) (s : ZMod n) (by rw [← Int.cast_mul, sq_one s hs, Int.cast_one])
  have hsqn : Real.sqrt n = (n:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow _
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hd := hC n (by omega)
  have hsg : sg n ≤ n.divisors.card := by
    unfold sg
    calc _ ≤ ∑ q ∈ n.divisors, (1:ℝ) := by
          refine sum_le_sum fun q hq => ?_
          have : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_mem_divisors hq
          have : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 this
          rw [div_le_one (by linarith)]; exact this
      _ = _ := by simp
  have hM : (((T * n + 1) / z ^ 2 : ℕ):ℝ) ≤ 4 * Real.sqrt n := by
    have a1 : (((T * n + 1) / z ^ 2 : ℕ):ℝ) ≤ ((T * n + 1 : ℕ):ℝ) / ((z ^ 2 : ℕ):ℝ) := Nat.cast_div_le
    refine a1.trans ?_
    push_cast
    have hzr : (T:ℝ) ≤ z := by exact_mod_cast hTz
    have a2 : (T:ℝ) * n + 1 ≤ 2 * T * n := by nlinarith
    have a3 : ((T:ℝ) * n + 1) / (z:ℝ)^2 ≤ 2 * T * n / (T:ℝ)^2 := by gcongr
    refine a3.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have a4 : (n:ℝ) ^ ((1:ℝ)/2) ≤ (n:ℝ) ^ (1/2 + δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have a5 : Real.sqrt n ≤ 2 * T := by rw [hsqn]; linarith
    have a6 : (n:ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by linarith)).symm
    calc 2 * T * (n:ℝ) = 2 * T * (Real.sqrt n * Real.sqrt n) := by rw [← a6]
      _ ≤ 2 * T * (Real.sqrt n * (2 * T)) := by gcongr
      _ = _ := by ring
  have f1 : (T:ℝ) / 4 ≤ 6 * (4 * Real.sqrt n) * (C * (n:ℝ) ^ (δ/2)) + 3 * Real.sqrt n * (C * (n:ℝ) ^ (δ/2)) := by
    have : (XP s T z (T * n + 1) n : ℝ) ≤ RR n ((T * n + 1) / z ^ 2) (s : ZMod n) := by exact_mod_cast e2
    refine (e1.trans this).trans (e3.trans ?_)
    have : 0 ≤ sg n := sum_nonneg fun _ _ => by positivity
    have := hsg.trans hd
    gcongr
  have f2 : (n:ℝ) ^ (1/2 + δ) = Real.sqrt n * ((n:ℝ) ^ (δ/2) * (n:ℝ) ^ (δ/2)) := by
    rw [hsqn, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
  have f3 : (n:ℝ) ^ (1/2 + δ) ≤ 2 * T := by linarith
  set w := (n:ℝ) ^ (δ/2)
  have hw : 0 < w := by positivity
  rw [f2] at f3
  have f4 : Real.sqrt n * w * w ≤ Real.sqrt n * w * (216 * C) := by nlinarith
  have f5 : w ≤ 216 * C := le_of_mul_le_mul_left f4 (by positivity)
  linarith
/-! ### the tail -/

lemma tail_terms (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/40) : ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n0 T : ℕ, 2 ≤ n0 → T0 ≤ T →
    ((T:ℝ) ≤ (N:ℝ) ^ (1/2 - δ) → (T:ℝ) * gc s n0 N T ≤ 6400 * N / Real.log T ^ 2 + (N:ℝ) ^ (1 - δ/4)) ∧
    ((N:ℝ) ^ (1/2 - δ) ≤ T → (T:ℝ) ≤ (N:ℝ) ^ (1/2 + δ) → (T:ℝ) * gc s n0 N T ≤ 115200 * N / Real.log N + (N:ℝ) ^ (1 - δ/4)) := by
  obtain ⟨T0, h3, hT0⟩ := regimes
  obtain ⟨C, hC1, hC⟩ := divisor_bound (δ/4) (by linarith)
  have tp : ∀ a : ℝ, 0 < a → ∀ b : ℝ, ∀ᶠ N : ℕ in atTop, b ≤ (N:ℝ) ^ a := fun a ha b =>
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop b
  have lg : ∀ᶠ N : ℕ in atTop, Real.log N ≤ (N:ℝ) ^ ((1:ℝ)/200) := by
    have := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with N h hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hN1), Real.norm_of_nonneg (by positivity)] at h
    exact h
  refine ⟨T0, h3, ?_⟩
  filter_upwards [eventually_ge_atTop 3, lg, tp (δ/4) (by linarith) (16 * C), tp ((1:ℝ)/400) (by norm_num) (256 * C)] with N hN hlg hp1 hp2 s hs n0 T hn0 hT
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hNp : ∀ a b : ℝ, (N:ℝ) ^ a * (N:ℝ) ^ b = (N:ℝ) ^ (a + b) := fun a b => (Real.rpow_add hN0 a b).symm
  have hNm : ∀ a b : ℝ, a ≤ b → (N:ℝ) ^ a ≤ (N:ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have hT3 : (3:ℝ) ≤ T := by exact_mod_cast h3.trans hT
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hDD : (T:ℝ) ≤ N → ∀ v, 1 ≤ v → v ≤ N * T → (v.divisors.card : ℝ) ≤ C * (N:ℝ) ^ (δ/2) := by
    intro hTN v h1 h2
    refine (hC v h1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have : (v:ℝ) ≤ (N:ℝ) ^ (2:ℝ) := by
      rw [Real.rpow_two, sq]
      calc (v:ℝ) ≤ N * T := by exact_mod_cast h2
        _ ≤ _ := by gcongr
    calc (v:ℝ) ^ (δ/4) ≤ ((N:ℝ) ^ (2:ℝ)) ^ (δ/4) := Real.rpow_le_rpow (by positivity) this (by linarith)
      _ = _ := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
  constructor
  · intro hTu
    have hTN : (T:ℝ) ≤ N := hTu.trans (by simpa using hNm (1/2 - δ) 1 (by linarith))
    obtain ⟨h1, _⟩ := hT0 s hs n0 N T hn0 (by omega) hT _ (hDD hTN)
    refine h1.trans (add_le_add le_rfl ?_)
    have hY : Real.sqrt N ≤ 2 * Nat.sqrt N := by
      have : Real.sqrt N ≤ Nat.sqrt N + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Nat.lt_succ_sqrt' N
        exact_mod_cast this.le
      have h1 : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
      linarith
    have hY0 : (0:ℝ) < Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
    rw [div_le_iff₀ hY0]
    have e : (N:ℝ) = (N:ℝ) ^ ((1:ℝ)/2) * (N:ℝ) ^ ((1:ℝ)/2) := by rw [hNp]; norm_num
    rw [Real.sqrt_eq_rpow] at hY
    have q1 : 8 * (C * (N:ℝ) ^ (δ/2)) * N * T ≤ 8 * (C * (N:ℝ) ^ (δ/2)) * N * (N:ℝ) ^ (1/2 - δ) := by gcongr
    have q2 : 8 * (C * (N:ℝ) ^ (δ/2)) * N * (N:ℝ) ^ (1/2 - δ) = 8 * C * (N:ℝ) ^ (3/2 - δ/2) := by
      have : (N:ℝ) ^ (3/2 - δ/2) = (N:ℝ) ^ (δ/2) * (N:ℝ) ^ (1:ℝ) * (N:ℝ) ^ (1/2 - δ) := by rw [hNp, hNp]; congr 1; ring
      rw [this, Real.rpow_one]; ring
    have q3 : 8 * C * (N:ℝ) ^ (3/2 - δ/2) ≤ (1/2) * ((N:ℝ) ^ (δ/4) * (N:ℝ) ^ (3/2 - δ/2)) := by
      have : 0 < (N:ℝ) ^ (3/2 - δ/2) := by positivity
      nlinarith
    have q4 : (N:ℝ) ^ (δ/4) * (N:ℝ) ^ (3/2 - δ/2) = (N:ℝ) ^ (1 - δ/4) * (N:ℝ) ^ ((1:ℝ)/2) := by rw [hNp, hNp]; congr 1; ring
    have q5 : (N:ℝ) ^ (1 - δ/4) * (N:ℝ) ^ ((1:ℝ)/2) ≤ (N:ℝ) ^ (1 - δ/4) * (2 * Nat.sqrt N) := by gcongr
    linarith
  · intro hTl hTu
    have hTN : (T:ℝ) ≤ N := hTu.trans (by simpa using hNm (1/2 + δ) 1 (by linarith))
    obtain ⟨_, h1⟩ := hT0 s hs n0 N T hn0 (by omega) hT _ (hDD hTN)
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (N:ℝ) ^ ((1:ℝ)/20) ≤ 2 ^ J ∧ (2:ℝ) ^ J ≤ 2 * (N:ℝ) ^ ((1:ℝ)/20) := by
      have h1' : 1 ≤ (N:ℝ) ^ ((1:ℝ)/20) := Real.one_le_rpow (by linarith) (by norm_num)
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1' (show (1:ℝ) < 2 by norm_num)
      exact ⟨j + 1, hj2.le, by rw [pow_succ]; linarith⟩
    refine (h1 J).trans ?_
    have hlT2 : Real.log N * (2/5) ≤ Real.log T := by
      have := Real.log_le_log (by positivity) hTl
      rw [Real.log_rpow hN0] at this
      nlinarith
    have k1 : 46080 * N / Real.log T ≤ 115200 * N / Real.log N := by
      rw [div_le_div_iff₀ hlT hlN]
      nlinarith
    have hlTN : Real.log T ≤ (N:ℝ) ^ ((1:ℝ)/200) := (Real.log_le_log (by linarith) hTN).trans hlg
    have hsT : Real.sqrt T ≤ (N:ℝ) ^ ((1/2 + δ)/2) := by
      rw [Real.sqrt_eq_rpow]
      calc (T:ℝ) ^ ((1:ℝ)/2) ≤ ((N:ℝ) ^ (1/2 + δ)) ^ ((1:ℝ)/2) := Real.rpow_le_rpow (by positivity) hTu (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
    have k2 : 48 * 2 ^ J * (T * Real.log T) * (C * (N:ℝ) ^ (δ/2)) * Real.sqrt T ≤ (1/2) * (N:ℝ) ^ (1 - δ/4) := by
      calc _ ≤ 48 * (2 * (N:ℝ) ^ ((1:ℝ)/20)) * ((N:ℝ) ^ (1/2 + δ) * (N:ℝ) ^ ((1:ℝ)/200)) * (C * (N:ℝ) ^ (δ/2)) * (N:ℝ) ^ ((1/2 + δ)/2) := by
            have := hJ.2
            gcongr
        _ = 96 * C * (N:ℝ) ^ (1/20 + (1/2 + δ) + 1/200 + δ/2 + (1/2 + δ)/2) := by
            have e : (N:ℝ) ^ (1/20 + (1/2 + δ) + 1/200 + δ/2 + (1/2 + δ)/2) = (N:ℝ) ^ ((1:ℝ)/20) * (N:ℝ) ^ (1/2 + δ) * (N:ℝ) ^ ((1:ℝ)/200) * (N:ℝ) ^ (δ/2) * (N:ℝ) ^ ((1/2 + δ)/2) := by
              rw [hNp, hNp, hNp, hNp]
            rw [e]; ring
        _ ≤ 96 * C * (N:ℝ) ^ (1 - δ/4 - 1/400) := by
            refine mul_le_mul_of_nonneg_left (hNm _ _ (by linarith)) (by linarith)
        _ ≤ (1/2) * ((N:ℝ) ^ ((1:ℝ)/400) * (N:ℝ) ^ (1 - δ/4 - 1/400)) := by
            have : 0 < (N:ℝ) ^ (1 - δ/4 - 1/400) := by positivity
            nlinarith
        _ = _ := by rw [hNp]; congr 2; ring
    have k3 : 8 * (C * (N:ℝ) ^ (δ/2)) * N / 2 ^ J ≤ (1/2) * (N:ℝ) ^ (1 - δ/4) := by
      calc _ ≤ 8 * (C * (N:ℝ) ^ (δ/2)) * N / (N:ℝ) ^ ((1:ℝ)/20) := by
            have := hJ.1
            gcongr
        _ = 8 * C * (N:ℝ) ^ (δ/2 + 1 - 1/20) := by
            rw [Real.rpow_sub hN0, Real.rpow_add hN0, Real.rpow_one]; ring
        _ ≤ 8 * C * (N:ℝ) ^ (1 - δ/4 - 1/400) := by
            refine mul_le_mul_of_nonneg_left (hNm _ _ (by linarith)) (by linarith)
        _ ≤ (1/2) * ((N:ℝ) ^ ((1:ℝ)/400) * (N:ℝ) ^ (1 - δ/4 - 1/400)) := by
            have : 0 < (N:ℝ) ^ (1 - δ/4 - 1/400) := by positivity
            nlinarith
        _ = _ := by rw [hNp]; congr 2; ring
    linarith

lemma bad_mono (s : ℤ) (T T' n : ℕ) (h : T ≤ T') (hb : bad s T' n) : bad s T n :=
  fun k hk => hb k (Icc_subset_Icc_right h hk)

lemma sum_inv_sq_Ico (a I : ℕ) (ha : 1 ≤ a) : ∑ i ∈ Ico a I, 1 / (i:ℝ) ^ 2 ≤ 2 / (a:ℝ) := by
  have har : (1:ℝ) ≤ a := by exact_mod_cast ha
  rcases le_or_gt I a with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity
  · rw [sum_eq_sum_Ico_succ_bot h]
    have : ∑ i ∈ Ico (a + 1) I, 1 / (i:ℝ) ^ 2 ≤ 1 / (a:ℝ) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (inv_sq_sum a ha I)
      intro i hi; simp only [mem_Ico, mem_Ioc] at hi ⊢; omega
    have h2 : 1 / (a:ℝ) ^ 2 ≤ 1 / (a:ℝ) := by
      apply one_div_le_one_div_of_le (by linarith); nlinarith
    have : 2 / (a:ℝ) = 1 / (a:ℝ) + 1 / (a:ℝ) := by ring
    linarith

lemma window_card (S : Finset ℕ) (u v l : ℝ) (hl : 0 < l) (hv : 0 ≤ v) (huv : u ≤ v) :
    ((S.filter (fun i : ℕ => u ≤ i * l ∧ i * l ≤ v)).card : ℝ) ≤ (v - u) / l + 1 := by
  have hsub : S.filter (fun i : ℕ => u ≤ i * l ∧ i * l ≤ v) ⊆ Icc ⌈u / l⌉₊ ⌊v / l⌋₊ := by
    intro i hi
    simp only [mem_filter] at hi
    rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), div_le_iff₀ hl, le_div_iff₀ hl]
    exact hi.2
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (⌊v / l⌋₊ : ℝ) ≤ v / l := Nat.floor_le (by positivity)
  have h3 : u / l ≤ (⌈u / l⌉₊ : ℝ) := Nat.le_ceil _
  have h0 : 0 ≤ (v - u) / l := div_nonneg (by linarith) hl.le
  have e : (v - u) / l = v / l - u / l := by ring
  generalize (S.filter (fun i : ℕ => u ≤ i * l ∧ i * l ≤ v)).card = c at h1 ⊢
  generalize ⌈u / l⌉₊ = x at h1 h3
  generalize ⌊v / l⌋₊ = y at h1 h2
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; push_cast; linarith
  · have h4 : c + x ≤ y + 1 := by omega
    have h5 : (c:ℝ) + x ≤ y + 1 := by exact_mod_cast h4
    linarith

lemma tail_sum (S : Finset ℕ) (N L δ η : ℝ) (hN : 0 ≤ N) (hL : 1 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1/40) (hδ2 : δ ≤ η / 2000000) (hη : 0 < η) (hL2 : 1000000 / η ≤ L) :
    ((S.filter (fun i : ℕ => (1/2 - δ) * L ≤ i * Real.log 2 ∧ i * Real.log 2 ≤ (1/2 + δ) * L)).card : ℝ) * (115200 * N / L) ≤ η / 2 * N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_gt_d9
  have c1 := window_card S ((1/2 - δ) * L) ((1/2 + δ) * L) (Real.log 2) hl2 (by positivity) (by nlinarith)
  calc _ ≤ (((1/2 + δ) * L - (1/2 - δ) * L) / Real.log 2 + 1) * (115200 * N / L) := mul_le_mul_of_nonneg_right c1 (by positivity)
    _ = (2 * δ / Real.log 2 * 115200 + 115200 / L) * N := by field_simp; ring
    _ ≤ (η / 2) * N := by
        refine mul_le_mul_of_nonneg_right ?_ hN
        have d1 : 2 * δ / Real.log 2 ≤ 4 * δ := by rw [div_le_iff₀ hl2]; nlinarith
        have d2' : 115200 / L ≤ η * (3/25) := by
          rw [div_le_iff₀ (by linarith)]
          rw [div_le_iff₀ hη] at hL2
          nlinarith
        linarith

lemma tail : ∃ n0 : ℕ, 2 ≤ n0 ∧ (∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n, n0 ≤ n → ¬ bad s n n) ∧
    ∀ η : ℝ, 0 < η → ∃ a : ℕ, ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ᶠ N : ℕ in atTop,
      ∑ i ∈ Ico a (Nat.log 2 N + 1), (2:ℝ) ^ i * gc s n0 N (2 ^ i) ≤ η * N := by
  obtain ⟨n0, hn0, hp0⟩ := pointwise (1/4) (by norm_num) le_rfl
  have hp : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n, n0 ≤ n → ¬ bad s n n := by
    intro s hs n hn hb
    refine hp0 s hs n hn (bad_mono s _ n n ?_ hb)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (n:ℝ) ^ ((1:ℝ)/2 + 1/4) ≤ n := by
      conv_rhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc _ ≤ ⌊(n:ℝ)⌋₊ := Nat.floor_le_floor this
      _ = n := Nat.floor_natCast n
  refine ⟨n0, hn0, hp, fun η hη => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_gt_d9
  set δ : ℝ := min (1/40) (η / 2000000) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1/40 := min_le_left _ _
  have hδ2 : δ ≤ η / 2000000 := min_le_right _ _
  obtain ⟨n1, hn1, hp1⟩ := pointwise δ hδ0 (by linarith)
  obtain ⟨T0, hT0, hT⟩ := tail_terms δ hδ0 hδ1
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, 200000 / η ≤ a1 := exists_nat_ge _
  set a := a1 + T0 + n1 with ha
  have hapos : 1 ≤ a := by omega
  have ha' : 200000 / η ≤ a := ha1.trans (by rw [ha]; push_cast; have : (0:ℝ) ≤ T0 := by positivity
                                             have : (0:ℝ) ≤ n1 := by positivity
                                             linarith)
  have haT : ∀ i, a ≤ i → T0 ≤ 2 ^ i ∧ n1 ≤ 2 ^ i := fun i hi => by
    have : i < 2 ^ i := Nat.lt_two_pow_self
    constructor <;> omega
  have l1 : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l2 : ∀ᶠ N : ℕ in atTop, (Real.log N / Real.log 2 + 1) * (N:ℝ) ^ (1 - δ/4) ≤ η / 4 * N := by
    have := (isLittleO_log_rpow_atTop (show (0:ℝ) < δ/4 by linarith)).bound (show (0:ℝ) < η / 16 by linarith)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 3, l1.eventually_ge_atTop 1] with N h hN hN1
    have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h
    have e : (N:ℝ) = (N:ℝ) ^ (δ/4) * (N:ℝ) ^ (1 - δ/4) := by
      rw [← Real.rpow_add (by linarith)]; simp
    have b1 : Real.log N / Real.log 2 + 1 ≤ 4 * Real.log N := by
      have : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
        rw [div_le_iff₀ hl2]; nlinarith
      linarith
    have b2 : Real.log N / Real.log 2 + 1 ≤ η / 4 * (N:ℝ) ^ (δ/4) := by linarith
    calc _ ≤ η / 4 * (N:ℝ) ^ (δ/4) * (N:ℝ) ^ (1 - δ/4) := mul_le_mul_of_nonneg_right b2 (by positivity)
      _ = η / 4 * ((N:ℝ) ^ (δ/4) * (N:ℝ) ^ (1 - δ/4)) := by ring
      _ = _ := by rw [← e]
  refine ⟨a, fun s hs => ?_⟩
  filter_upwards [hT, l2, l1.eventually_ge_atTop (max 1 (1000000 / η)), eventually_ge_atTop 3] with N hN hN2 hN3 hN4
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN4
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hN3
  have hL2 : 1000000 / η ≤ L := (le_max_right _ _).trans hN3
  set E := (N:ℝ) ^ (1 - δ/4) with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ i ∈ Ico a (Nat.log 2 N + 1), (2:ℝ) ^ i * gc s n0 N (2 ^ i) ≤ 12800 * 1.05 * N * (1 / (i:ℝ) ^ 2) + E + (if (1/2 - δ) * L ≤ i * Real.log 2 ∧ i * Real.log 2 ≤ (1/2 + δ) * L then 115200 * N / L else 0) := by
    intro i hi
    rw [mem_Ico] at hi
    obtain ⟨t0, t1⟩ := haT i hi.1
    have hi0 : (1:ℝ) ≤ i := by exact_mod_cast hapos.trans hi.1
    obtain ⟨r1, r2⟩ := hN s hs n0 (2 ^ i) hn0 t0
    have hlogT : Real.log ((2 ^ i : ℕ):ℝ) = i * Real.log 2 := by push_cast; rw [Real.log_pow]
    have hT0r : (0:ℝ) < ((2 ^ i : ℕ):ℝ) := by positivity
    have iffl : ∀ b : ℝ, (((2 ^ i : ℕ):ℝ) ≤ (N:ℝ) ^ b ↔ i * Real.log 2 ≤ b * L) ∧ ((N:ℝ) ^ b ≤ ((2 ^ i : ℕ):ℝ) ↔ b * L ≤ i * Real.log 2) := by
      intro b
      rw [← hlogT, hL, ← Real.log_rpow (by linarith)]
      exact ⟨(Real.log_le_log_iff hT0r (by positivity)).symm, (Real.log_le_log_iff (by positivity) hT0r).symm⟩
    have hif : 0 ≤ (if (1/2 - δ) * L ≤ i * Real.log 2 ∧ i * Real.log 2 ≤ (1/2 + δ) * L then 115200 * N / L else 0) := by
      split_ifs <;> positivity
    have hsq0 : 0 ≤ 12800 * 1.05 * N * (1 / (i:ℝ) ^ 2) := by positivity
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
    by_cases c1 : ((2 ^ i : ℕ):ℝ) ≤ (N:ℝ) ^ (1/2 - δ)
    · have := r1 c1
      rw [hlogT] at this
      have e : 6400 * N / (i * Real.log 2) ^ 2 ≤ 12800 * 1.05 * N * (1 / (i:ℝ) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
        have : (1:ℝ) ≤ 2.1 * Real.log 2 ^ 2 := by nlinarith
        have h0 : 0 ≤ 6400 * (N:ℝ) * (i:ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    · by_cases c2 : ((2 ^ i : ℕ):ℝ) ≤ (N:ℝ) ^ (1/2 + δ)
      · have := r2 (not_le.1 c1).le c2
        rw [if_pos ⟨((iffl _).2).1 (not_le.1 c1).le, ((iffl _).1).1 c2⟩]
        linarith
      · have : gc s n0 N (2 ^ i) = 0 := by
          classical
          unfold gc
          rw [card_eq_zero, filter_eq_empty_iff]
          intro n hn hb
          rw [mem_Icc] at hn
          by_cases hc : n1 ≤ n
          · refine hp1 s hs n hc (bad_mono s _ _ n ?_ hb)
            have b1 : (n:ℝ) ^ (1/2 + δ) ≤ (N:ℝ) ^ (1/2 + δ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.2) (by linarith)
            have b2 : (n:ℝ) ^ (1/2 + δ) ≤ ((2 ^ i : ℕ):ℝ) := b1.trans (not_le.1 c2).le
            calc _ ≤ ⌊((2 ^ i : ℕ):ℝ)⌋₊ := Nat.floor_le_floor b2
              _ = 2 ^ i := Nat.floor_natCast _
          · exact hp s hs n hn.1 (bad_mono s _ _ n (by omega) hb)
        rw [this, Nat.cast_zero, mul_zero]; linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have s1 : 12800 * 1.05 * (N:ℝ) * ∑ i ∈ Ico a (Nat.log 2 N + 1), 1 / (i:ℝ) ^ 2 ≤ η / 4 * N := by
    have h1 := sum_inv_sq_Ico a (Nat.log 2 N + 1) hapos
    have har : (0:ℝ) < a := by exact_mod_cast hapos
    have h2 : 2 / (a:ℝ) ≤ η / 100000 := by
      rw [div_le_iff₀ har]
      rw [div_le_iff₀ hη] at ha'
      linarith
    calc _ ≤ 12800 * 1.05 * (N:ℝ) * (η / 100000) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ _ := by nlinarith
  have s2 : ((Ico a (Nat.log 2 N + 1)).card : ℝ) * E ≤ η / 4 * N := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0) hN2
    have c1 : ((Ico a (Nat.log 2 N + 1)).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : Nat.log 2 N + 1 - a ≤ Nat.log 2 N + 1)
    have c2 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
      have : Real.log ((2 ^ Nat.log 2 N : ℕ):ℝ) ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      push_cast at this
      rw [Real.log_pow] at this
      rwa [le_div_iff₀ hl2]
    linarith
  have s3 : (((Ico a (Nat.log 2 N + 1)).filter (fun i : ℕ => (1/2 - δ) * L ≤ i * Real.log 2 ∧ i * Real.log 2 ≤ (1/2 + δ) * L)).card : ℝ) * (115200 * N / L) ≤ η / 2 * N :=
    tail_sum _ N L δ η (by linarith) hL1 hδ0 hδ1 hδ2 hη hL2
  linarith
/-! ### finite parts -/

lemma common_limit (F : ℤ → ℕ → ℝ) (h : ∀ η : ℝ, 0 < η → ∃ c : ℝ, ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ᶠ N : ℕ in atTop, |F s N - c| ≤ η) :
    ∃ c : ℝ, ∀ s : ℤ, (s = 1 ∨ s = -1) → Tendsto (F s) atTop (𝓝 c) := by
  have hc : ∀ s : ℤ, (s = 1 ∨ s = -1) → CauchySeq (F s) := by
    intro s hs
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨c, hc⟩ := h (ε/3) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hc s hs)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq]
    rw [abs_le] at h1 h2
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨c1, h1⟩ := cauchySeq_tendsto_of_complete (hc 1 (Or.inl rfl))
  obtain ⟨c2, h2⟩ := cauchySeq_tendsto_of_complete (hc (-1) (Or.inr rfl))
  have hdiff : Tendsto (fun N => |F 1 N - F (-1) N|) atTop (𝓝 |c1 - c2|) := (h1.sub h2).abs
  have e : c1 = c2 := by
    have : |c1 - c2| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨c, hc⟩ := h (ε/2) (by positivity)
      refine le_of_tendsto hdiff ?_
      filter_upwards [hc 1 (Or.inl rfl), hc (-1) (Or.inr rfl)] with N a b
      rw [abs_le] at a b ⊢
      constructor <;> linarith
    have := abs_nonpos_iff.1 this
    linarith
  refine ⟨c1, fun s hs => ?_⟩
  rcases hs with rfl | rfl
  · exact h1
  · rw [e]; exact h2

/-- Failure detected by primes up to Y, on the integers. -/
def badY (Y j : ℕ) (s n : ℤ) : Prop := ∀ k ∈ Icc 1 j, ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ ((p:ℤ) ^ 2 ∣ (k:ℤ) * n + s)

noncomputable def QQ (Y : ℕ) : ℕ := ∏ p ∈ (Icc 1 Y).filter Nat.Prime, p ^ 2

lemma QQ_pos (Y : ℕ) : 0 < QQ Y := prod_pos fun p hp => by have := (mem_filter.1 hp).2.pos; positivity

lemma QQ_dvd (Y p : ℕ) (hp : p.Prime) (h : p ≤ Y) : (p:ℤ) ^ 2 ∣ (QQ Y : ℤ) := by
  have : p ^ 2 ∣ QQ Y := dvd_prod_of_mem (fun p : ℕ => p ^ 2) (mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, h⟩, hp⟩)
  exact_mod_cast this

lemma badY_congr (Y j : ℕ) (s n n' : ℤ) (h : (QQ Y : ℤ) ∣ n' - n) (hb : badY Y j s n) : badY Y j s n' := by
  intro k hk
  obtain ⟨p, hp, hpY, hd⟩ := hb k hk
  refine ⟨p, hp, hpY, ?_⟩
  have e : (k:ℤ) * n' + s = (k * n + s) + k * (n' - n) := by ring
  rw [e]
  exact dvd_add hd (Dvd.dvd.mul_left ((QQ_dvd Y p hp hpY).trans h) _)

lemma badY_neg (Y j : ℕ) (n : ℤ) (hb : badY Y j 1 n) : badY Y j (-1) (-n) := by
  intro k hk
  obtain ⟨p, hp, hpY, hd⟩ := hb k hk
  refine ⟨p, hp, hpY, ?_⟩
  have e : (k:ℤ) * (-n) + -1 = -(k * n + 1) := by ring
  rw [e]; exact (dvd_neg).2 hd

lemma badY_neg' (Y j : ℕ) (n : ℤ) (hb : badY Y j (-1) n) : badY Y j 1 (-n) := by
  intro k hk
  obtain ⟨p, hp, hpY, hd⟩ := hb k hk
  refine ⟨p, hp, hpY, ?_⟩
  have e : (k:ℤ) * (-n) + 1 = -(k * n + -1) := by ring
  rw [e]; exact (dvd_neg).2 hd

open Classical in
noncomputable def ff (Y j : ℕ) (s : ℤ) (n : ℕ) : ℝ := if badY Y j s n then 1 else 0

lemma ff_per (Y j : ℕ) (s : ℤ) (n : ℕ) : ff Y j s (n + QQ Y) = ff Y j s n := by
  unfold ff
  congr 1
  refine propext ⟨fun h => badY_congr Y j s _ _ ?_ h, fun h => badY_congr Y j s _ _ ?_ h⟩
  · push_cast; simp
  · push_cast; simp

lemma ff_01 (Y j : ℕ) (s : ℤ) (n : ℕ) : 0 ≤ ff Y j s n ∧ ff Y j s n ≤ 1 := by
  unfold ff; split_ifs <;> norm_num

lemma per_mean (f : ℕ → ℝ) (Q : ℕ) (hQ : 0 < Q) (hf : ∀ n, f (n + Q) = f n) (h01 : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / N) atTop (𝓝 ((∑ n ∈ range Q, f n) / Q)) := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  set S := ∑ n ∈ range Q, f n with hS
  have hmul : ∀ q n : ℕ, f (n + Q * q) = f n := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro n; rw [Nat.mul_succ, ← add_assoc, hf, ih]
  have hq : ∀ q : ℕ, ∑ n ∈ range (Q * q), f n = q * S := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      have : ∑ x ∈ range Q, f (Q * q + x) = S := sum_congr rfl fun x _ => by rw [add_comm, hmul]
      rw [this]; push_cast; ring
  have hSQ : 0 ≤ S ∧ S ≤ Q := by
    constructor
    · exact sum_nonneg fun n _ => (h01 n).1
    · calc S ≤ ∑ n ∈ range Q, (1:ℝ) := sum_le_sum fun n _ => (h01 n).2
        _ = Q := by simp
  have bnd : ∀ N : ℕ, |∑ n ∈ Icc 1 N, f n - N * (S / Q)| ≤ 3 * Q + 3 := by
    intro N
    have e1 : ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range (N + 1), f n - f 0 := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]; simp; rfl
    have e2 : ∑ n ∈ range (N + 1), f n = ((N + 1) / Q : ℕ) * S + ∑ x ∈ range ((N + 1) % Q), f (Q * ((N + 1) / Q) + x) := by
      conv_lhs => rw [← Nat.div_add_mod (N + 1) Q]
      rw [sum_range_add, hq]
    have r1 : 0 ≤ ∑ x ∈ range ((N + 1) % Q), f (Q * ((N + 1) / Q) + x) := sum_nonneg fun n _ => (h01 _).1
    have r2 : ∑ x ∈ range ((N + 1) % Q), f (Q * ((N + 1) / Q) + x) ≤ Q := by
      calc _ ≤ ∑ x ∈ range ((N + 1) % Q), (1:ℝ) := sum_le_sum fun n _ => (h01 _).2
        _ = ((N + 1) % Q : ℕ) := by simp
        _ ≤ Q := by exact_mod_cast (Nat.mod_lt _ hQ).le
    have e3 : ((N:ℝ) + 1) = Q * ((N + 1) / Q : ℕ) + ((N + 1) % Q : ℕ) := by exact_mod_cast (Nat.div_add_mod (N + 1) Q).symm
    have r3 : (((N + 1) % Q : ℕ):ℝ) ≤ Q := by exact_mod_cast (Nat.mod_lt _ hQ).le
    have r4 : (0:ℝ) ≤ ((N + 1) % Q : ℕ) := by positivity
    have e4 : (N:ℝ) * (S / Q) = ((N + 1) / Q : ℕ) * S + (((N + 1) % Q : ℕ) - 1) * (S / Q) := by
      have : (N:ℝ) = Q * ((N + 1) / Q : ℕ) + ((N + 1) % Q : ℕ) - 1 := by linarith
      rw [this]; field_simp; ring
    have s0 : 0 ≤ S / Q := div_nonneg hSQ.1 hQr.le
    have s1 : S / Q ≤ 1 := by rw [div_le_one hQr]; exact hSQ.2
    have f0 := h01 0
    rw [e1, e2, e4, abs_le]
    constructor <;> nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun N : ℕ => (3 * (Q:ℝ) + 3) / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have e : (∑ n ∈ Icc 1 N, f n) / N - S / Q = (∑ n ∈ Icc 1 N, f n - N * (S / Q)) / N := by field_simp
  rw [e, norm_div, Real.norm_of_nonneg hNr.le, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (bnd N) hNr.le

lemma ff_reflect (Y j : ℕ) : ∑ n ∈ range (QQ Y), ff Y j 1 n = ∑ n ∈ range (QQ Y), ff Y j (-1) n := by
  rw [← sum_range_reflect]
  have h1 : ∀ n ∈ range (QQ Y), ff Y j 1 (QQ Y - 1 - n) = ff Y j (-1) (n + 1) := by
    intro n hn
    rw [mem_range] at hn
    unfold ff
    congr 1
    have e : ((QQ Y - 1 - n : ℕ) : ℤ) = QQ Y - 1 - n := by omega
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · refine badY_congr Y j (-1) _ _ ?_ (badY_neg Y j _ h)
      rw [e]; push_cast
      exact ⟨1, by ring⟩
    · refine badY_congr Y j 1 _ _ ?_ (badY_neg' Y j _ h)
      rw [e]; push_cast
      exact ⟨1, by ring⟩
  rw [sum_congr rfl h1]
  have h2 := sum_range_succ (ff Y j (-1)) (QQ Y)
  have h3 := sum_range_succ' (ff Y j (-1)) (QQ Y)
  have h4 := ff_per Y j (-1) 0
  rw [zero_add] at h4
  linarith

open Classical in
noncomputable def bb (j : ℕ) (s : ℤ) (n : ℕ) : ℝ := if bad s j n then 1 else 0

lemma bb_diff (Y j N : ℕ) (hY : 1 ≤ Y) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    |∑ n ∈ Icc 1 N, bb j s n - ∑ n ∈ Icc 1 N, ff Y j s n| ≤ j * N / Y + j * Nat.sqrt (2 * N * j) + 1 := by
  classical
  have hs1 := sq_one s hs
  rw [← sum_sub_distrib]
  have h0 : ∀ n, 0 ≤ bb j s n - ff Y j s n ∧ bb j s n - ff Y j s n ≤ 1 := by
    intro n
    unfold bb ff
    have : badY Y j s n → bad s j n := fun h k hk => by
      obtain ⟨p, hp, _, hd⟩ := h k hk; exact ⟨p, hp, hd⟩
    by_cases h1 : bad s j n
    · rw [if_pos h1]; split_ifs <;> norm_num
    · rw [if_neg h1, if_neg (fun h => h1 (this h))]; norm_num
  rw [abs_of_nonneg (sum_nonneg fun n _ => (h0 n).1)]
  have h1 : ∀ n ∈ Icc 1 N, bb j s n - ff Y j s n ≤ (if n = 1 then 1 else 0) + ∑ k ∈ Icc 1 j, ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    have nn : 0 ≤ ∑ k ∈ Icc 1 j, ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hn1 : n = 1
    · rw [if_pos hn1]; have := (h0 n).2; linarith
    rw [if_neg hn1, zero_add]
    by_cases hb : bad s j n
    · by_cases hbY : badY Y j s n
      · have : bb j s n - ff Y j s n = 0 := by unfold bb ff; rw [if_pos hb, if_pos hbY, sub_self]
        rw [this]; exact nn
      · unfold badY at hbY
        push Not at hbY
        obtain ⟨k, hk, hkp⟩ := hbY
        obtain ⟨p, hp, hd⟩ := hb k hk
        have hpY : Y < p := by
          by_contra hc; exact hkp p hp (not_lt.1 hc) hd
        rw [mem_Icc] at hk
        obtain ⟨_, _, h3⟩ := qq_spec s hs n k p (by omega) hk.1 hp.one_lt.le hd
        obtain ⟨h31, _, _⟩ := qq_spec s hs n k p (by omega) hk.1 hp.one_lt.le hd
        have hpU : p ≤ Nat.sqrt (2 * N * j) := by
          rw [Nat.le_sqrt']
          have a1 : p ^ 2 ≤ k * n + 1 := (Nat.le_mul_of_pos_left _ h31).trans h3
          have a2 : k * n ≤ j * N := Nat.mul_le_mul hk.2 hn.2
          have a3 : 1 ≤ k * n := Nat.mul_pos hk.1 (by omega)
          nlinarith
        refine (h0 n).2.trans ?_
        have c1 : (1:ℝ) ≤ ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0 := by
          refine le_trans (le_of_eq (if_pos hd).symm) (single_le_sum (f := fun x : ℕ => if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_Ioc.2 ⟨hpY, hpU⟩))
        exact c1.trans (single_le_sum (f := fun k : ℕ => ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0) (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_Icc.2 hk))
    · have : bb j s n - ff Y j s n ≤ 0 := by
        have := (ff_01 Y j s n).1
        unfold bb; rw [if_neg hb]; linarith
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  have e1 : ∑ n ∈ Icc 1 N, (if n = 1 then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have e2 : ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 j, ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), (if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0) ≤ j * N / Y + j * Nat.sqrt (2 * N * j) := by
    rw [sum_comm]
    have : ∀ k ∈ Icc 1 j, ∑ n ∈ Icc 1 N, ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), (if (x:ℤ)^2 ∣ (k:ℤ) * n + s then (1:ℝ) else 0) ≤ (N:ℝ) * (1 / (Y:ℝ)) + (Nat.sqrt (2 * N * j) : ℝ) := by
      intro k _
      rw [sum_comm]
      calc _ ≤ ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), ((N:ℝ) * (1 / (x:ℝ) ^ 2) + 1) := by
            refine sum_le_sum fun x hx => ?_
            rw [mem_Ioc] at hx
            rw [← sum_filter, sum_const, nsmul_one]
            have a1 := card_n s hs1 N k x (by omega)
            have a2 : ((N / x ^ 2 : ℕ):ℝ) ≤ N / ((x ^ 2 : ℕ):ℝ) := Nat.cast_div_le
            push_cast at a2
            rw [mul_one_div]
            calc _ ≤ ((N / x ^ 2 + 1 : ℕ):ℝ) := by exact_mod_cast a1
              _ ≤ _ := by push_cast; linarith
        _ = (N:ℝ) * ∑ x ∈ Ioc Y (Nat.sqrt (2 * N * j)), 1 / (x:ℝ) ^ 2 + ((Ioc Y (Nat.sqrt (2 * N * j))).card : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_one]
        _ ≤ _ := by
            refine add_le_add (mul_le_mul_of_nonneg_left (inv_sq_sum Y hY _) (by positivity)) ?_
            rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring
  linarith

lemma bb_mean (j : ℕ) : ∃ c : ℝ, ∀ s : ℤ, (s = 1 ∨ s = -1) → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, bb j s n) / N) atTop (𝓝 c) := by
  refine common_limit (fun s N => (∑ n ∈ Icc 1 N, bb j s n) / N) fun η hη => ?_
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, 4 * j / η + 1 ≤ Y := exists_nat_ge _
  have hj0 : (0:ℝ) ≤ 4 * j / η := by positivity
  have hYr : (1:ℝ) ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by exact_mod_cast hYr
  refine ⟨(∑ n ∈ range (QQ Y), ff Y j 1 n) / QQ Y, fun s hs => ?_⟩
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ff Y j s n) / N) atTop (𝓝 ((∑ n ∈ range (QQ Y), ff Y j 1 n) / QQ Y)) := by
    have e : ∑ n ∈ range (QQ Y), ff Y j 1 n = ∑ n ∈ range (QQ Y), ff Y j s n := by
      rcases hs with rfl | rfl
      · rfl
      · exact ff_reflect Y j
    rw [e]
    exact per_mean _ _ (QQ_pos Y) (ff_per Y j s) (ff_01 Y j s)
  have hsm : ∀ᶠ N : ℕ in atTop, (j * Real.sqrt (2 * j) * Real.sqrt N + 1) ≤ η / 4 * N := by
    have hs2 : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hs2.eventually_ge_atTop (4 / η * (j * Real.sqrt (2 * j) + 1)), hs2.eventually_ge_atTop 1] with N h1 h2
    have e : (N:ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (by positivity)).symm
    have h3 : j * Real.sqrt (2 * j) + 1 ≤ η / 4 * Real.sqrt N := by
      calc j * Real.sqrt (2 * j) + 1 = η / 4 * (4 / η * (j * Real.sqrt (2 * j) + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc _ ≤ (j * Real.sqrt (2 * j) + 1) * Real.sqrt N := by nlinarith
      _ ≤ η / 4 * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = η / 4 * N := by rw [mul_assoc, ← e]
  filter_upwards [(Metric.tendsto_nhds.1 hlim) (η/4) (by positivity), hsm, eventually_gt_atTop 0] with N h1 h2 hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.dist_eq] at h1
  have h3 := bb_diff Y j N hY1 s hs
  have h4 : |(∑ n ∈ Icc 1 N, bb j s n) / N - (∑ n ∈ Icc 1 N, ff Y j s n) / N| ≤ η / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
    refine h3.trans ?_
    have a1 : (j:ℝ) * N / Y ≤ η / 4 * N := by
      rw [div_le_iff₀ (by linarith)]
      have : 4 * (j:ℝ) ≤ η * Y := by
        have : 4 * j / η ≤ (Y:ℝ) := by linarith
        rw [div_le_iff₀ hη] at this; linarith
      nlinarith
    have a2 : (j:ℝ) * Nat.sqrt (2 * N * j) ≤ j * Real.sqrt (2 * j) * Real.sqrt N := by
      rw [mul_assoc (j:ℝ), ← Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := Real.nat_sqrt_le_real_sqrt (a := 2 * N * j)
      refine this.trans (le_of_eq ?_)
      congr 1; push_cast; ring
    linarith
  have h5 := abs_sub_le ((∑ n ∈ Icc 1 N, bb j s n) / N) ((∑ n ∈ Icc 1 N, ff Y j s n) / N) ((∑ n ∈ range (QQ Y), ff Y j 1 n) / QQ Y)
  linarith

/-! ### assembly -/

lemma main_limit (t : ℤ → ℕ → ℕ) (ht : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ n, 2 ≤ n → (∃ k, 1 ≤ k ∧ ¬ bad s k n) → ∀ j, bad s j n ↔ j < t s n) :
    ∃ c : ℝ, ∀ s : ℤ, (s = 1 ∨ s = -1) → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (t s n : ℝ)) / N) atTop (𝓝 c) := by
  classical
  obtain ⟨n0, hn0, hfin, htail⟩ := tail
  refine common_limit (fun s N => (∑ n ∈ Icc 1 N, (t s n : ℝ)) / N) fun η hη => ?_
  obtain ⟨a, ha⟩ := htail (η/4) (by positivity)
  choose d hd using bb_mean
  refine ⟨∑ j ∈ range (2 ^ a), d j, fun s hs => ?_⟩
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ∑ j ∈ range (2 ^ a), bb j s n) / N) atTop (𝓝 (∑ j ∈ range (2 ^ a), d j)) := by
    have : (fun N : ℕ => (∑ n ∈ Icc 1 N, ∑ j ∈ range (2 ^ a), bb j s n) / N) = fun N : ℕ => ∑ j ∈ range (2 ^ a), (∑ n ∈ Icc 1 N, bb j s n) / N := by
      funext N; rw [sum_comm, sum_div]
    rw [this]
    exact tendsto_finsetSum _ fun j _ => hd j s hs
  have iff0 : ∀ n, n0 ≤ n → ∀ j, bad s j n ↔ j < t s n := fun n hn =>
    ht s hs n (by omega) ⟨n, by omega, hfin s hs n hn⟩
  have htn : ∀ n, n0 ≤ n → t s n ≤ n := by
    intro n hn
    by_contra hc
    exact hfin s hs n hn ((iff0 n hn n).2 (by omega))
  set K : ℝ := ∑ n ∈ Icc 1 n0, ((t s n : ℝ) + 2 ^ a) with hK
  have hmin : ∀ n, n0 ≤ n → ∑ j ∈ range (2 ^ a), bb j s n = (min (t s n) (2 ^ a) : ℕ) := by
    intro n hn
    unfold bb
    rw [sum_congr rfl fun j _ => if_congr (iff0 n hn j) rfl rfl, ← sum_filter, sum_const, nsmul_one]
    congr 1
    have : (range (2 ^ a)).filter (fun j => j < t s n) = range (min (t s n) (2 ^ a)) := by
      ext j; simp only [mem_filter, mem_range, lt_min_iff]; tauto
    rw [this, card_range]
  have hbbn : ∀ n, 0 ≤ ∑ j ∈ range (2 ^ a), bb j s n ∧ ∑ j ∈ range (2 ^ a), bb j s n ≤ 2 ^ a := by
    intro n
    have b01 : ∀ j, 0 ≤ bb j s n ∧ bb j s n ≤ 1 := fun j => by unfold bb; split_ifs <;> norm_num
    refine ⟨sum_nonneg fun j _ => (b01 j).1, ?_⟩
    calc _ ≤ ∑ j ∈ range (2 ^ a), (1:ℝ) := sum_le_sum fun j _ => (b01 j).2
      _ = _ := by simp
  have dyad : ∀ I m : ℕ, a ≤ I → m ≤ 2 ^ I → (m:ℝ) - (min m (2 ^ a) : ℕ) ≤ ∑ i ∈ Ico a I, if 2 ^ i < m then (2:ℝ) ^ i else 0 := by
    intro I m hI
    induction I, hI using Nat.le_induction generalizing m with
    | base => intro hm; rw [min_eq_left hm]; simp
    | succ I hI ih =>
      intro hm
      rw [sum_Ico_succ_top hI]
      by_cases hc : 2 ^ I < m
      · rw [if_pos hc]
        have h1 := ih (2 ^ I) le_rfl
        have h2 : ∑ i ∈ Ico a I, (if 2 ^ i < 2 ^ I then (2:ℝ) ^ i else 0) ≤ ∑ i ∈ Ico a I, (if 2 ^ i < m then (2:ℝ) ^ i else 0) := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with p q q
          · exact le_rfl
          · omega
          · positivity
          · exact le_rfl
        have h3 : min (2 ^ I) (2 ^ a) = 2 ^ a := min_eq_right (Nat.pow_le_pow_right (by norm_num) hI)
        have h4 : min m (2 ^ a) = 2 ^ a := min_eq_right ((Nat.pow_le_pow_right (by norm_num) hI).trans hc.le)
        rw [h3] at h1; rw [h4]
        have h5 : (m:ℝ) ≤ 2 ^ I + 2 ^ I := by
          have : m ≤ 2 ^ I + 2 ^ I := by rw [pow_succ] at hm; omega
          exact_mod_cast this
        push_cast at h1 ⊢
        linarith
      · rw [if_neg hc, add_zero]
        exact ih m (not_lt.1 hc)
  have hT : ∀ᶠ N : ℕ in atTop, |∑ n ∈ Icc 1 N, (t s n : ℝ) - ∑ n ∈ Icc 1 N, ∑ j ∈ range (2 ^ a), bb j s n| ≤ K + η/4 * N := by
    filter_upwards [ha s hs, eventually_ge_atTop (2 ^ a), eventually_ge_atTop n0] with N hN hNa hNn
    rw [← sum_sub_distrib]
    have hsplit : Icc 1 N = Icc 1 (n0 - 1) ∪ Icc n0 N := by
      ext n; simp only [mem_union, mem_Icc]; omega
    have hdis : Disjoint (Icc 1 (n0 - 1)) (Icc n0 N) := by
      rw [disjoint_left]; intro n h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdis]
    have p1 : |∑ n ∈ Icc 1 (n0 - 1), ((t s n : ℝ) - ∑ j ∈ range (2 ^ a), bb j s n)| ≤ K := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum (g := fun n => (t s n : ℝ) + 2 ^ a) fun n _ => ?_) (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity)
      have := hbbn n
      have h0 : (0:ℝ) ≤ t s n := by positivity
      rw [abs_le]; constructor <;> linarith
    have nnz : ∀ n ∈ Icc n0 N, 0 ≤ (t s n : ℝ) - ∑ j ∈ range (2 ^ a), bb j s n := by
      intro n hn
      rw [hmin n (mem_Icc.1 hn).1]
      have : min (t s n) (2 ^ a) ≤ t s n := min_le_left _ _
      have : ((min (t s n) (2 ^ a) : ℕ):ℝ) ≤ t s n := by exact_mod_cast this
      linarith
    have p2 : ∑ n ∈ Icc n0 N, ((t s n : ℝ) - ∑ j ∈ range (2 ^ a), bb j s n) ≤ η/4 * N := by
      refine le_trans ?_ hN
      have haI : a ≤ Nat.log 2 N + 1 := by
        have : a ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNa
        omega
      calc _ ≤ ∑ n ∈ Icc n0 N, ∑ i ∈ Ico a (Nat.log 2 N + 1), (if 2 ^ i < t s n then (2:ℝ) ^ i else 0) := by
            refine sum_le_sum fun n hn => ?_
            rw [mem_Icc] at hn
            rw [hmin n hn.1]
            refine dyad _ _ haI ?_
            exact ((htn n hn.1).trans hn.2).trans (Nat.lt_pow_succ_log_self (by norm_num) N).le
        _ = ∑ i ∈ Ico a (Nat.log 2 N + 1), (2:ℝ) ^ i * gc s n0 N (2 ^ i) := by
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
            unfold gc
            congr 2
            congr 1
            ext n
            simp only [mem_filter]
            constructor
            · rintro ⟨h, h'⟩; exact ⟨h, (iff0 n (mem_Icc.1 h).1 _).2 h'⟩
            · rintro ⟨h, h'⟩; exact ⟨h, (iff0 n (mem_Icc.1 h).1 _).1 h'⟩
    rw [abs_le] at p1 ⊢
    have := sum_nonneg nnz
    constructor <;> linarith
  have hKN : ∀ᶠ N : ℕ in atTop, K ≤ η/4 * N := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / η * K)] with N h
    calc K = η/4 * (4 / η * K) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  filter_upwards [hT, hKN, (Metric.tendsto_nhds.1 hlim) (η/4) (by positivity), eventually_gt_atTop 0] with N h1 h2 h3 hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.dist_eq] at h3
  have h4 : |(∑ n ∈ Icc 1 N, (t s n : ℝ)) / N - (∑ n ∈ Icc 1 N, ∑ j ∈ range (2 ^ a), bb j s n) / N| ≤ η / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
    linarith
  have h5 := abs_sub_le ((∑ n ∈ Icc 1 N, (t s n : ℝ)) / N) ((∑ n ∈ Icc 1 N, ∑ j ∈ range (2 ^ a), bb j s n) / N) (∑ j ∈ range (2 ^ a), d j)
  linarith

lemma bad_iff (s : ℤ) (v : ℕ → ℕ) (n : ℕ) (hv : ∀ k : ℕ, 1 ≤ k → ((v k : ℕ):ℤ) = (k:ℤ) * n + s)
    (hex : ∃ k, 1 ≤ k ∧ ¬ bad s k n) (j : ℕ) : bad s j n ↔ j < sInf {k : ℕ | 0 < k ∧ Squarefree (v k)} := by
  have key : ∀ k : ℕ, 1 ≤ k → ((∃ p : ℕ, p.Prime ∧ ((p:ℤ) ^ 2 ∣ (k:ℤ) * n + s)) ↔ ¬ Squarefree (v k)) := by
    intro k hk
    rw [← hv k hk, Nat.squarefree_iff_prime_squarefree]
    push Not
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [← sq]; norm_cast
  have hne : {k : ℕ | 0 < k ∧ Squarefree (v k)}.Nonempty := by
    obtain ⟨k, hk, hb⟩ := hex
    unfold bad at hb
    push Not at hb
    obtain ⟨i, hi, hip⟩ := hb
    rw [mem_Icc] at hi
    refine ⟨i, hi.1, ?_⟩
    by_contra hc
    obtain ⟨p, hp, hd⟩ := (key i hi.1).2 hc
    exact hip p hp hd
  constructor
  · intro hb
    have hm := Nat.sInf_mem hne
    by_contra hc
    exact (key _ hm.1).1 (hb _ (mem_Icc.2 ⟨hm.1, not_lt.1 hc⟩)) hm.2
  · intro hj k hk
    rw [mem_Icc] at hk
    rw [key k hk.1]
    intro hsf
    have := Nat.sInf_le (show k ∈ {k : ℕ | 0 < k ∧ Squarefree (v k)} from ⟨hk.1, hsf⟩)
    omega

end SqHit

theorem OMA.solution : type_of% @OMA.S_oeis_a399381.main := by
  obtain ⟨c, hc⟩ := SqHit.main_limit (fun s n => if s = 1 then OMA.S_oeis_a399381.plusTerm n else OMA.S_oeis_a399381.minusTerm n) (by
    intro s hs n hn hex j
    rcases hs with rfl | rfl
    · rw [if_pos rfl]
      exact SqHit.bad_iff 1 (fun k => k * n + 1) n (fun k hk => by push_cast; ring) hex j
    · rw [if_neg (by norm_num)]
      refine SqHit.bad_iff (-1) (fun k => k * n - 1) n (fun k hk => ?_) hex j
      have : 1 ≤ k * n := Nat.mul_pos hk (by omega)
      push_cast [Nat.cast_sub this]; ring)
  refine ⟨c, ?_, ?_⟩
  · simpa using hc (-1) (Or.inr rfl)
  · simpa using hc 1 (Or.inl rfl)
