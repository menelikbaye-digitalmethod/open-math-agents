import OMAStatements.S_oeis_a271228
import Mathlib

namespace OMA.A271228Proof

open Finset

lemma sq_cases (a b : ℤ) (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma uniq_nat (p A B a b : ℕ) (hp : p.Prime) (h3 : p % 3 = 1)
    (hA : p = A ^ 2 + 3 * B ^ 2) (ha : p = a ^ 2 + 3 * b ^ 2) : a = A ∧ b = B := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · exfalso
      subst h
      have hA2 : p = A * A := by rw [hA]; ring
      have hdvd : A ∣ p := ⟨A, hA2⟩
      rcases hp.eq_one_or_self_of_dvd A hdvd with h1 | h1
      · rw [h1] at hA2; exact hp.one_lt.ne' (by omega)
      · rw [h1] at hA2
        have := hp.one_lt
        nlinarith
    · exact h
  have hpZ : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hA' : (p:ℤ) = (A:ℤ) ^ 2 + 3 * (B:ℤ) ^ 2 := by exact_mod_cast hA
  have ha' : (p:ℤ) = (a:ℤ) ^ 2 + 3 * (b:ℤ) ^ 2 := by exact_mod_cast ha
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : ((a:ℤ) * B - b * A) * (a * B + b * A) = p * (B ^ 2 - b ^ 2) := by
    linear_combination (-(B:ℤ) ^ 2) * ha' + (b:ℤ) ^ 2 * hA'
  have hsq1 : ((a:ℤ) * A + 3 * b * B) ^ 2 + 3 * ((a:ℤ) * B - b * A) ^ 2 = (p:ℤ) ^ 2 := by
    linear_combination (-((A:ℤ) ^ 2 + 3 * B ^ 2)) * ha' - (p:ℤ) * hA'
  have hsq2 : ((a:ℤ) * A - 3 * b * B) ^ 2 + 3 * ((a:ℤ) * B + b * A) ^ 2 = (p:ℤ) ^ 2 := by
    linear_combination (-((A:ℤ) ^ 2 + 3 * B ^ 2)) * ha' - (p:ℤ) * hA'
  have kzero : ∀ X k : ℤ, X ^ 2 + 3 * ((p:ℤ) * k) ^ 2 = (p:ℤ) ^ 2 → k = 0 := by
    intro X k h
    by_contra hk
    have h1 : 1 ≤ |k| := Int.one_le_abs hk
    have h2 : (1:ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    nlinarith [sq_nonneg X, mul_nonneg (sq_nonneg (p:ℤ)) (sub_nonneg.mpr h2), mul_pos hpZ hpZ]
  rcases hprime.dvd_or_dvd (Dvd.intro _ hprod.symm) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have := kzero _ k (by rw [← hk]; exact hsq1)
    subst this
    have hk0 : (a:ℤ) * B - b * A = 0 := by rw [hk]; ring
    rw [hk0] at hsq1
    have hX : (a:ℤ) * A + 3 * b * B = p := by
      have hnn : (0:ℤ) ≤ (a:ℤ) * A + 3 * b * B := by positivity
      have : ((a:ℤ) * A + 3 * b * B - p) * ((a:ℤ) * A + 3 * b * B + p) = 0 := by
        linear_combination hsq1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have e : ((a:ℤ) - A) ^ 2 + 3 * ((b:ℤ) - B) ^ 2 = 0 := by
      linear_combination (-1:ℤ) * ha' - hA' - 2 * hX
    have h1 : ((a:ℤ) - A) ^ 2 = 0 := by nlinarith [sq_nonneg ((a:ℤ) - A), sq_nonneg ((b:ℤ) - B)]
    have h2 : ((b:ℤ) - B) ^ 2 = 0 := by nlinarith [sq_nonneg ((a:ℤ) - A), sq_nonneg ((b:ℤ) - B)]
    have h1' : (a:ℤ) - A = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
    have h2' : (b:ℤ) - B = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    constructor <;> omega
  · have := kzero _ k (by rw [← hk]; exact hsq2)
    subst this
    have hk0 : (a:ℤ) * B + b * A = 0 := by rw [hk]; ring
    have hx : (0:ℤ) ≤ (a:ℤ) * B := by positivity
    have hy : (0:ℤ) ≤ (b:ℤ) * A := by positivity
    have hz : (a:ℤ) * B = 0 := by linarith
    exfalso
    rcases mul_eq_zero.mp hz with h | h
    · have ha0 : a = 0 := by exact_mod_cast h
      have : p % 3 = 0 := by rw [ha, ha0]; simp [Nat.mul_mod_right]
      omega
    · have : B = 0 := by exact_mod_cast h
      omega

lemma uniq_int (p A B : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (hAB : p = A ^ 2 + 3 * B ^ 2)
    (X Y : ℤ) (h : (p:ℤ) = X ^ 2 + 3 * Y ^ 2) : X ^ 2 = (A:ℤ) ^ 2 ∧ Y ^ 2 = (B:ℤ) ^ 2 := by
  have e : ((X.natAbs ^ 2 + 3 * Y.natAbs ^ 2 : ℕ) : ℤ) = X ^ 2 + 3 * Y ^ 2 := by
    push_cast; first | rw [sq_abs, sq_abs] | rw [Int.natAbs_sq, Int.natAbs_sq]
  have hn : p = X.natAbs ^ 2 + 3 * Y.natAbs ^ 2 := by exact_mod_cast h.trans e.symm
  obtain ⟨h1, h2⟩ := uniq_nat p A B _ _ hp h3 hAB hn
  constructor
  · rw [← Int.natAbs_sq X, h1]
  · rw [← Int.natAbs_sq Y, h2]

lemma final_alg (p A B : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (hAB : p = A ^ 2 + 3 * B ^ 2)
    (m n : ℤ) (hpmn : (p:ℤ) = m ^ 2 - m * n + n ^ 2) (a : ℤ) (ha : a = n - 2 * m) :
    ∃ q : ℤ, (q = 2 * (B : ℤ) ∨ q = (A : ℤ) - B ∨ q = (A : ℤ) + B) ∧
        a ^ 2 = 4 * (p : ℤ) - 3 * q ^ 2 := by
  have hpZ : (p:ℤ) = (A:ℤ) ^ 2 + 3 * (B:ℤ) ^ 2 := by exact_mod_cast hAB
  obtain ⟨s, hs | hs⟩ := Int.even_or_odd' n
  · obtain ⟨h1, _⟩ := uniq_int p A B hp h3 hAB (m - s) s (by rw [hpmn, hs]; ring)
    refine ⟨2 * B, Or.inl rfl, ?_⟩
    rw [ha, hs]
    linear_combination 4 * h1 - 4 * hpZ
  · obtain ⟨t, ht | ht⟩ := Int.even_or_odd' m
    · obtain ⟨h1, h2⟩ := uniq_int p A B hp h3 hAB (n - t) t (by rw [hpmn, ht]; ring)
      have key : n - 2 * m = (n - t) - 3 * t := by rw [ht]; ring
      rcases sq_cases _ _ h1 with e1 | e1 <;> rcases sq_cases _ _ h2 with e2 | e2
      · exact ⟨_, Or.inr (Or.inr rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inr rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
    · obtain ⟨h1, h2⟩ := uniq_int p A B hp h3 hAB (n + (t - s)) (t - s)
        (by rw [hpmn, ht, hs]; ring)
      have key : n - 2 * m = -(n + (t - s)) - 3 * (t - s) := by rw [ht, hs]; ring
      rcases sq_cases _ _ h1 with e1 | e1 <;> rcases sq_cases _ _ h2 with e2 | e2
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inr rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inr rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [ha, key, e1, e2, hpZ]; ring⟩

/-! Character part -/

lemma cube_cases (ω z : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (hz : z ^ 3 = 1) :
    z = 1 ∨ z = ω ∨ z = ω ^ 2 := by
  have : (z - 1) * ((z - ω) * (z - ω ^ 2)) = 0 := by
    linear_combination hz + (z - 1) * (ω - 1 - z) * hω
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · rcases mul_eq_zero.mp h with h | h
    · right; left; linear_combination h
    · right; right; linear_combination h

lemma sq_one_cases (z : ℂ) (hz : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma char_pow {F : Type*} [Field F] (χ : MulChar F ℂ) {n : ℕ} (hn : n ≠ 0) (hχ : χ ^ n = 1)
    {u : F} (hu : u ≠ 0) : χ u ^ n = 1 := by
  rw [← MulChar.pow_apply' χ hn, hχ]
  exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)

lemma count_roots {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 0 < n)
    (h : F → ℕ) (h0 : h 0 = 1) (hh : ∀ u x : F, u ≠ 0 → x ^ n = u → n ≤ h u)
    (hsum : ∑ u, h u = Fintype.card F) (u : F) :
    (univ.filter (fun x : F => x ^ n = u)).card = h u := by
  have hle : ∀ u ∈ (univ : Finset F), (univ.filter (fun x : F => x ^ n = u)).card ≤ h u := by
    intro u _
    by_cases hu : u = 0
    · subst hu
      have : (univ.filter (fun x : F => x ^ n = 0)) = {0} := by
        ext x; simp [pow_eq_zero_iff hn.ne']
      rw [this, h0]; simp
    · rcases (univ.filter (fun x : F => x ^ n = u)).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · rw [he]; simp
      · have hx' : x ^ n = u := (mem_filter.mp hx).2
        refine le_trans ?_ (hh u x hu hx')
        calc (univ.filter (fun x : F => x ^ n = u)).card
            ≤ (Polynomial.nthRoots n u).toFinset.card := by
              apply Finset.card_le_card
              intro y hy
              rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
              exact (mem_filter.mp hy).2
          _ ≤ Multiset.card (Polynomial.nthRoots n u) := Multiset.toFinset_card_le _
          _ ≤ n := Polynomial.card_nthRoots n u
  have htot : ∑ u, (univ.filter (fun x : F => x ^ n = u)).card = Fintype.card F := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (by intro x _; exact mem_univ (x ^ n))).symm
  exact (Finset.sum_eq_sum_iff_of_le hle).mp (htot.trans hsum.symm) u (mem_univ u)

lemma count_char {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 0 < n)
    (χ : MulChar F ℂ) (hχn : χ ^ n = 1) (P : ℂ → ℂ) (hP0 : P 0 = 1) (hP1 : P 1 = n)
    (hPo : ∀ u : F, u ≠ 0 → χ u ≠ 1 → P (χ u) = 0)
    (hsum : ∑ u, P (χ u) = Fintype.card F) (u : F) :
    ((univ.filter (fun x : F => x ^ n = u)).card : ℂ) = P (χ u) := by
  classical
  have hcast : ∀ u : F,
      (((if u = 0 then 1 else if χ u = 1 then n else 0 : ℕ)) : ℂ) = P (χ u) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [MulChar.map_zero, hP0]
    · by_cases h1 : χ u = 1
      · simp [hu, h1, hP1]
      · simp [hu, h1, hPo u hu h1]
  have hc := count_roots n hn (fun u => if u = 0 then 1 else if χ u = 1 then n else 0)
    (by simp) (by
      intro u x hu hx
      have hx0 : x ≠ 0 := by
        rintro rfl; apply hu; rw [← hx]; exact zero_pow hn.ne'
      have : χ u = 1 := by rw [← hx, map_pow]; exact char_pow χ hn.ne' hχn hx0
      simp [hu, this]) (by
      have : ((∑ u, (if u = 0 then 1 else if χ u = 1 then n else 0 : ℕ) : ℕ) : ℂ)
          = Fintype.card F := by
        rw [Nat.cast_sum]
        rw [Finset.sum_congr rfl (fun u _ => hcast u)]
        exact hsum
      exact_mod_cast this) u
  rw [hc]; exact hcast u

lemma sum_fiber {F : Type*} [Fintype F] [DecidableEq F] (f : F → ℂ) (g : F → F) :
    ∑ x, f (g x) = ∑ u, ((univ.filter (fun x => g x = u)).card : ℂ) * f u := by
  calc ∑ x, f (g x) = ∑ x, ∑ u, (if g x = u then f u else 0) := by simp
    _ = ∑ u, ∑ x, (if g x = u then f u else 0) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma subst_sum {p : ℕ} [Fact p.Prime] (χ' ψ : MulChar (ZMod p) ℂ) (c : ZMod p) (hc : c ≠ 0) :
    ∑ u, χ' u * ψ (u + c) = χ' (-c) * ψ c * jacobiSum χ' ψ := by
  rw [jacobiSum, Finset.mul_sum]
  symm
  apply Fintype.sum_bijective (fun t => -c * t) (mulLeft_bijective₀ (-c) (neg_ne_zero.mpr hc))
  intro t
  have : -c * t + c = c * (1 - t) := by ring
  try beta_reduce
  rw [map_mul, this, map_mul]; ring

lemma term_lemma (ω c d : ℂ) (hω2 : ω ^ 2 + ω + 1 = 0)
    (hc : c = 0 ∨ c = 1 ∨ c = ω ∨ c = ω ^ 2) (hd : ∃ k : ℤ, d = k) :
    ∃ m n : ℤ, c * d = m + n * ω ∧ c ^ 2 * d = m + n * ω ^ 2 := by
  obtain ⟨k, rfl⟩ := hd
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by simp, by simp⟩
  · exact ⟨k, 0, by simp, by simp⟩
  · exact ⟨0, k, by push_cast; ring, by push_cast; ring⟩
  · refine ⟨-k, -k, ?_, ?_⟩
    · push_cast; linear_combination (k:ℂ) * hω2
    · push_cast; linear_combination (k:ℂ) * (ω ^ 2 - ω + 1) * hω2

lemma numSol_eq (p : ℕ) [Fact p.Prime] [NeZero p] :
    OMA.S_oeis_a271228.numSol p =
      (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card := by
  unfold OMA.S_oeis_a271228.numSol
  apply Finset.card_nbij' (fun xy : ℕ × ℕ => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy : ZMod p × ZMod p => (xy.1.val, xy.2.val))
  · intro xy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and] at hxy ⊢
    have := (ZMod.natCast_eq_natCast_iff' (xy.2 ^ 2) (xy.1 ^ 3 + 17) p).mpr hxy.2
    push_cast at this
    exact this
  · intro xy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and] at hxy ⊢
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    simpa using hxy
  · intro xy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hxy.1.1, Nat.mod_eq_of_lt hxy.1.2]
  · intro xy _
    simp

lemma card_split (p : ℕ) [Fact p.Prime] [NeZero p] :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card
      = ∑ x : ZMod p, (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 17)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

lemma trace_form (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    ∃ m n : ℤ, (p:ℤ) = m ^ 2 - m * n + n ^ 2 ∧
      (p:ℤ) - (OMA.S_oeis_a271228.numSol p : ℤ) = n - 2 * m := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω21 : ω ^ 2 ≠ 1 := fun h => hω1 (by linear_combination hω3 - ω * h)
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨χ, hχ⟩ : ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 3 := by
    have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [hcard]; omega
    first
    | exact MulChar.exists_mulChar_orderOf (ZMod p) hd hω
    | exact MulChar.exists_mulChar_orderOf hd hω
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MulChar (ZMod p) ℂ, orderOf ψ = 2 := by
    have hd : 2 ∣ Fintype.card (ZMod p) - 1 := by rw [hcard]; omega
    have hm : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
    first
    | exact MulChar.exists_mulChar_orderOf (ZMod p) hd hm
    | exact MulChar.exists_mulChar_orderOf hd hm
  have hχ3 : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have hψ2 : ψ ^ 2 = 1 := by rw [← hψ]; exact pow_orderOf_eq_one ψ
  have hχ1 : χ ≠ 1 := by intro h; rw [h, orderOf_one] at hχ; norm_num at hχ
  have hψ1 : ψ ≠ 1 := by intro h; rw [h, orderOf_one] at hψ; norm_num at hψ
  have hχsq : χ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this; norm_num at this
  have hχψ : χ * ψ ≠ 1 := by
    intro h
    have : χ = ψ⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this, orderOf_inv, hψ] at hχ; norm_num at hχ
  have hχinv : χ⁻¹ = χ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    have : χ * χ ^ 2 = χ ^ 3 := (pow_succ' χ 2).symm
    rw [this, hχ3]
  have hψinv : ψ⁻¹ = ψ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← sq]; exact hψ2
  have hJ : jacobiSum χ ψ * jacobiSum (χ ^ 2) ψ = p := by
    have hr : ringChar ℂ ≠ ringChar (ZMod p) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.ne_zero.symm
    have := jacobiSum_mul_jacobiSum_inv hr hχ1 hψ1 hχψ
    rw [hχinv, hψinv, hcard] at this
    exact this
  have hχval : ∀ u : ZMod p, u ≠ 0 → χ u = 1 ∨ χ u = ω ∨ χ u = ω ^ 2 := fun u hu =>
    cube_cases ω _ hω2 (char_pow χ (by norm_num) hχ3 hu)
  have hψval : ∀ u : ZMod p, u ≠ 0 → ψ u = 1 ∨ ψ u = -1 := fun u hu =>
    sq_one_cases _ (char_pow ψ (by norm_num) hψ2 hu)
  have hχsum2 : ∑ u, χ u ^ 2 = 0 := by
    simp_rw [← MulChar.pow_apply' χ two_ne_zero]
    exact MulChar.sum_eq_zero_of_ne_one hχsq
  -- counting
  have hcube : ∀ u : ZMod p,
      ((univ.filter (fun x : ZMod p => x ^ 3 = u)).card : ℂ) = 1 + χ u + χ u ^ 2 := by
    intro u
    refine count_char 3 (by norm_num) χ hχ3 (fun z => 1 + z + z ^ 2) (by simp) (by norm_num)
      ?_ ?_ u
    · intro v hv h1
      rcases hχval v hv with h | h | h
      · exact absurd h h1
      · simp only [h]; linear_combination hω2
      · simp only [h]; linear_combination (ω ^ 2 - ω + 1) * hω2
    · try beta_reduce
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hχ1,
        hχsum2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
  have hsq : ∀ v : ZMod p,
      ((univ.filter (fun y : ZMod p => y ^ 2 = v)).card : ℂ) = 1 + ψ v := by
    intro v
    refine count_char 2 (by norm_num) ψ hψ2 (fun z => 1 + z) (by simp) (by norm_num)
      ?_ ?_ v
    · intro w hw h1
      rcases hψval w hw with h | h
      · exact absurd h h1
      · simp only [h]; ring
    · try beta_reduce
      rw [Finset.sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hψ1,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, add_zero]
  have h17 : (17 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((17 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp h'
    omega
  have hshift : ∑ u : ZMod p, ψ (u + 17) = 0 := by
    rw [Fintype.sum_equiv (Equiv.addRight (17 : ZMod p)) (fun u => ψ (u + 17)) (fun v => ψ v)
      (fun x => rfl)]
    exact MulChar.sum_eq_zero_of_ne_one hψ1
  have hS : ∑ x : ZMod p, ψ (x ^ 3 + 17) =
      (∑ u, χ u * ψ (u + 17)) + (∑ u, χ u ^ 2 * ψ (u + 17)) := by
    have hf := sum_fiber (fun u => ψ (u + 17)) (fun x : ZMod p => x ^ 3)
    try beta_reduce at hf
    rw [hf]
    calc ∑ u : ZMod p, ((univ.filter (fun x : ZMod p => x ^ 3 = u)).card : ℂ) * ψ (u + 17)
        = ∑ u : ZMod p, (ψ (u + 17) + χ u * ψ (u + 17) + χ u ^ 2 * ψ (u + 17)) := by
          refine Finset.sum_congr rfl (fun u _ => ?_); rw [hcube u]; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, zero_add]
  have hN : ((OMA.S_oeis_a271228.numSol p : ℕ) : ℂ) =
      p + ((∑ u, χ u * ψ (u + 17)) + (∑ u, χ u ^ 2 * ψ (u + 17))) := by
    rw [numSol_eq p, card_split p, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun x _ => hsq (x ^ 3 + 17))]
    rw [Finset.sum_add_distrib, hS, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      mul_one]
  have hTT : (∑ u, χ u * ψ (u + 17)) * (∑ u, χ u ^ 2 * ψ (u + 17)) = p := by
    have e2 : ∑ u, χ u ^ 2 * ψ (u + 17) = ∑ u, (χ ^ 2) u * ψ (u + 17) := by
      simp_rw [MulChar.pow_apply' χ two_ne_zero]
    rw [e2, subst_sum χ ψ 17 h17, subst_sum (χ ^ 2) ψ 17 h17, MulChar.pow_apply' χ two_ne_zero]
    have hc3 : χ (-17) ^ 3 = 1 := char_pow χ (by norm_num) hχ3 (neg_ne_zero.mpr h17)
    have hd2 : ψ 17 ^ 2 = 1 := char_pow ψ (by norm_num) hψ2 h17
    calc _ = (χ (-17)) ^ 3 * ψ 17 ^ 2 * (jacobiSum χ ψ * jacobiSum (χ ^ 2) ψ) := by ring
      _ = p := by rw [hc3, hd2, hJ]; ring
  have hψint : ∀ v : ZMod p, ∃ k : ℤ, ψ v = k := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by rw [hv, MulChar.map_zero]; simp⟩
    · rcases hψval v hv with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
  have hχval' : ∀ u : ZMod p, χ u = 0 ∨ χ u = 1 ∨ χ u = ω ∨ χ u = ω ^ 2 := by
    intro u
    by_cases hu : u = 0
    · left; rw [hu]; exact MulChar.map_zero χ
    · right; exact hχval u hu
  have hint : ∀ s : Finset (ZMod p), ∃ m n : ℤ,
      ∑ u ∈ s, χ u * ψ (u + 17) = m + n * ω ∧ ∑ u ∈ s, χ u ^ 2 * ψ (u + 17) = m + n * ω ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨m, n, h1, h2⟩ := ih
      obtain ⟨m', n', h1', h2'⟩ := term_lemma ω (χ a) (ψ (a + 17)) hω2 (hχval' a) (hψint _)
      refine ⟨m' + m, n' + n, ?_, ?_⟩
      · rw [Finset.sum_insert ha, h1, h1']; push_cast; ring
      · rw [Finset.sum_insert ha, h2, h2']; push_cast; ring
  obtain ⟨m, n, hm1, hm2⟩ := hint univ
  refine ⟨m, n, ?_, ?_⟩
  · have : ((p:ℤ) : ℂ) = ((m ^ 2 - m * n + n ^ 2 : ℤ) : ℂ) := by
      push_cast
      rw [← hTT, hm1, hm2]
      linear_combination ((m:ℂ) * n + (n:ℂ) ^ 2 * (ω - 1)) * hω2
    exact_mod_cast this
  · have : (((p:ℤ) - (OMA.S_oeis_a271228.numSol p : ℤ) : ℤ) : ℂ) = ((n - 2 * m : ℤ) : ℂ) := by
      push_cast
      rw [hN, hm1, hm2]
      linear_combination (-(n:ℂ)) * hω2
    exact_mod_cast this

end OMA.A271228Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a271228.main := by
  intro p hp h3 A B hAB
  obtain ⟨m, n, hpmn, hN⟩ := OMA.A271228Proof.trace_form p hp h3
  exact OMA.A271228Proof.final_alg p A B hp h3 hAB m n hpmn _ hN
