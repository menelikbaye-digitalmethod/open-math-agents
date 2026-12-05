import OMAStatements.S_oeis_a097324

/-! Disproof of the equipartition assertion in Ralf Stephan's OEIS A097324 conjecture.
Sources: https://oeis.org/A097324 and https://oeis.org/A067655. -/

namespace A097324Arithmetic

open Finset

def numerator (n : ℕ) : ℕ :=
  ∑ j ∈ range n, ((n - 1).descFactorial j / j.factorial) *
    n.descFactorial j * 2 ^ (n - j)

theorem numerator_eq (n : ℕ) :
    numerator n = ∑ j ∈ range n, (n - 1).choose j * n.descFactorial j * 2 ^ (n - j) := by
  simp only [numerator, Nat.choose_eq_descFactorial_div_factorial]

theorem numerator_div_factorial (n : ℕ) :
    (numerator n : ℚ) / (n.factorial : ℚ) =
      ∑ k ∈ Icc 1 n, (((n - 1).choose (k - 1) : ℕ) : ℚ) * 2 ^ k / (k.factorial : ℚ) := by
  rw [numerator_eq, Nat.cast_sum, sum_div]
  refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    simp only [mem_range] at hi hj
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨n - k, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [mem_range] at hj
    have hchoose : (n - 1).choose j = (n - 1).choose (n - j - 1) := by
      rw [show n - j - 1 = n - 1 - j by omega, Nat.choose_symm (by omega : j ≤ n - 1)]
    have hfac : (((n - j).factorial : ℕ) : ℚ) * (n.descFactorial j : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial (by omega : j ≤ n)
    push_cast
    rw [hchoose, ← hfac]
    have hf : (((n - j).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hg : (n.descFactorial j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    field_simp

private theorem desc_congr {p n r j : ℕ} (h : n ≡ r [MOD p])
    (hn : j ≤ n) (hr : j ≤ r) : n.descFactorial j ≡ r.descFactorial j [MOD p] := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    simp only [Nat.descFactorial_succ]
    exact (Nat.ModEq.sub (by omega : j ≤ n) (by omega : j ≤ r) h (Nat.ModEq.refl j)).mul
      (ih (by omega) (by omega))

private theorem desc_zero {p n r j : ℕ} (h : n ≡ r [MOD p])
    (hn : r ≤ n) (hj : r < j) : p ∣ n.descFactorial j := by
  have hdiv : p ∣ n - r := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa using h.sub hn (Nat.le_refl r) (Nat.ModEq.refl r)
  rw [← Nat.descFactorial_mul_descFactorial (n := n) (Nat.succ_le_of_lt hj)]
  rw [Nat.descFactorial_succ]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _

theorem numerator_cast_of_residue {p n r : ℕ} (hp : p.Prime) (hr : 0 < r) (hrp : r < p)
    (hrn : r ≤ n) (hmod : n ≡ r [MOD p]) :
    (numerator n : ZMod p) = (2 : ZMod p) ^ (n - r) * (numerator r : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [numerator_eq, numerator_eq]
  push_cast
  rw [mul_sum]
  let term (m j : ℕ) : ZMod p :=
    ((m - 1).choose j : ZMod p) * (m.descFactorial j : ZMod p) * 2 ^ (m - j)
  change (∑ j ∈ range n, term n j) = ∑ j ∈ range r, (2 : ZMod p) ^ (n - r) * term r j
  rw [← sum_subset (range_mono hrn) (f := term n)]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have hs := hmod.sub (by omega : 1 ≤ n) (by omega : 1 ≤ r) (Nat.ModEq.refl 1)
    have hnr : (n - 1) % p = r - 1 := by
      simpa [Nat.mod_eq_of_lt (by omega : r - 1 < p)] using (show (n - 1) % p = (r - 1) % p from hs)
    have hchoose : ((n - 1).choose j : ZMod p) = ((r - 1).choose j : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      simpa [hnr, Nat.mod_eq_of_lt (by omega : j < p), Nat.div_eq_of_lt (by omega : j < p)]
        using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n - 1) (k := j) (p := p))
    have hdesc : (n.descFactorial j : ZMod p) = (r.descFactorial j : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact desc_congr hmod (by omega) (by omega)
    dsimp [term]
    rw [hchoose, hdesc, show n - j = (n - r) + (r - j) by omega, pow_add]
    ring
  · intro j hj hjr
    rw [mem_range] at hj
    have hjr' : r ≤ j := by simpa only [mem_range, not_lt] using hjr
    by_cases he : j = r
    · subst j
      have hs := hmod.sub (by omega : 1 ≤ n) (by omega : 1 ≤ r) (Nat.ModEq.refl 1)
      have hnmod : (n - 1) % p = r - 1 := by
        simpa [Nat.mod_eq_of_lt (by omega : r - 1 < p)] using (show (n - 1) % p = (r - 1) % p from hs)
      have hz : ((n - 1).choose r : ZMod p) = 0 := by
        rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff]
        simpa [hnmod, Nat.mod_eq_of_lt hrp, Nat.div_eq_of_lt hrp,
          Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)]
          using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n - 1) (k := r) (p := p))
      simp [term, hz]
    · have hz : (n.descFactorial j : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (desc_zero hmod hrn (by omega))
      simp [term, hz]

theorem den_nat_fraction (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den = b / b.gcd a := by
  rw [show ((a : ℚ) / (b : ℚ)) = Rat.divInt (a : ℤ) (b : ℤ) by simp [Rat.divInt_eq_div],
    Rat.den_divInt]
  simp [hb, Int.gcd]

theorem denominators_ne {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ≤ n) (hdiv : p ∣ numerator n) :
    ((numerator n : ℚ) / (n.factorial : ℚ)).den ≠
      ((2 : ℚ) ^ n / (n.factorial : ℚ)).den := by
  intro he
  have hn0 := Nat.factorial_ne_zero n
  have hd₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left n.factorial (numerator n))
  have hd₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left n.factorial (2 ^ n))
  have hpow : (2 : ℚ) ^ n = ((2 ^ n : ℕ) : ℚ) := by norm_cast
  rw [hpow, den_nat_fraction _ _ hn0, den_nat_fraction _ _ hn0] at he
  rw [he] at hd₁
  have hpquot : 0 < n.factorial / n.factorial.gcd (2 ^ n) := by
    rw [← den_nat_fraction _ _ hn0]
    exact Rat.den_pos _
  have heq := Nat.mul_left_cancel hpquot (hd₁.trans hd₂.symm)
  have hpdiv : p ∣ 2 ^ n := (heq ▸ Nat.dvd_gcd (Nat.dvd_factorial hp.pos hpn) hdiv).trans
    (Nat.gcd_dvd_right _ _)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdiv))

end A097324Arithmetic

namespace A097324Counting

open Finset Filter
open scoped Topology Function
open OMA.S_oeis_a097324 A097324Arithmetic

private def rows : List (ℕ × List ℕ) :=
  [(11, [3, 7]), (19, [4]), (23, [12, 17]), (29, [12]), (37, [16]), (43, [10]),
   (47, [6, 16, 41]), (53, [35, 46]), (59, [12]), (67, [22]), (71, [36]), (89, [72]),
   (97, [77]), (101, [62]), (103, [47]), (107, [85]), (127, [23, 74]), (131, [89]),
   (137, [128]), (139, [54, 113]), (151, [35, 61]), (157, [5])]

private abbrev RowIndex := Fin rows.length

private def row (i : RowIndex) : ℕ × List ℕ := rows.get i

private def p (i : RowIndex) : ℕ := (row i).1

private def M : ℕ := (rows.map Prod.fst).prod

private def C : ℕ := (rows.map (fun x => x.1 - x.2.length)).prod

private theorem M_value : M = 11191602872776565268945313652425687809469 := by decide

private theorem C_value : C = 5566992078240662993997561216368640000000 := by decide

private theorem M_large : 157 ≤ M := by rw [M_value]; norm_num

private theorem M_pos : 0 < M := lt_of_lt_of_le (by decide) M_large

private theorem C_le_M : C ≤ M := by rw [C_value, M_value]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem row_checks : ∀ i : RowIndex, (p i).Prime ∧ 2 < p i ∧ p i ≤ 157 ∧
    ∀ r ∈ (row i).2, 0 < r ∧ r < p i ∧ numerator r % p i = 0 := by
  decide +kernel

private theorem row_coprime : rows.Pairwise (Nat.Coprime on Prod.fst) := by decide

private theorem inSeq_of_residue {n : ℕ} (hn : 157 ≤ n) (i : RowIndex)
    (hr : n % p i ∈ (row i).2) : InSeq n := by
  obtain ⟨hp, hp2, hp157, hh⟩ := row_checks i
  obtain ⟨hr0, hrp, hrzero⟩ := hh _ hr
  have hpn : p i ≤ n := hp157.trans hn
  have hdiv : p i ∣ numerator n := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [numerator_cast_of_residue hp hr0 hrp (Nat.le_of_lt (hrp.trans_le hpn))
      (show n ≡ n % p i [MOD p i] from Nat.mod_mod _ _ |>.symm)]
    rw [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hrzero), mul_zero]
  refine ⟨by omega, ?_⟩
  rw [← numerator_div_factorial]
  exact denominators_ne hp (by omega) hpn hdiv

private def Allowed (i : RowIndex) := {x : Fin (p i) // x.val ∉ (row i).2}

private instance (i : RowIndex) : Fintype (Allowed i) := by
  unfold Allowed
  infer_instance

set_option maxRecDepth 4096 in
private theorem allowed_card_one :
    ∀ i : RowIndex, Fintype.card (Allowed i) = p i - (row i).2.length := by
  decide +kernel

private theorem allowed_card : Fintype.card (∀ i : RowIndex, Allowed i) = C := by
  rw [Fintype.card_pi]
  simp_rw [allowed_card_one]
  decide +kernel

private theorem count_block (b : ℕ) (hb : 157 ≤ b) :
    M - C ≤ ((Ioc b (b + M)).filter InSeq).card := by
  classical
  let block := Ioc b (b + M)
  let bad := block.filter (fun n => ¬ InSeq n)
  let f : bad → ∀ i : RowIndex, Allowed i := fun n i =>
    ⟨⟨n.1 % p i, Nat.mod_lt _ (row_checks i).1.pos⟩, by
      intro hn
      have hn' := (mem_filter.mp n.2).1
      have hbn : b < n.1 := (mem_Ioc.mp hn').1
      exact (mem_filter.mp n.2).2 (inSeq_of_residue (by omega) i hn)⟩
  have hf : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    have hmod : (u : ℕ) ≡ (v : ℕ) [MOD M] := (Nat.modEq_list_map_prod_iff row_coprime).2 (by
      intro t ht
      obtain ⟨i, hi⟩ := List.get_of_mem ht
      have hi' := congrArg (fun a : ∀ i : RowIndex, Allowed i => (a i).val.val) he
      change (u : ℕ) % p i = (v : ℕ) % p i at hi'
      change row i = t at hi
      change (u : ℕ) % (row i).1 = (v : ℕ) % (row i).1 at hi'
      rw [hi] at hi'
      exact hi')
    have hu := mem_Ioc.mp (mem_filter.mp u.2).1
    have hv := mem_Ioc.mp (mem_filter.mp v.2).1
    have hu' : (u : ℕ) - (b + 1) < M := by omega
    have hv' : (v : ℕ) - (b + 1) < M := by omega
    have hshift := hmod.sub_right (by omega : b + 1 ≤ (u : ℕ))
      (by omega : b + 1 ≤ (v : ℕ))
    have heq := hshift.eq_of_lt_of_lt hu' hv'
    omega
  have hbad := Fintype.card_le_of_injective f hf
  rw [allowed_card] at hbad
  have hs : bad.card ≤ C := by simpa only [Fintype.card_coe] using hbad
  have hsum := card_filter_add_card_filter_not (s := block) InSeq
  have hcard : block.card = M := by simp [block, Nat.card_Ioc]
  change M - C ≤ (block.filter InSeq).card
  change (block.filter InSeq).card + bad.card = block.card at hsum
  omega

private def Ncount (n : ℕ) : ℕ := ((Icc 1 n).filter InSeq).card

private theorem count_multiples (k : ℕ) : (k - 1) * (M - C) ≤ Ncount (k * M) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    have hb : 157 ≤ k * M := by
      have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      exact M_large.trans (by simpa using Nat.mul_le_mul_right M hk')
    have hblock := count_block (k * M) hb
    have hset : Icc 1 ((k + 1) * M) = Icc 1 (k * M) ∪ Ioc (k * M) (k * M + M) := by
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc, Nat.add_mul, Nat.one_mul]
      omega
    have hd : Disjoint ((Icc 1 (k * M)).filter InSeq) ((Ioc (k * M) (k * M + M)).filter InSeq) := by
      rw [disjoint_left]
      intro n h₁ h₂
      have h₁' := (mem_Icc.mp (mem_filter.mp h₁).1).2
      have h₂' := (mem_Ioc.mp (mem_filter.mp h₂).1).1
      omega
    have he : Ncount ((k + 1) * M) = Ncount (k * M) +
        ((Ioc (k * M) (k * M + M)).filter InSeq).card := by
      unfold Ncount
      rw [hset, filter_union, card_union_of_disjoint hd]
    rw [he, Nat.add_sub_cancel]
    calc
      k * (M - C) = (k - 1) * (M - C) + (M - C) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ _ := Nat.add_le_add ih hblock

private theorem ratio_ge (k : ℕ) (hk : 1000 ≤ k) :
    (501 : ℝ) / 1000 ≤ (Ncount (k * M) : ℝ) / ((k * M : ℕ) : ℝ) := by
  have hkR : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM : 0 < ((k * M : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega : 0 < k) M_pos)
  apply (le_div_iff₀ hM).2
  have hcert : ((501 : ℝ) / 1000) * (M : ℝ) ≤
      ((999 : ℝ) / 1000) * ((M - C : ℕ) : ℝ) := by
    rw [Nat.cast_sub C_le_M, M_value, C_value]
    norm_num
  have hscale : ((999 : ℝ) / 1000) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hcount := count_multiples k
  have hcountR : ((k - 1 : ℕ) : ℝ) * ((M - C : ℕ) : ℝ) ≤
      (Ncount (k * M) : ℝ) := by exact_mod_cast hcount
  calc
    ((501 : ℝ) / 1000) * ((k * M : ℕ) : ℝ) =
        (k : ℝ) * (((501 : ℝ) / 1000) * (M : ℝ)) := by push_cast; ring
    _ ≤ (k : ℝ) * (((999 : ℝ) / 1000) * ((M - C : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg k)
    _ = (((999 : ℝ) / 1000) * (k : ℝ)) * ((M - C : ℕ) : ℝ) := by ring
    _ ≤ ((k : ℝ) - 1) * ((M - C : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
    _ ≤ _ := by simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hcountR

theorem not_half_density :
    ¬ Tendsto (fun n : ℕ => (Ncount n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  intro ht
  have hlt := ht.eventually_lt_const (show (1 / 2 : ℝ) < 501 / 1000 by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hlt
  let k := max B 1000
  have hk₁ : B ≤ k * M := by
    have hmul : k * 1 ≤ k * M := Nat.mul_le_mul_left k M_pos
    rw [Nat.mul_one] at hmul
    exact (le_max_left B 1000).trans hmul
  exact (not_lt_of_ge (ratio_ge k (le_max_right B 1000))) (hB (k * M) hk₁)

end A097324Counting

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a097324.main) := by
  intro h
  exact A097324Counting.not_half_density h.2.1
