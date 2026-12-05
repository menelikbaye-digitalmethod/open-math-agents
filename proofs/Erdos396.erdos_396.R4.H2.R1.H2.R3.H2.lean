import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R3.H2
-- Credit: @Rexarrior
-- Uses: @intellicoins1 PR #80873 (square tail), @Katsurado #338455 (digit counting),
-- @Pixelstorm44 (related repeated-factor sparsity argument), @bennybuoy PR #80634 (parent).

namespace RepeatedCarry80634
open Finset

/-- Positive multiples of a modulus in a translated window have no endpoint error. -/
theorem shiftedMultiples (N i q : ℕ) :
    ((range N).filter fun n => i < n ∧ q ∣ n - i).card ≤ N / q := by
  classical
  conv_rhs => rw [← Finset.card_range (N / q)]
  apply card_le_card_of_injOn (fun n => (n-i)/q-1)
  · intro n hn
    obtain ⟨hnN, hi, hd⟩ := mem_filter.mp hn
    have he := Nat.div_mul_cancel hd
    have hb := Nat.div_le_div_right (show n-i ≤ N by
      have := mem_range.mp hnN
      omega) (c := q)
    have hp : 0 < (n-i)/q := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, zero_mul] at he
      omega
    apply mem_range.mpr
    change (n-i)/q-1 < N/q
    exact lt_of_lt_of_le (Nat.sub_lt hp (by decide)) hb
  · intro n hn m hm h
    obtain ⟨_, hi, hd⟩ := mem_filter.mp hn
    obtain ⟨_, hj, hf⟩ := mem_filter.mp hm
    have he := Nat.div_mul_cancel hd
    have hg := Nat.div_mul_cancel hf
    have hnq : (n-i)/q ≠ 0 := by intro z; rw [z, zero_mul] at he; omega
    have hmq : (m-i)/q ≠ 0 := by intro z; rw [z, zero_mul] at hg; omega
    change (n-i)/q-1 = (m-i)/q-1 at h
    have hh := congrArg (fun x : ℕ => x+1) h
    change (n-i)/q-1+1 = (m-i)/q-1+1 at hh
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnq),
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hmq)] at hh
    rw [hh] at he
    omega

private theorem sameDigits {x y p : ℕ} (d : ℕ)
    (h : ∀ j < d, x / p^j % p = y / p^j % p) : x % p^d = y % p^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ih (fun j hj => h j (by omega)), h d (by omega)]

/-- Count missing maximal digits in base b, leaving the lowest residue modulo p free. -/
theorem missingBlocks (N p b h : ℕ) (hp : 0 < p)
    (S : Finset ℕ) (hs : ∀ n ∈ S, n < N ∧ ∀ j < h, n / p / b^j % b < b-1) :
    S.card ≤ (N/(p*b^h)+1)*p*(b-1)^h := by
  classical
  let f (x : S) : Fin (N/(p*b^h)+1) × Fin p × (Fin h → Fin (b-1)) :=
    (⟨x.val/(p*b^h), Nat.lt_succ_of_le (Nat.div_le_div_right (hs x x.property).1.le)⟩,
      ⟨x.val%p, Nat.mod_lt _ hp⟩, fun j => ⟨_, (hs x x.property).2 j j.isLt⟩)
  have inj : Function.Injective f := by
    intro x y he
    have top := congrArg (fun z => z.1.val) he
    change x.val/(p*b^h) = y.val/(p*b^h) at top
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at top
    have bot := congrArg (fun z => z.2.1.val) he
    change x.val%p = y.val%p at bot
    have mid : x.val/p % b^h = y.val/p % b^h :=
      sameDigits h (fun j hj => congrArg (fun z => (z.2.2 ⟨j,hj⟩).val) he)
    have hxy : x.val/p = y.val/p := by
      calc
        _ = _ := (Nat.mod_add_div (x.val/p) (b^h)).symm
        _ = _ := by rw [top,mid]
        _ = _ := Nat.mod_add_div _ _
    apply Subtype.ext
    calc
      _ = _ := (Nat.mod_add_div x.val p).symm
      _ = _ := by rw [bot,hxy]
      _ = _ := Nat.mod_add_div _ _
  simpa [Fintype.card_prod,Fintype.card_fun,mul_assoc] using Fintype.card_le_of_injective f inj

def carries (p n : ℕ) := ((Icc 2 (Nat.log p (2*n))).filter
  fun j => p^j ≤ 2*(n % p^j)).card

theorem blockCarries {n p A j : ℕ} (hp : 2 ≤ p)
    (hm : n / p / (p^A)^j % (p^A) = p^A-1) : A ≤ carries p n := by
  classical
  let s := 1+A*j
  let l := p^s
  have hl : l = p*(p^A)^j := by simp [l,s,pow_add,pow_mul]
  have hx : (n/l+1) % p^A = 0 := by
    rw [hl, ← Nat.div_div_eq_div_mul, Nat.add_mod, hm]
    have hpos : 0 < p^A := pow_pos (by omega) _
    by_cases ha : p^A = 1
    · simp [ha]
    · rw [Nat.mod_eq_of_lt (show 1 < p^A by omega),
        Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hd := Nat.dvd_of_mod_eq_zero hx
  unfold carries
  rw [← card_range A]
  apply card_le_card_of_injOn (fun t => s+(t+1))
  · intro t ht
    have htA := mem_range.mp ht
    have hd' : p^(t+1) ∣ n/l+1 := dvd_trans (pow_dvd_pow p (by omega)) hd
    let q := p^(t+1)
    have hq : 2 ≤ q := by
      dsimp [q]; exact le_trans hp (Nat.le_self_pow (by omega) p)
    have hzero : (n/l % q + 1) % q = 0 := by
      rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hd'
    have hsmall := Nat.mod_lt (n/l) (show 0<q by omega)
    have he : n/l % q + 1 = q := by
      by_contra h
      rw [Nat.mod_eq_of_lt (by omega)] at hzero
      omega
    have hhit : p^(s+(t+1)) ≤ 2*(n%p^(s+(t+1))) := by
      rw [pow_add]; change l*q ≤ 2*(n%(l*q))
      rw [Nat.mod_mul]
      have hh := Nat.mul_le_mul_left l (show q ≤ 2*(n/l%q) by omega)
      exact hh.trans (by rw [mul_left_comm l 2]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [s]; omega,
      Nat.le_log_of_pow_le (by omega) (hhit.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))⟩,hhit⟩
  · intro x _ y _ h
    dsimp at h
    omega

/-- From @intellicoins1, PR #80873, OMA.Fable.sum_inv_sq_floor. -/
theorem sum_inv_sq_floor (T B S : ℕ) (hB : 0 < B) :
    ∑ n ∈ Finset.Ioc B S, T / n ^ 2 ≤ T / B := by
  rcases Nat.lt_or_ge S B with hSB | hSB
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp
  have hB0 : B ≠ 0 := by omega
  rw [Nat.le_div_iff_mul_le hB]
  have h1 : ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    calc ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((n ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by rw [Nat.cast_pow, div_eq_mul_inv]
  have h2 : ∑ n ∈ Finset.Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) ≤ (T : ℝ) * ((B : ℝ)⁻¹) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    have h3 := sum_Ioc_inv_sq_le_sub (α := ℝ) hB0 hSB
    have h4 : (0 : ℝ) ≤ ((S : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg S)
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hreal : ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (T : ℝ) := by
    calc ((∑ n ∈ Finset.Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ)
        ≤ ((T : ℝ) * ((B : ℝ)⁻¹)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) hBpos.le
      _ = (T : ℝ) := by field_simp
  exact_mod_cast hreal

/-- Bernoulli's inequality with denominators cleared. -/
private theorem decay (a h : ℕ) : (a+h)*a^h ≤ a*(a+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ ((a+h)*a^h)*(a+1) := by
        have := Nat.mul_le_mul_right (a^h) (show (a+(h+1))*a ≤ (a+h)*(a+1) by nlinarith)
        simpa only [mul_assoc,mul_left_comm,mul_comm] using this
      _ ≤ _ := by simpa [mul_assoc] using Nat.mul_le_mul_right (a+1) ih

private theorem lowCard {N p A h D : ℕ} (hp : 2 ≤ p)
    (hh : 2*D*p^A ≤ h) (hN : p*(p^A)^h ≤ N) :
    D*((range N).filter fun n => carries p n < A).card ≤ N := by
  classical
  let b := p^A
  let S := (range N).filter fun n => carries p n < A
  have hb : 0 < b := pow_pos (by omega) _
  have hsub := missingBlocks N p b h (by omega) S (by
    intro n hn
    obtain ⟨hm,hc⟩ := mem_filter.mp hn
    refine ⟨mem_range.mp hm, fun j _ => ?_⟩
    have he := Nat.mod_lt (n / p / b^j) hb
    by_contra! hh'
    have hz : n / p / b^j % b = b-1 := by omega
    exact (Nat.not_le_of_lt hc) (blockCarries hp hz))
  let Q := p*b^h
  have hpos : 0 < Q := Nat.mul_pos (by omega) (pow_pos hb _)
  have hratio : (2*D)*(b-1)^h ≤ b^h := by
    by_cases he : b = 1
    · by_cases h0 : h = 0
      · change 2*D*b ≤ h at hh; simp [he,h0] at hh; simp [he,h0,hh]
      · simp [he,zero_pow h0]
    · have hp' : 0 < b-1 := by omega
      apply Nat.le_of_mul_le_mul_left (c := b-1) _ hp'
      have h1 : (b-1)*(2*D) ≤ (b-1)+h := by
        change 2*D*b ≤ h at hh
        have := Nat.mul_le_mul_left (2*D) (Nat.sub_le b 1)
        rw [mul_comm (b-1)]
        omega
      have z := decay (b-1) h
      rw [Nat.sub_add_cancel (by omega)] at z
      simpa [mul_assoc] using (Nat.mul_le_mul_right ((b-1)^h) h1).trans z
  have hbudget : 2*(D*S.card) ≤ 2*N := calc
    _ ≤ 2*(D*((N/Q+1)*p*(b-1)^h)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hsub)
    _ = (N/Q+1)*p*((2*D)*(b-1)^h) := by ring
    _ ≤ (N/Q+1)*p*b^h := Nat.mul_le_mul_left _ hratio
    _ = (N/Q+1)*Q := by simp [Q,mul_assoc]
    _ ≤ 2*N := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self N Q; change Q ≤ N at hN; omega
  change D*S.card ≤ N
  omega

theorem sparse (k C : ℕ) : ∃ T : ℕ, ∀ N ≥ T, ∀ S : Finset ℕ,
    (∀ n ∈ S, n < N ∧ ∃ p, p.Prime ∧ 2*k < p ∧ ∃ i ≤ k,
      p^2 ∣ n-i ∧ carries p n < (n-i).factorization p) → C*S.card ≤ N := by
  classical
  let P := 3*(C+1)*(k+1)
  let W := P*(P+1)
  let A := W
  let h := 2*W*P^A
  have hP : 0 < P := by dsimp [P]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨P*(P^A)^h, ?_⟩
  intro N hN S hs
  let F := fun i q => (range N).filter (fun n => i<n ∧ q ∣ n-i)
  let small := (range (P+1)).filter fun p => 2 ≤ p
  let hiSet := fun i => (Ioc P N).biUnion (fun p => F i (p^2))
  let powSet := fun i => small.biUnion (fun p => F i (p^A))
  let digSet := small.biUnion (fun p => (range N).filter fun n => carries p n < A)
  have boundSmall (f : ℕ → Finset ℕ) (hf : ∀ p ∈ small, W*(f p).card ≤ N) :
      (small.biUnion f).card ≤ N/P := by
    have hu : (small.biUnion f).card ≤ (P+1)*(N/W) := calc
      _ ≤ ∑ p ∈ small, (f p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ small, N/W := sum_le_sum fun p hp =>
        (Nat.le_div_iff_mul_le hW).mpr (by simpa [mul_comm] using hf p hp)
      _ ≤ (P+1)*(N/W) := by
        simp only [sum_const,smul_eq_mul]
        apply Nat.mul_le_mul_right
        simpa using card_filter_le (range (P+1)) (fun p => 2 ≤ p)
    apply hu.trans
    apply (Nat.le_div_iff_mul_le hP).mpr
    simpa [W,mul_assoc,mul_left_comm,mul_comm] using Nat.div_mul_le_self N W
  have hpows (i : ℕ) : (powSet i).card ≤ N/P := by
    apply boundSmall
    intro p hp
    have hp2 := (mem_filter.mp hp).2
    have hw : W ≤ p^A :=
      (Nat.lt_two_pow_self (n := W)).le.trans (Nat.pow_le_pow_left hp2 A)
    calc
      _ ≤ W*(N/p^A) := Nat.mul_le_mul_left _ (shiftedMultiples N i (p^A))
      _ ≤ p^A*(N/p^A) := Nat.mul_le_mul_right _ hw
      _ ≤ N := Nat.mul_div_le N (p^A)
  have hdigs : digSet.card ≤ N/P := by
    apply boundSmall
    intro p hp
    obtain ⟨hm,hp2⟩ := mem_filter.mp hp
    have hpp := Nat.le_of_lt_succ (mem_range.mp hm)
    exact lowCard hp2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpp A))
      ((Nat.mul_le_mul hpp (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpp A) h)).trans hN)
  have hhis (i : ℕ) : (hiSet i).card ≤ N/P := calc
    _ ≤ ∑ p ∈ Ioc P N, (F i (p^2)).card := card_biUnion_le
    _ ≤ ∑ p ∈ Ioc P N, N/p^2 := sum_le_sum fun p _ => shiftedMultiples N i (p^2)
    _ ≤ _ := sum_inv_sq_floor N P N hP
  let U := fun i => hiSet i ∪ powSet i ∪ digSet
  have cover : S ⊆ (range (k+1)).biUnion U := by
    intro n hn
    obtain ⟨hnN,p,hprime,_,i,hik,hd,hbad⟩ := hs n hn
    have hi : i<n := by
      by_contra! hh
      simp [Nat.sub_eq_zero_of_le hh] at hbad
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    by_cases hbig : P < p
    · apply mem_union_left
      apply mem_union_left
      have hpN := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hd
      have hpp : p ≤ p^2 := Nat.le_self_pow (by decide) p
      exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hbig,by omega⟩,
        mem_filter.mpr ⟨mem_range.mpr hnN,hi,hd⟩⟩
    · have hpm : p ∈ small := mem_filter.mpr ⟨mem_range.mpr (by omega),hprime.two_le⟩
      by_cases hv : A ≤ (n-i).factorization p
      · apply mem_union_left
        apply mem_union_right
        exact mem_biUnion.mpr ⟨p,hpm,mem_filter.mpr ⟨mem_range.mpr hnN,hi,
          (hprime.pow_dvd_iff_le_factorization (by omega)).mpr hv⟩⟩
      · apply mem_union_right
        exact mem_biUnion.mpr ⟨p,hpm,mem_filter.mpr ⟨mem_range.mpr hnN,by omega⟩⟩
  have total : S.card ≤ (k+1)*(3*(N/P)) := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ i ∈ range (k+1), (U i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (k+1), 3*(N/P) := by
      apply sum_le_sum
      intro i _
      have hx := card_union_le (hiSet i ∪ powSet i) digSet
      have hy := card_union_le (hiSet i) (powSet i)
      change (hiSet i ∪ powSet i ∪ digSet).card ≤ _
      have := hhis i
      have := hpows i
      omega
    _ = _ := by simp
  calc
    _ ≤ C*((k+1)*(3*(N/P))) := Nat.mul_le_mul_left _ total
    _ ≤ P*(N/P) := by
      rw [show C*((k+1)*(3*(N/P))) = (3*C*(k+1))*(N/P) by ring]
      apply Nat.mul_le_mul_right
      dsimp [P]; nlinarith
    _ ≤ N := Nat.mul_div_le N P

end RepeatedCarry80634

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3.H2 := RepeatedCarry80634.sparse
