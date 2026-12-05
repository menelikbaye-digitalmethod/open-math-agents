import OMAStatements.S_oeis_a273980

namespace Schoenfield
open OMA.S_oeis_a273980
noncomputable section

def pq : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let (p,q) := pq k; (p+2*q,p+q)

lemma pair_data (k : ℕ) : 0 < (pq k).1 ∧ 0 < (pq k).2 ∧
    Nat.Coprime (pq k).1 (pq k).2 ∧ (pq k).1 % 2 = 1 ∧
    (pq k).2 % 2 = (k+1)%2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨p,q,h⟩ : ∃ p q, pq k=(p,q) := ⟨_,_,rfl⟩
    rw [h] at ih
    simp only [pq,h] at *
    refine ⟨by omega,by omega,?_,by omega,by omega⟩
    rw [show p+2*q=q+(p+q) by omega,Nat.coprime_add_self_left,
      Nat.coprime_add_self_right]
    exact ih.2.2.1.symm

lemma value (k : ℕ) : convergent k=(pq k).1/( (pq k).2:ℚ) := by
  induction k with
  | zero => norm_num [pq,convergent]
  | succ k ih =>
    obtain ⟨p,q,h⟩ : ∃ p q, pq k=(p,q) := ⟨_,_,rfl⟩
    have hp:=pair_data k
    rw [h] at ih hp
    simp only at ih hp
    simp only [convergent,ih,pq,h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have qp : (0:ℚ)<q := by exact_mod_cast hp.2.1
    have pp : (0:ℚ)<p := by exact_mod_cast hp.1
    field_simp; ring

lemma coords (k : ℕ) : (convergent k).num.natAbs=(pq k).1 ∧
    (convergent k).den=(pq k).2 := by
  obtain ⟨p,q,h⟩ : ∃ p q, pq k=(p,q) := ⟨_,_,rfl⟩
  have hp:=pair_data k
  rw [h] at hp;simp only at hp
  have hq : 0<(q:ℤ) := by exact_mod_cast hp.2.1
  have cop : Nat.Coprime (p:ℤ).natAbs (q:ℤ).natAbs := hp.2.2.1
  have hn:=Rat.num_div_eq_of_coprime hq cop
  have hd:=Rat.den_div_eq_of_coprime hq cop
  rw [value,h]
  simp only [Int.cast_natCast] at hn hd
  constructor
  · simp only [hn,Int.natAbs_natCast]
  · exact_mod_cast hd

lemma digit_cut (k : ℕ) : extraDigit k ↔
    ∃ m : ℕ, (pq k).2 < 10^m ∧ 10^m ≤ (pq k).1 := by
  unfold extraDigit;rw [(coords k).1,(coords k).2]
  constructor
  · intro h;refine ⟨_,(Nat.digits_length_le_iff (by decide : 1<10) _).mp le_rfl,
      (Nat.lt_digits_length_iff (by decide : 1<10) _).mp h⟩
  · rintro ⟨m,hq,hp⟩
    exact ((Nat.digits_length_le_iff (by decide : 1<10) _).2 hq).trans_lt
      ((Nat.lt_digits_length_iff (by decide : 1<10) _).2 hp)

lemma roots (k : ℕ) :
    (1+Real.sqrt 2)^(k+1)=(pq k).1+(pq k).2*Real.sqrt 2 ∧
    (1-Real.sqrt 2)^(k+1)=(pq k).1-(pq k).2*Real.sqrt 2 := by
  have sq:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  induction k with
  | zero => norm_num [pq]
  | succ k ih =>
    obtain ⟨p,q,h⟩ : ∃ p q, pq k=(p,q) := ⟨_,_,rfl⟩
    rw [h] at ih
    simp only [pq,h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [pow_succ _ (k+1),pow_succ _ (k+1),ih.1,ih.2]
    constructor <;> linear_combination (q:ℝ)*sq

end
end Schoenfield

namespace Schoenfield
open OMA.S_oeis_a273980
noncomputable section

lemma large_pair {k : ℕ} (hk : 1≤k) : 1<(pq k).1 ∧ 1<(pq k).2 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨p,q,h⟩ : ∃ p q, pq k=(p,q) := ⟨_,_,rfl⟩
  have hp:=pair_data k
  rw [h] at hp
  simp only [pq,h] at *
  omega

lemma constraints (k : ℕ) :
    |(1-Real.sqrt 2)^(k+1)|<1 ∧
    2*s k=2*((pq k).1:ℝ)-(1-Real.sqrt 2)^(k+1) ∧
    2*s k=2*Real.sqrt 2*(pq k).2+(1-Real.sqrt 2)^(k+1) := by
  have sq:=Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have pos:=Real.sqrt_nonneg 2
  constructor
  · rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨by nlinarith,by nlinarith⟩) (by omega)
  · unfold s
    obtain ⟨h₁,h₂⟩:=roots k
    rw [h₁,h₂]
    constructor <;> ring

lemma threshold {k : ℕ} (hk : 1≤k) (m : ℕ) :
    (10^m ≤ (pq k).1 → (10:ℝ)^m<s k) ∧
    ((pq k).1 < 10^m → s k<(10:ℝ)^m) ∧
    ((pq k).2 < 10^m → s k<Real.sqrt 2*10^m) ∧
    (10^m ≤ (pq k).2 → Real.sqrt 2*10^m<s k) := by
  obtain ⟨he,hs₁,hs₂⟩:=constraints k
  have el:=abs_lt.mp he
  have ppar:=(pair_data k).2.2.2.1
  have qpar:=(pair_data k).2.2.2.2
  obtain ⟨pl,ql⟩:=large_pair hk
  have evenpow (hm : m≠0) : 10^m%2=0 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm
    simp [pow_succ,Nat.mul_mod]
  have pn : 10^m≠(pq k).1 := by
    by_cases hm:m=0
    · subst m;simp only [pow_zero];omega
    · have:=evenpow hm;omega
  have rt : 1<Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have b : (10:ℝ)^m+1≤(pq k).1 := by exact_mod_cast (show 10^m+1≤(pq k).1 by omega)
    linarith
  · intro h
    have b : ((pq k).1:ℝ)+1≤(10:ℝ)^m := by exact_mod_cast h
    linarith
  · intro h
    have b : ((pq k).2:ℝ)+1≤(10:ℝ)^m := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg 2)]
  · intro h
    rcases eq_or_lt_of_le h with eq|lt
    · have hm : m≠0 := by intro hm;subst m;simp only [pow_zero] at eq;omega
      have ep:=evenpow hm
      have ee : Even (k+1) := Nat.even_iff.mpr (by omega)
      have ev:=ee.pow_pos (show 1-Real.sqrt 2≠0 by linarith)
      have eqr : (10:ℝ)^m=(pq k).2 := by exact_mod_cast eq
      rw [eqr]
      linarith
    · have b : (10:ℝ)^m+1≤(pq k).2 := by exact_mod_cast lt
      nlinarith [mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg 2)]

end
end Schoenfield

namespace Schoenfield
open OMA.S_oeis_a273980
noncomputable section

lemma digit_at_scale (k : ℕ) : extraDigit k ↔ (pq k).2 < 10^(Nat.log 10 (pq k).1) := by
  rw [digit_cut]
  constructor
  · rintro ⟨m,hq,hp⟩
    exact hq.trans_le (Nat.pow_le_pow_right (by decide : 0<10)
      (Nat.le_log_of_pow_le (by decide : 1<10) hp))
  · intro h
    exact ⟨_,h,Nat.pow_log_le_self _ (pair_data k).1.ne'⟩

lemma result : Statement := by
  intro k hk
  let m:=Nat.log 10 (pq k).1
  have tr:=threshold hk m
  have lo : (10:ℝ)^m < s k := tr.1 (Nat.pow_log_le_self _ (pair_data k).1.ne')
  have hi : s k < (10:ℝ)^(m+1) :=
    (threshold hk (m+1)).2.1 (Nat.lt_pow_succ_log_self (by decide) _)
  have base : (1:ℝ)<10 := by norm_num
  have lb:=Real.logb_lt_logb base (by positivity : (0:ℝ)<10^m) lo
  have ub:=Real.logb_lt_logb base (lt_trans (by positivity : (0:ℝ)<10^m) lo) hi
  simp only [Real.logb_pow,Real.logb_self_eq_one base,mul_one,Nat.cast_add,Nat.cast_one] at lb ub
  have fl : ⌊Real.logb 10 (s k)⌋=(m:ℤ) := by
    apply Int.floor_eq_iff.mpr
    simpa using And.intro lb.le ub
  have mm : mantissa k=s k/(10:ℝ)^m := by simp [mantissa,fl]
  have dp : (0:ℝ)<10^m := by positivity
  have mlo : 1 < mantissa k := by rw [mm,lt_div_iff₀ dp,one_mul];exact lo
  by_cases q : (pq k).2<10^m
  · have up : mantissa k<Real.sqrt 2 := by rw [mm,div_lt_iff₀ dp];exact tr.2.2.1 q
    exact ⟨iff_of_true ((digit_at_scale k).mpr q) ⟨mlo.le,up.le⟩,mlo,up.ne⟩
  · have dn : Real.sqrt 2 < mantissa k := by
      rw [mm,lt_div_iff₀ dp];exact tr.2.2.2 (le_of_not_gt q)
    exact ⟨iff_of_false (fun h=>q ((digit_at_scale k).mp h)) (fun h=>dn.not_ge h.2),mlo,dn.ne'⟩

end
end Schoenfield

theorem OMA.solution : type_of% @OMA.S_oeis_a273980.main := Schoenfield.result
