import OMAStatements.S_oeis_a384955

/-! Multinomial coefficients can be built one digit at a time. When the running
digit sum first crosses 16 or 25, the corresponding binomial coefficient is
divisible by 2 or 5 respectively. A bounded enumeration of digit multisets
settles all digit sums through 24, regardless of the number of decimal zeros. -/
namespace OMA.R_oeis_a384955_R1

open OMA.S_oeis_a384955

private def coeff : List ℕ → ℕ
  | [] => 1
  | d :: ds => (ds.sum+d).choose d * coeff ds

private theorem factorial_eq (ds : List ℕ) :
    ds.sum.factorial = coeff ds * (ds.map Nat.factorial).prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.sum_cons,List.map_cons,List.prod_cons,coeff]
    rw [Nat.add_comm d ds.sum, ← Nat.add_choose_mul_factorial_mul_factorial ds.sum d,ih]
    ring

private theorem den_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod := by
  induction ds with
  | nil => decide
  | cons d ds ih => exact Nat.mul_pos (Nat.factorial_pos d) ih

private theorem a_eq (n : ℕ) : a n = coeff (Nat.digits 10 n) := by
  dsimp only [a]
  rw [factorial_eq,Nat.mul_div_cancel _ (den_pos _)]

private theorem forced {B p : ℕ} (hB : 0 < B)
    (test : ∀ s : Fin B, ∀ d : Fin 10, B ≤ s.val+d.val → p ∣ (s.val+d.val).choose d.val)
    (ds : List ℕ) (digits : ∀ d ∈ ds, d < 10) (cross : B ≤ ds.sum) : p ∣ coeff ds := by
  induction ds with
  | nil => simp at cross; omega
  | cons d ds ih =>
    by_cases he : B ≤ ds.sum
    · exact dvd_mul_of_dvd_right (ih (fun k hk => digits k (by simp [hk])) he) _
    · have h := test ⟨ds.sum,by omega⟩ ⟨d,digits d (by simp)⟩ (by simpa [Nat.add_comm] using cross)
      exact dvd_mul_of_dvd_left h _

/-- Possible pairs of digit sum and denominator, using digits at most d with
total at most B. Zero digits affect neither quantity. -/
private def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => [(0,1)]
  | d+1, B => (List.range (B/(d+1)+1)).flatMap fun c =>
      (pairs d (B-c*(d+1))).map fun z => (z.1+c*(d+1),z.2*(d+1).factorial^c)

private theorem separate (ds : List ℕ) (d : ℕ) (h : ∀ a ∈ ds, a ≤ d+1) :
    ∃ low : List ℕ, ∃ c : ℕ, (∀ a ∈ low, a ≤ d) ∧ ds.sum = low.sum+c*(d+1) ∧
      (ds.map Nat.factorial).prod = (low.map Nat.factorial).prod * (d+1).factorial^c := by
  induction ds with
  | nil => exact ⟨[],0,by simp,by simp,by simp⟩
  | cons a ds ih =>
    obtain ⟨low,c,hl,hs,hp⟩ := ih fun i hi => h i (by simp [hi])
    by_cases he : a=d+1
    · subst a
      refine ⟨low,c+1,hl,?_,?_⟩
      · simp only [List.sum_cons,hs]; ring
      · simp only [List.map_cons,List.prod_cons,hp,pow_succ]; ring
    · refine ⟨a::low,c,?_,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hh
        · have := h i (by simp); omega
        · exact hl _ hh
      · simp only [List.sum_cons,hs]; omega
      · simp only [List.map_cons,List.prod_cons,hp]; ring

private theorem in_pairs (ds : List ℕ) (d B : ℕ) (hd : ∀ a ∈ ds, a ≤ d) (hs : ds.sum ≤ B) :
    (ds.sum,(ds.map Nat.factorial).prod) ∈ pairs d B := by
  induction d generalizing ds B with
  | zero =>
    have hzero : ds.sum=0 ∧ (ds.map Nat.factorial).prod=1 := by
      clear hs
      induction ds with
      | nil => decide
      | cons x xs ih =>
        have hx : x=0 := Nat.eq_zero_of_le_zero (hd _ (by simp))
        have hxs := ih (fun a h => hd a (by simp [h]))
        simp [hx,hxs]
    simp [pairs,hzero]
  | succ d ih =>
    obtain ⟨low,c,hl,he,hp⟩ := separate ds d hd
    have bound : c ≤ B/(d+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
    exact ⟨_,ih low (B-c*(d+1)) hl (by omega),Prod.ext he.symm hp.symm⟩

private def pass (z : ℕ × ℕ) : Bool :=
  let v := z.1.factorial / z.2
  decide ((Nat.digits 10 v).sum ≠ z.1 ∨ v=1 ∨ v=1512 ∨ a v ≠ v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem checked_pairs : (pairs 9 24).all pass = true := by decide +kernel

private theorem checked_small (n : ℕ) (hs : (Nat.digits 10 n).sum ≤ 24) (hn : a n=n) : n=1 ∨ n=1512 := by
  let ds := Nat.digits 10 n
  have h := List.all_eq_true.mp checked_pairs (ds.sum,(ds.map Nat.factorial).prod)
    (in_pairs ds 9 24 (fun a ha => by have := Nat.digits_lt_base (by decide : 1<10) ha; omega) hs)
  have eqn : ds.sum.factorial/(ds.map Nat.factorial).prod=n := hn
  simp [pass,eqn,hn,ds] at h
  exact h

private theorem strip_zeros {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (Nat.digits 10 (10^t*m)).sum = (Nat.digits 10 m).sum ∧ a (10^t*m) = a m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 0 < 10^t*m := Nat.mul_pos (by positivity) hm
    rw [pow_succ', mul_assoc]
    have hd := Nat.digits_base_mul (by decide : 1 < 10) h
    constructor
    · simpa [hd] using ih.1
    · rw [a_eq,hd]
      simpa [coeff,← a_eq] using ih.2

private theorem large_factor (ds : List ℕ) (digits : ∀ d ∈ ds, d < 10) (h : 25 ≤ ds.sum) :
    11685817 ∣ coeff ds := by
  have hc : Nat.Coprime 11685817 (ds.map Nat.factorial).prod := by
    clear h
    induction ds with
    | nil => decide
    | cons d ds ih =>
      have check : ∀ d : Fin 10, Nat.Coprime 11685817 d.val.factorial := by decide +kernel
      exact (check ⟨d,digits d (by simp)⟩).mul_right (ih fun i hi => digits i (by simp [hi]))
  apply hc.dvd_of_dvd_mul_right
  rw [← factorial_eq]
  exact (by decide : 11685817 ∣ Nat.factorial 25).trans (Nat.factorial_dvd_factorial h)

private theorem exponent {p m t z : ℕ} (hm : m≠0) (hc : ¬p ∣ m) (hp : (10 : ℕ).factorization p=1)
    (hz : z=10^t*m) : z.factorization p=t := by
  rw [hz, Nat.factorization_mul (pow_ne_zero _ (by decide)) hm, Nat.factorization_pow]
  simp [hp,Nat.factorization_eq_zero_of_not_dvd hc]

/-- For a cofactor coprime to 5, its coefficient determines the number of trailing
zeros from the exponent of 5. Here 11685817 = 11² · 13 · 17 · 19 · 23. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 11685817 ∣ m → ¬5 ∣ m → 25 ≤ (Nat.digits 10 m).sum →
    0 < (a m).factorization 5 → a m ≠ 10^((a m).factorization 5)*m

/-- If the stripped cofactor is divisible by 5, it is odd. Its coefficient
then determines the number of trailing zeros from the exponent of 2. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 11685817 ∣ m → 5 ∣ m → ¬2 ∣ m → 25 ≤ (Nat.digits 10 m).sum →
    0 < (a m).factorization 2 → a m ≠ 10^((a m).factorization 2)*m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384955.main := by
  intro h1 h2 n
  constructor
  · intro fix
    let ds := Nat.digits 10 n
    have hfix : coeff ds=n := (a_eq n).symm.trans fix
    have digits : ∀ d ∈ ds, d<10 := fun _ h => Nat.digits_lt_base (by decide) h
    by_cases hsmall : ds.sum ≤ 24
    · exact checked_small n hsmall fix
    have big : 25 ≤ ds.sum := by omega
    have hf : 11685817 ∣ n := hfix ▸ large_factor ds digits big
    have even : 2 ∣ n := hfix ▸ forced (p:=2) (B:=16) (by decide) (by decide +kernel) ds digits (by omega)
    have five : 5 ∣ n := hfix ▸ forced (p:=5) (B:=25) (by decide) (by decide +kernel) ds digits big
    have ten : 10 ∣ n := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd even five
    have hpos : n ≠ 0 := by rintro rfl; exact (by decide : a 0 ≠ 0) fix
    obtain ⟨t,m,hm,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos 10 (by decide)
    have mp : 0 < m := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp_all
    have tp : 0 < t := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp only [pow_zero,one_mul] at hn
      exact hm (hn ▸ ten)
    have dM : 11685817 ∣ m := ((by decide : Nat.Coprime 11685817 10).pow_right t).dvd_of_dvd_mul_left (hn ▸ hf)
    obtain ⟨hs,ha⟩ := strip_zeros mp t
    have bsum : 25 ≤ (Nat.digits 10 m).sum := by rw [← hs,← hn]; exact big
    have eqn : a m=10^t*m := by rw [←ha,←hn,fix]
    have vten : (10 : ℕ).factorization 2 = 1 ∧ (10 : ℕ).factorization 5 = 1 := by
      rw [show 10=2*5 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.prime_two.factorization, (by decide : Nat.Prime 5).factorization]
    by_cases h5 : 5 ∣ m
    · have hodd : ¬2 ∣ m := fun h => hm ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h h5)
      have e := exponent mp.ne' hodd vten.1 eqn
      exact False.elim (h2 m mp dM h5 hodd bsum (by rwa [e]) (by rw [e,eqn]))
    · have e := exponent mp.ne' h5 vten.2 eqn
      exact False.elim (h1 m mp dM h5 bsum (by rwa [e]) (by rw [e,eqn]))
  · rintro (rfl|rfl) <;> decide +kernel

end OMA.R_oeis_a384955_R1
