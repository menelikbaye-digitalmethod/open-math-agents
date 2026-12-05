import OMAReductions.R_mo_351323_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharp Frobenius dimension for quasi-hereditary Nakayama algebras

This proves Question 2 of https://mathoverflow.net/questions/351323.
In each projective row the compatible matrix entries propagate along paths.
A free coefficient is determined by an integer column in the half-open
interval [max(f(i)-1,f(i-1)), f(f(i)-1)). We prove this by constructing a
linear equivalence, including the inverse which fills in each allowed column.

After rotating the labeling to a heredity vertex at zero, write k=f(0),
b=f(1)=f(k). For 1 ≤ i ≤ n put v=f(i)-1. If v ≤ n, then f(v) ≤ n+k
and v ≥ k, giving width at most n. Otherwise v-n ≤ k, so f(v) ≤ n+b.
The left endpoint is at least b for i>1 and at least b-1 for i=1.
The upper bound follows on summing over the n rows. On the oriented cycle
with the single length-n relation at zero the widths attain these bounds.
-/

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def lower (f : ℤ → ℤ) (i : ℤ) := max (f i - 1) (f (i-1))
def upper (f : ℤ → ℤ) (i : ℤ) := f (f i-1)
def width (f : ℤ → ℤ) (i : ℤ) := (upper f i - lower f i).toNat

private lemma end_value {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) {j t : ℤ}
    (h : Entry a.stop (r.val + 1) j t) :
    x.val r j t = x.val r j (a.stop (r.val+1)-1) := by
  obtain ⟨hit, hti, _, hjt⟩ := h
  suffices step : ∀ k : ℕ, t + k < a.stop (r.val+1) →
      x.val r j t = x.val r j (t+k) by
    let k := (a.stop (r.val+1)-1-t).toNat
    have hk : t + (k:ℤ) = a.stop (r.val+1)-1 := by dsimp [k]; omega
    exact hk ▸ step k (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hs : t + (k:ℤ) + 1 < a.stop (r.val+1) := by omega
    rw [Nat.cast_succ, ← add_assoc]
    apply (ih (by omega)).trans
    by_cases hy : t + (k:ℤ) ≤ j
    · exact x.property.2 r j _ hy (hjt.trans_le (a.mono (by omega))) (by omega) hs
    · have hzero (v : ℤ) (hv : j < v) : x.val r j v = 0 :=
        x.property.1 r j v (fun he => (not_lt_of_ge he.2.2.1) hv)
      rw [hzero _ (by omega), hzero _ (by omega)]

private lemma end_zero {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) (j : ℤ)
    (h : ¬ (lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1))) :
    x.val r j (a.stop (r.val+1)-1) = 0 := by
  let i : ℤ := r.val+1
  change x.val r j (a.stop i-1) = 0
  by_cases he : Entry a.stop i j (a.stop i-1)
  · obtain ⟨_,_,hj,hup⟩ := he
    have hc : j < a.stop (i-1) := by
      change ¬ (max (a.stop i-1) (a.stop (i-1)) ≤ j ∧ j < a.stop (a.stop i-1)) at h
      omega
    have hp := a.positive i
    have hc' := hc.trans_le (a.mono (show i-1 ≤ i by omega))
    have heq := end_value x r (j:=j) (t:=i)
      (show Entry a.stop i j i from ⟨le_rfl, hp, by omega, hc'⟩)
    have hstart := x.property.2 r j (i-1) (by omega) hc (by change i ≤ i-1+1; omega)
      (by change i-1+1 < a.stop i; omega)
    have hz := x.property.1 r j (i-1) (show ¬ Entry a.stop i j (i-1) from fun hh => by
      have := hh.1; omega)
    simpa [i] using heq.symm.trans ((by simpa using hstart.symm : x.val r j i = x.val r j (i-1)).trans hz)
  · exact x.property.1 _ _ _ he

abbrev Slot {n : ℕ} (a : Presentation n) (r : Fin n) :=
  Fin (width a.stop (r.val+1))

private def col {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) : ℤ :=
  lower a.stop (r.val+1) + k.val

private lemma col_ok {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) :
    lower a.stop (r.val+1) ≤ col a r k ∧ col a r k < upper a.stop (r.val+1) := by
  have hk := k.isLt
  unfold width at hk
  dsimp [col]
  omega

private def slotOf {n : ℕ} (a : Presentation n) (r : Fin n) (j : ℤ)
    (h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)) : Slot a r :=
  ⟨(j-lower a.stop (r.val+1)).toNat, by unfold width; omega⟩

private noncomputable def extend {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) (r : Fin n) (j t : ℤ) : K := by
  classical
  exact if h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) then
    if Entry a.stop (r.val+1) j t then v r (slotOf a r j h) else 0 else 0

private lemma extend_mem {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) : extend a v ∈ homSpace K a := by
  classical
  constructor
  · intro r j t h
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
      simp [extend, hb, h]
  · intro r j t htj hjt hi ht
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
    · have hlow := hb.1
      unfold lower at hlow
      have hp : (r.val : ℤ)+1 ≤ t := by
        by_contra! h
        have hh := a.mono (show t ≤ (r.val+1:ℤ)-1 by omega)
        omega
      have h₁ : Entry a.stop (r.val+1) j t := ⟨hp, by omega, htj, hjt⟩
      have h₂ : Entry a.stop (r.val+1) j (t+1) :=
        ⟨hi, ht, by omega, hjt.trans_le (a.mono (by omega))⟩
      simp [extend, hb, h₁, h₂]
    · simp [extend, hb]

noncomputable def coordinates (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    homSpace K a ≃ₗ[K] ((r : Fin n) → Slot a r → K) where
  toFun x r k := x.val r (col a r k) (a.stop (r.val+1)-1)
  invFun v := ⟨extend a v, extend_mem a v⟩
  left_inv x := by
    classical
    apply Subtype.ext
    funext r j t
    change extend a (fun s k => x.val s (col a s k) (a.stop (s.val+1)-1)) r j t = x.val r j t
    by_cases he : Entry a.stop (r.val+1) j t
    · rw [end_value x r he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
      · have hc : col a r (slotOf a r j hb) = j := by dsimp [col,slotOf]; omega
        simp [extend, hb, he, hc]
      · simp [extend, hb, end_zero x r j hb]
    · rw [x.property.1 _ _ _ he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
        simp [extend, hb, he]
  right_inv v := by
    classical
    funext r k
    have hb := col_ok a r k
    have hh := hb.1
    unfold lower at hh
    have hp := a.positive (r.val+1)
    have he : Entry a.stop (r.val+1) (col a r k) (a.stop (r.val+1)-1) :=
      ⟨by omega, by omega, by omega, hb.2⟩
    have hk : slotOf a r (col a r k) hb = k := by
      apply Fin.ext
      simp [slotOf, col]
    change extend a v r _ _ = _
    simp [extend,hb,he,hk]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    Module.finrank K (homSpace K a) = ∑ r : Fin n, width a.stop (r.val+1) := by
  rw [(coordinates K a).finrank_eq, Module.finrank_pi_fintype]
  simp [Slot]
end NakayamaCount

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def relabel {n : ℕ} (a : Presentation n) (s : ℤ) : Presentation n where
  stop t := a.stop (t+s)-s
  mono := fun _ _ h => sub_le_sub_right (a.mono (by omega)) _
  positive t := by have h := a.positive (t+s); omega
  periodic t := by
    rw [show t+(n:ℤ)+s = t+s+n by ring, a.periodic]
    ring

private lemma width_periodic {n : ℕ} (a : Presentation n) (t : ℤ) :
    width a.stop (t+n) = width a.stop t := by
  unfold width upper lower
  rw [a.periodic, show t+n-1 = t-1+n by ring, a.periodic,
    show a.stop t+n-1 = (a.stop t-1)+n by ring, a.periodic]
  omega

private lemma width_relabel {n : ℕ} (a : Presentation n) (s t : ℤ) :
    width (relabel a s).stop t = width a.stop (t+s) := by
  simp only [width,upper,lower,relabel]
  rw [show a.stop (t+s)-s-1+s = a.stop (t+s)-1 by ring,
    show t-1+s = t+s-1 by ring]
  omega

private lemma sum_translate {n : ℕ} (g : ℤ → ℕ) (h : ∀ t : ℤ, g (t+n)=g t) (s : ℤ) :
    ∑ r : Fin n, g ((r.val:ℤ)+s) = ∑ r : Fin n, g (r.val:ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    let S (z : ℤ) := ∑ r : Fin (k+1), g ((r.val:ℤ)+z)
    have step (z : ℤ) : S (z+1) = S z := by
      unfold S
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun r : Fin (k+1) => g ((r.val:ℤ)+z))]
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
      rw [show (k:ℤ)+(z+1)=z+(k+1:ℕ) by push_cast; ring, h]
      rw [add_comm (g z)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have allz (z : ℤ) : S z = S 0 := by
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (step _).trans ih
      | pred i ih =>
        exact ((by simpa using step (-(i:ℤ)-1) : S (-(i:ℤ)) = S (-(i:ℤ)-1))).symm.trans ih
    simpa [S] using allz s

theorem dim_relabel (K : Type) [Field K] {n : ℕ} (a : Presentation n) (s : ℤ) :
    Module.finrank K (homSpace K (relabel a s)) = Module.finrank K (homSpace K a) := by
  rw [dimension,dimension]
  simp_rw [width_relabel]
  convert sum_translate (n:=n) (fun t => width a.stop (t+1))
    (fun t => by rw [show t+n+1=t+1+n by ring, width_periodic]) s using 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring
end NakayamaCount
open OMA.S_mo_351323 NakayamaCount
open scoped BigOperators

namespace NakayamaCount

private lemma row_bound {n : ℕ} (hn : 2 ≤ n) (a : Presentation n)
    (hq : a.stop (a.stop 0) = a.stop 1) (r : Fin n) :
    width a.stop (r.val+1) ≤ n + (if r.val = 0 then 1 else 0) := by
  let i : ℤ := r.val+1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hi' : i ≤ n := by dsimp [i]; have := r.isLt; omega
  have hperiod : a.stop (n:ℤ) = a.stop 0 + n := by simpa using a.periodic 0
  have hlo := a.mono hi
  have hhi := a.mono hi'
  have hgap := a.positive (a.stop 0)
  rw [hq] at hgap
  have hm : a.stop i - 1 ≤ lower a.stop i := le_max_left _ _
  have hp : a.stop (i-1) ≤ lower a.stop i := le_max_right _ _
  change (a.stop (a.stop i-1) - lower a.stop i).toNat ≤ _
  by_cases hsmall : a.stop i-1 ≤ n
  · have h := a.mono hsmall
    omega
  · let y : ℤ := a.stop i-1-n
    have hy : y ≤ a.stop 0 := by dsimp [y]; omega
    have h := a.mono hy
    rw [hq] at h
    have he : a.stop (a.stop i-1) = a.stop y + n := by
      convert a.periodic y using 1
      dsimp [y]
      ring_nf
    by_cases hr : r.val = 0
    · rw [if_pos hr]
      omega
    · rw [if_neg hr]
      have hi₂ : 1 ≤ i-1 := by dsimp [i]; omega
      have hb := a.mono hi₂
      omega

private lemma total_bound (n : ℕ) (hn : 2 ≤ n) :
    (∑ r : Fin n, (n + if r.val = 0 then 1 else 0)) = n^2+1 := by
  have : NeZero n := ⟨by omega⟩
  have hh (r : Fin n) : r.val = 0 ↔ r = 0 := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  simp_rw [hh, Finset.sum_add_distrib]
  simp [sq]

/-- One relation: the path of length n starting at vertex zero vanishes. -/
private def extreme (n : ℕ) (hn : 2 ≤ n) : Presentation n where
  stop t := ((t-1)/(n:ℤ)+2)*n
  mono := by
    intro s t hst
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Int.ediv_le_ediv
      (show 0 < (n:ℤ) by omega) (sub_le_sub_right hst 1)) 2) (by omega)
  periodic := by
    intro i
    have hp : (n:ℤ) ≠ 0 := by omega
    rw [show i+n-1 = (i-1)+(n:ℤ) by ring, Int.add_ediv_of_dvd_right (a := i-1) (dvd_refl (n:ℤ)), Int.ediv_self hp]
    ring
  positive := by
    intro i
    have h := Int.lt_ediv_add_one_mul_self (i-1) (show 0 < (n:ℤ) by omega)
    nlinarith

private lemma extreme_zero {n : ℕ} (hn : 2 ≤ n) :
    (extreme n hn).stop 0 = (n:ℤ) := by
  change (((0:ℤ)-1)/(n:ℤ)+2)*n = n
  rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)]
  ring

private lemma extreme_flat {n : ℕ} (hn : 2 ≤ n) {t : ℤ} (ht : 1 ≤ t) (ht' : t ≤ n) :
    (extreme n hn).stop t = 2*(n:ℤ) := by
  change ((t-1)/(n:ℤ)+2)*n = 2*n
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private lemma extreme_row {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    width (extreme n hn).stop (r.val+1) = n + (if r.val = 0 then 1 else 0) := by
  let a := extreme n hn
  let i : ℤ := r.val+1
  have hr := r.isLt
  have hi : a.stop i = 2*n := extreme_flat hn (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hend : a.stop (2*n-1) = 3*n := by
    have h := a.periodic ((n:ℤ)-1)
    have hx : a.stop ((n:ℤ)-1) = 2*n := extreme_flat hn (by omega) (by omega)
    rw [show (n:ℤ)-1+n = 2*n-1 by ring, hx] at h
    omega
  change (a.stop (a.stop i-1) - max (a.stop i-1) (a.stop (i-1))).toNat = _
  rw [hi,hend]
  by_cases h0 : r.val = 0
  · rw [if_pos h0, show i-1=0 by dsimp [i]; omega, extreme_zero hn]; omega
  · rw [if_neg h0, extreme_flat hn (show 1 ≤ i-1 by dsimp [i]; omega)
      (show i-1 ≤ n by dsimp [i]; omega)]
    omega

end NakayamaCount

theorem OMA.solution : OMA.R_mo_351323_R1.H2 := by
  intro K _ n hn
  constructor
  · rintro a ⟨s,hs⟩
    let b := relabel a s
    have hq : b.stop (b.stop 0) = b.stop 1 := by
      simpa [b,relabel,add_comm 1 s] using congrArg (fun y : ℤ => y-s) hs
    rw [← dim_relabel K a s, dimension]
    exact (Finset.sum_le_sum (fun r _ => row_bound hn b hq r)).trans_eq (total_bound n hn)
  · refine ⟨extreme n hn, ⟨0, ?_⟩, ?_⟩
    · simp only [zero_add]
      rw [extreme_zero hn, extreme_flat hn (by omega) le_rfl, extreme_flat hn le_rfl (by omega)]
    · rw [dimension]
      exact (Finset.sum_congr rfl (fun r _ => extreme_row hn r)).trans (total_bound n hn)
