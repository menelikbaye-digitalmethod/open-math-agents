import OMAStatements.S_oeis_a011553

-- Problem: A011553 Mathar recurrence via ballot words, 3-row tableau closed form and a telescoping certificate
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a011553.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A011553

open OMA.S_oeis_a011553

def cnt {m : ℕ} (w : Fin m → Fin 3) (j : ℕ) (r : Fin 3) : ℕ :=
  ∑ t, if t.val < j ∧ w t = r then 1 else 0

def Good {m : ℕ} (n a b c : ℕ) (w : Fin m → Fin 3) : Prop :=
  (∀ j, j ≤ m → b + cnt w j 1 ≤ a + cnt w j 0 ∧ c + cnt w j 2 ≤ b + cnt w j 1) ∧
    a + cnt w m 0 = n ∧ b + cnt w m 1 = n ∧ c + cnt w m 2 = n

def E {m : ℕ} (p : ℕ) (w : Fin m → Fin 3) : Prop :=
  ∃ t, w t = 1 ∧ (∀ s < t, w s ≠ 1) ∧ Even (p + t.val)

private abbrev Tab (n : ℕ) := Fin 3 × Fin n → Fin (3*n)

private noncomputable def wordOf {n : ℕ} (f : Tab n) (h : Function.Bijective f)
    (t : Fin (3*n)) : Fin 3 := ((Equiv.ofBijective f h).symm t).1

private theorem wordOf_apply {n : ℕ} (f : Tab n) (h : Function.Bijective f) (p) :
    wordOf f h (f p) = p.1 := by
  let e := Equiv.ofBijective f h
  exact congrArg Prod.fst (e.symm_apply_apply p)

private def below {n : ℕ} (f : Tab n) (j : ℕ) (r : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun c => (f (r,c)).val < j

private theorem cnt_eq_below {n : ℕ} {f : Tab n} (hf : Function.Bijective f)
    {w : Fin (3*n) → Fin 3} (hw : ∀ p, w (f p) = p.1) (j r) :
    cnt w j r = (below f j r).card := by
  classical
  let e := Equiv.ofBijective f hf
  let g (t : Fin (3*n)) : ℕ := if t.val < j ∧ w t = r then 1 else 0
  change ∑ t, g t = _
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  change (∑ b : Fin 3, ∑ c : Fin n, if (f (b,c)).val < j ∧ w (f (b,c)) = r then 1 else 0) = _
  simp_rw [hw]
  rw [Finset.sum_eq_single r]
  · simp [below, Finset.card_filter, -Finset.sum_boole]
  · intro b hb hbr
    simp [hbr]
  · simp

private theorem good_wordOf {n : ℕ} {f : Tab n} (hf : IsSYT3 n f) :
    Good n 0 0 0 (wordOf f hf.1) := by
  classical
  have mono (r s : Fin 3) (hrs : r < s) (j : ℕ) :
      (below f j s).card ≤ (below f j r).card := by
    apply Finset.card_le_card
    intro c hc
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact Nat.lt_trans (hf.2.2 r s c hrs) hc
  have full (r : Fin 3) : below f (3*n) r = Finset.univ := by
    ext c
    simp [below]
  unfold Good
  simp only [Nat.zero_add, cnt_eq_below hf.1 (wordOf_apply f hf.1), full, Finset.card_univ,
    Fintype.card_fin, and_true]
  exact fun j _ => ⟨mono 0 1 (by decide) j, mono 1 2 (by decide) j⟩

private theorem odd_iff_first {n : ℕ} (hn : 0 < n) {f : Tab n}
    (hbij : Function.Bijective f) (hr : ∀ r, StrictMono (fun c => f (r,c)))
    {w : Fin (3*n) → Fin 3} (hw : ∀ p, w (f p) = p.1) :
    Entry21Odd n f ↔ E 0 w := by
  let z : Fin n := ⟨0,hn⟩
  let t := f (1,z)
  have ht : w t = 1 := hw _
  have hmin (s) (hs : w s = 1) : t ≤ s := by
    obtain ⟨⟨r,c⟩,rfl⟩ := hbij.2 s
    rw [hw] at hs
    change r = 1 at hs
    subst r
    exact (hr 1).monotone (show z ≤ c from Nat.zero_le _)
  constructor
  · intro ho
    obtain ⟨k,hk⟩ := ho hn
    refine ⟨t,ht,fun s hs he => (not_lt_of_ge (hmin s he)) hs,k,?_⟩
    change (f (1,⟨0,hn⟩)).val + 1 = 2*k+1 at hk
    change 0 + (f (1,⟨0,hn⟩)).val = k+k
    omega
  · rintro ⟨s,hs,hmin',k,hk⟩ h
    have hts : t ≤ s := hmin s hs
    have heq : s = t := le_antisymm (le_of_not_gt (fun h => hmin' t h ht)) hts
    subst s
    refine ⟨k,?_⟩
    change 0 + (f (1,⟨0,hn⟩)).val = k+k at hk
    change (f (1,⟨0,h⟩)).val + 1 = 2*k+1
    omega

private def fiber {n : ℕ} (w : Fin (3*n) → Fin 3) (r : Fin 3) :
    Finset (Fin (3*n)) := Finset.univ.filter fun t => w t = r

private theorem fiber_size {n : ℕ} {w : Fin (3*n) → Fin 3}
    (h : Good n 0 0 0 w) (r : Fin 3) : (fiber w r).card = n := by
  have eqc : (fiber w r).card = cnt w (3*n) r := by
    simp [fiber, cnt, Finset.card_filter, -Finset.sum_boole]
  rw [eqc]
  fin_cases r
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa using h.2.2.2

private noncomputable def tabOf {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w) :
    Tab n := fun p => (fiber w p.1).orderEmbOfFin (fiber_size h _) p.2

private theorem tabOf_letter {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w) (p) :
    w (tabOf w h p) = p.1 :=
  (Finset.mem_filter.mp ((fiber w p.1).orderEmbOfFin_mem (fiber_size h _) p.2)).2

private theorem tabOf_mono {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w) (r) :
    StrictMono (fun c => tabOf w h (r,c)) :=
  ((fiber w r).orderEmbOfFin (fiber_size h _)).strictMono

private theorem tabOf_bij {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w) :
    Function.Bijective (tabOf w h) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  have hrs : r = s := (tabOf_letter w h (r,c)).symm.trans ((congrArg w he).trans (tabOf_letter w h (s,d)))
  subst s
  obtain rfl := (tabOf_mono w h r).injective he
  rfl

private theorem tabOf_col {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w)
    (r s : Fin 3) (c : Fin n) (hrs : r < s) : tabOf w h (r,c) < tabOf w h (s,c) := by
  let f := tabOf w h
  let j := (f (s,c)).val + 1
  have hj : j ≤ 3*n := (f (s,c)).isLt
  have hw := h.1 j hj
  simp only [Nat.zero_add] at hw
  have hcnt : cnt w j s ≤ cnt w j r := by
    fin_cases r <;> fin_cases s <;> first | exact hw.1 | exact hw.2 | exact hw.2.trans hw.1 | exfalso; norm_num [Fin.lt_def] at hrs
  have hle : (below f j s).card ≤ (below f j r).card := by
    simpa only [cnt_eq_below (tabOf_bij w h) (tabOf_letter w h)] using hcnt
  have hsub : Finset.Iic c ⊆ below f j s := by
    intro d hd
    have hv := (tabOf_mono w h s).monotone (Finset.mem_Iic.mp hd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hv⟩
  have hlt : (f (r,c)).val < j := by
    by_contra! hn
    have hsub' : below f j r ⊆ Finset.Iio c := by
      intro d hd
      apply Finset.mem_Iio.mpr
      by_contra! hdc
      have hm := (tabOf_mono w h r).monotone hdc
      exact (not_lt_of_ge (hn.trans hm)) (Finset.mem_filter.mp hd).2
    have hc := (Finset.card_le_card hsub).trans (hle.trans (Finset.card_le_card hsub'))
    simp at hc
  have hne : f (r,c) ≠ f (s,c) := by
    intro he
    exact hrs.ne (congrArg Prod.fst ((tabOf_bij w h).1 he))
  exact lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne

private theorem tabOf_syt {n : ℕ} (w : Fin (3*n) → Fin 3) (h : Good n 0 0 0 w) :
    IsSYT3 n (tabOf w h) :=
  ⟨tabOf_bij w h,fun r _ _ hlt => tabOf_mono w h r hlt,tabOf_col w h⟩

noncomputable def wordCard (n : ℕ) := by
  classical
  exact Fintype.card {w : Fin (3*n) → Fin 3 // Good n 0 0 0 w ∧ E 0 w}

theorem a_eq_wordCard {n : ℕ} (hn : 0 < n) : a n = wordCard n := by
  classical
  unfold a wordCard
  apply Fintype.card_congr
  refine {
    toFun := fun ⟨f,h⟩ => ⟨wordOf f h.1.1, good_wordOf h.1,
      (odd_iff_first hn h.1.1 (fun r _ _ ht => h.1.2.1 r _ _ ht) (wordOf_apply f h.1.1)).1 h.2⟩
    invFun := fun ⟨w,h⟩ => ⟨tabOf w h.1, tabOf_syt w h.1,
      (odd_iff_first hn (tabOf_bij w h.1) (tabOf_mono w h.1) (tabOf_letter w h.1)).2 h.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨f,h⟩
    apply Subtype.ext
    funext ⟨r,c⟩
    let w := wordOf f h.1.1
    have hrange (d : Fin n) : f (r,d) ∈ fiber w r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,wordOf_apply f h.1.1 _⟩
    have he := Finset.orderEmbOfFin_unique (fiber_size (good_wordOf h.1) r) hrange
      (show StrictMono (fun d => f (r,d)) from fun _ _ hh => h.1.2.1 _ _ _ hh)
    exact (congrFun he c).symm
  · rintro ⟨w,h⟩
    apply Subtype.ext
    funext t
    obtain ⟨p,rfl⟩ := (tabOf_bij w h.1).2 t
    exact (wordOf_apply _ (tabOf_bij w h.1) p).trans (tabOf_letter w h.1 p).symm

open Finset

noncomputable def tally {m : ℕ} (R : (Fin m → Fin 3) → Prop) : ℚ := by
  classical
  exact ∑ w, if R w then 1 else 0

theorem tally_card {m : ℕ} (R : (Fin m → Fin 3) → Prop) [DecidablePred R] :
    (Fintype.card {w // R w} : ℚ) = tally R := by
  classical
  simp only [tally, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hr : R w <;> simp [hr]
  
theorem tally_ext {m : ℕ} {R T : (Fin m → Fin 3) → Prop} (h : ∀ w, R w ↔ T w) :
    tally R = tally T := by
  have e : R = T := funext fun w => propext (h w)
  rw [e]

theorem tally_empty {m : ℕ} {R : (Fin m → Fin 3) → Prop} (h : ∀ w, ¬R w) :
    tally R = 0 := by classical simp [tally, h]

theorem tally_cons {m : ℕ} (R : (Fin (m+1) → Fin 3) → Prop) :
    tally R = tally (fun w => R (Fin.cons 0 w)) + tally (fun w => R (Fin.cons 1 w)) +
      tally (fun w => R (Fin.cons 2 w)) := by
  classical
  unfold tally
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

theorem cnt_nil {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) : cnt w 0 r = 0 := by
  simp [cnt]

theorem cnt_shift {m : ℕ} (x : Fin 3) (w : Fin m → Fin 3) (j : ℕ) (r : Fin 3) :
    cnt (Fin.cons x w) (j+1) r = (if x = r then 1 else 0) + cnt w j r := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
    true_and, Nat.succ_lt_succ_iff]

theorem good_shift {m : ℕ} (n a b c : ℕ) (x : Fin 3) (w : Fin m → Fin 3) :
    Good n a b c (Fin.cons x w) ↔ (b ≤ a ∧ c ≤ b) ∧
      Good n (a + if x=0 then 1 else 0) (b + if x=1 then 1 else 0)
        (c + if x=2 then 1 else 0) w := by
  unfold Good
  simp only [cnt_shift, ← Nat.add_assoc]
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨by simpa [cnt_nil] using hp 0 (by omega), ⟨?_, he⟩⟩
    intro j hj
    simpa only [cnt_shift, ← Nat.add_assoc] using hp (j+1) (by omega)
  · rintro ⟨h, hp, he⟩
    refine ⟨?_, he⟩
    intro j hj
    cases j with
    | zero => simpa [cnt_nil] using h
    | succ j => simpa only [cnt_shift, ← Nat.add_assoc] using hp j (by omega)

theorem even_shift {m : ℕ} (p : ℕ) (x : Fin 3) (w : Fin m → Fin 3) :
    E p (Fin.cons x w) ↔ if x=1 then Even p else E (p+1) w := by
  unfold E
  rw [Fin.exists_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero, Fin.val_succ,
    Fin.forall_fin_succ, Fin.not_lt_zero, false_implies, implies_true,
    Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff]
  split <;> rename_i hx
  · subst x
    simp
  · simp only [hx, false_and, false_or, not_false_eq_true, true_and]
    constructor <;> rintro ⟨t, ht, hm, he⟩
    · refine ⟨t, ht, hm.2, ?_⟩
      convert he using 1 <;> omega
    · refine ⟨t, ht, ⟨hx, hm⟩, ?_⟩
      convert he using 1 <;> omega

noncomputable def pc (n m a b c : ℕ) := tally (m := m) (Good n a b c)
noncomputable def qc (n m j : ℕ) := tally (m := m) (fun w => Good n j 0 0 w ∧ E j w)

theorem pc_bad {n m a b c : ℕ} (h : ¬(b ≤ a ∧ c ≤ b)) : pc n m a b c = 0 := by
  apply tally_empty
  intro w hw
  exact h (by simpa [cnt_nil] using hw.1 0 (Nat.zero_le _))

theorem pc_step (n m a b c : ℕ) (h : b ≤ a ∧ c ≤ b) :
    pc n (m+1) a b c = pc n m (a+1) b c + pc n m a (b+1) c + pc n m a b (c+1) := by
  unfold pc
  rw [tally_cons]
  simp only [good_shift, h, true_and]
  simp [show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]

theorem qc_step (n m j : ℕ) :
    qc n (m+1) j = qc n m (j+1) + (if Even j then pc n m j 1 0 else 0) := by
  unfold qc pc
  rw [tally_cons]
  have hb (w : Fin m → Fin 3) : ¬Good n j 0 1 w := by
    intro hh
    have := (hh.1 0 (Nat.zero_le _)).2
    simp [cnt_nil] at this
  simp only [good_shift, even_shift]
  by_cases h : Even j <;>
    simp [h, show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide, hb] <;> simp [tally]

theorem pc_base (n a b c : ℕ) :
    pc n 0 a b c = if b≤a ∧ c≤b ∧ a=n ∧ b=n ∧ c=n then 1 else 0 := by
  classical
  simp [pc, tally, Good, cnt_nil, and_assoc]

theorem qc_base (n j : ℕ) : qc n 0 j = 0 := by
  apply tally_empty
  rintro w ⟨_, t, _⟩
  exact Fin.elim0 t

def fac (z : ℤ) : ℚ := z.toNat.factorial
def invF (z : ℤ) : ℚ := if 0 ≤ z then (fac z)⁻¹ else 0

theorem fac_step (z : ℤ) (hz : 0 ≤ z) : fac (z+1) = (z+1 : ℚ) * fac z := by
  lift z to ℕ using hz
  change ((z+1).factorial : ℚ) = ((z:ℚ)+1)*z.factorial
  simp [Nat.factorial_succ]

theorem inv_step (z : ℤ) : invF (z-1) = (z : ℚ) * invF z := by
  by_cases hz : 0 < z
  · have h := fac_step (z-1) (by omega)
    simp only [sub_add_cancel] at h
    have hn : (z : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hz)
    simp only [invF, if_pos (show 0 ≤ z-1 by omega), if_pos hz.le]
    rw [h]
    push_cast
    ring_nf
    simp [hn]
  · by_cases hz' : z = 0
    · subst z; norm_num [invF]
    · simp only [invF, if_neg (show ¬0 ≤ z-1 by omega), if_neg (show ¬0 ≤ z by omega), mul_zero]

def dif (a b c : ℚ) : ℚ := (a-b+1)*(a-c+2)*(b-c+1)
def shape (m a b c : ℤ) : ℚ :=
  fac m * invF (a+2) * invF (b+1) * invF c * dif a b c

theorem shape_step (m a b c : ℤ) (hm : 0 ≤ m) (hs : m+1 = a+b+c) :
    shape (m+1) a b c =
      shape m a b (c-1) + shape m a (b-1) c + shape m (a-1) b c := by
  simp only [shape, fac_step m hm, show b-1+1 = (b+1)-1 by omega,
    show a-1+2 = (a+2)-1 by omega, inv_step c, inv_step (b+1), inv_step (a+2)]
  push_cast
  have h : (m:ℚ)+1 = a+b+c := by exact_mod_cast hs
  rw [h]
  unfold dif
  ring

def rise (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (x+k+1)*rise x k

def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (x-k)*fall x k

theorem fac_up (z : ℤ) (k : ℕ) (hz : 0 ≤ z) :
    fac (z+k) = rise z k * fac z := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, fac_step _ (by omega), ih, rise]
    push_cast
    ring

theorem inv_down (z : ℤ) (k : ℕ) : invF (z-k) = fall z k * invF z := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [Nat.cast_succ, ← sub_sub, inv_step, ih, fall]
    push_cast
    ring

def pol (n i : ℚ) : ℚ :=
    96*i^6 - 1200*i^5*n + 1392*i^5 + 5920*i^4*n^2 - 14704*i^4*n + 8280*i^4
    - 15064*i^3*n^3 + 58624*i^3*n^2 - 70980*i^3*n + 25860*i^3
    + 21126*i^2*n^4 - 113172*i^2*n^3 + 214910*i^2*n^2 - 168728*i^2*n + 44724*i^2
    - 15631*i*n^5 + 107569*i*n^4 - 281623*i*n^3 + 346759*i*n^2 - 197538*i*n + 40608*i
    + 4851*n^6 - 41160*n^5 + 138831*n^4 - 235806*n^3 + 209748*n^2 - 91152*n + 15120

def cert (n i : ℚ) := -16*i*(i-1)*(i+1)*(2*i+1)*(n+1)*(n+2)*pol n i
def coeff (n x y z t : ℚ) := 6*(n+2)*(n+1)^2*x -
  (n+1)*(164*n^2-179*n+51)*y + (46*n^3-609*n^2+812*n+12)*z +
  12*(3*n-4)*(2*n-5)*(3*n-5)*t

def term (n i : ℤ) : ℚ := 8*(i:ℚ)*(i+1)*fac (3*n-1-2*i) *
  invF (n-2*i) * invF (n+2) * invF n

def flux (n i : ℤ) : ℚ := cert n i * fac (3*n-8-2*i) *
  invF (n-2*i) * invF (n+2) * invF n

def ratio (n i j m : ℚ) (k r : ℕ) : ℚ :=
  8*i*(i+1)*rise j k*fall m r*fall (n+2) r*fall n r

set_option maxHeartbeats 4000000 in
theorem certificate (n i : ℚ) :
    let j := 3*n-10-2*i
    let m := n-2*i
    coeff n (ratio n i j m 9 0) (ratio n i j m 6 1)
      (ratio n i j m 3 2) (ratio n i j m 0 3) =
      cert n (i+1)*fall m 2 - cert n i*rise j 2 := by
  dsimp
  simp only [coeff, ratio, rise, fall, cert, pol]
  norm_num
  ring

def common (n i : ℤ) := fac (3*n-10-2*i) * invF (n-2*i) * invF (n+2) * invF n

theorem term_ratio (n i : ℤ) (k r : ℕ) (hk : (k:ℤ) + 3*r = 9)
    (hj : 0 ≤ 3*n-10-2*i) :
    term (n-r) i = ratio n i (3*n-10-2*i) (n-2*i) k r * common n i := by
  unfold term
  rw [show 3*(n-r)-1-2*i = (3*n-10-2*i)+k by omega, fac_up _ _ hj,
    show n-r-2*i = (n-2*i)-r by omega, inv_down (n-2*i) r,
    show n-r+2 = (n+2)-r by omega, inv_down (n+2) r, inv_down n r]
  unfold ratio common
  push_cast
  ring

theorem flux_ratio (n i : ℤ) (hj : 0 ≤ 3*n-10-2*i) :
    flux n (i+1) - flux n i =
      (cert n (i+1)*fall (n-2*i) 2 - cert n i*rise (3*n-10-2*i) 2)*common n i := by
  unfold flux
  rw [show 3*n-8-2*(i+1) = 3*n-10-2*i by omega,
    show n-2*(i+1) = (n-2*i)-(2:ℕ) by omega, inv_down (n-2*i) 2,
    show 3*n-8-2*i = (3*n-10-2*i)+(2:ℕ) by omega, fac_up _ 2 hj]
  unfold common
  push_cast
  ring

theorem term_zero (n i : ℤ) (h : n < 2*i) : term n i = 0 := by
  simp only [term, invF, if_neg (show ¬0 ≤ n-2*i by omega), mul_zero, zero_mul]
theorem flux_zero (n i : ℤ) (h : n < 2*i) : flux n i = 0 := by
  simp only [flux, invF, if_neg (show ¬0 ≤ n-2*i by omega), mul_zero, zero_mul]

theorem telescoper (n i : ℤ) (hn : 5 ≤ n) :
    coeff n (term n i) (term (n-1) i) (term (n-2) i) (term (n-3) i) =
      flux n (i+1) - flux n i := by
  by_cases hi : n < 2*i
  · simp [term_zero _ _ hi, term_zero (n-1) i (by omega), term_zero (n-2) i (by omega),
      term_zero (n-3) i (by omega), flux_zero _ _ hi, flux_zero n (i+1) (by omega), coeff]
  have hj : 0 ≤ 3*n-10-2*i := by omega
  have h := term_ratio n i 9 0 (by decide) hj
  simp only [Nat.cast_zero, sub_zero] at h
  have h₁ := term_ratio n i 6 1 (by decide) hj
  have h₂ := term_ratio n i 3 2 (by decide) hj
  have h₃ := term_ratio n i 0 3 (by decide) hj
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃
  rw [h, h₁, h₂, h₃, flux_ratio n i hj, ← certificate]
  unfold coeff
  ring

theorem shape_base : shape 0 0 0 0 = 1 := by
  norm_num [shape, fac, invF, dif, Int.toNat, Nat.factorial]

theorem small_values :
    coeff 4 (∑ i ∈ range 5, term 4 i) (∑ i ∈ range 5, term 3 i)
      (∑ i ∈ range 5, term 2 i) (∑ i ∈ range 5, term 1 i) = 0 := by
  norm_num [coeff, sum_range_succ, term, invF, fac, Int.toNat, Nat.factorial]

def state (n m a b c : ℕ) := shape m ((n:ℤ)-c) ((n:ℤ)-b) ((n:ℤ)-a)

theorem pc_shape {n m a b c : ℕ} (hs : a+b+c+m = 3*n)
    (hba : b ≤ a+1) (hcb : c ≤ b+1) : pc n m a b c = state n m a b c := by
  induction m generalizing a b c with
  | zero =>
    rw [pc_base]
    by_cases h : a = n ∧ b = n ∧ c = n
    · obtain ⟨rfl,rfl,rfl⟩ := h
      simp [state, shape_base]
    have hif : ¬(b≤a ∧ c≤b ∧ a=n ∧ b=n ∧ c=n) := by tauto
    rw [if_neg hif]
    by_cases ha : n < a
    · simp only [state, shape, invF, if_neg (show ¬0 ≤ (n:ℤ)-a by omega), mul_zero, zero_mul]
    by_cases hb : b=a+1
    · subst b
      simp [state, shape, dif] <;> ring
    have hc : c=b+1 := by omega
    subst c
    simp [state, shape, dif] <;> ring
  | succ m ih =>
    by_cases h : b≤a ∧ c≤b
    · rw [pc_step _ _ _ _ _ h, ih (a:=a+1) (by omega) (by omega) (by omega),
        ih (b:=b+1) (by omega) (by omega) (by omega),
        ih (c:=c+1) (by omega) (by omega) (by omega)]
      unfold state
      push_cast
      simp only [← sub_sub]
      symm
      apply shape_step <;> omega
    · rw [pc_bad h]
      rcases (show b=a+1 ∨ c=b+1 by omega) with e|e
      · subst b; simp [state, shape, dif] <;> ring
      · subst c; simp [state, shape, dif] <;> ring

def slice (n k : ℤ) : ℚ := 2*(k:ℚ)*(k+2)*fac (3*n-1-k)*
  invF (n-k)*invF (n+2)*invF n

theorem state_slice (n j m : ℕ) (hs : j+1+m = 3*n) :
    pc n m j 1 0 = slice n j := by
  rw [pc_shape (by omega) (by omega) (by omega)]
  simp only [state, shape, slice, dif, Nat.cast_one, Nat.cast_zero, sub_zero, sub_add_cancel]
  rw [show (m:ℤ) = 3*n-1-j by omega]
  push_cast
  ring

theorem qc_sum {n m j : ℕ} (h : j+m=3*n) :
    qc n m j = ∑ k ∈ range m, if Even (j+k) then slice n (j+k : ℕ) else 0 := by
  induction m generalizing j with
  | zero => simp [qc_base]
  | succ m ih =>
    rw [qc_step, state_slice _ _ _ (by omega), ih (j:=j+1) (by omega), sum_range_succ']
    simp [Nat.add_left_comm, Nat.add_comm]

theorem even_pairs (n K : ℕ) :
    (∑ k ∈ range (2*K), if Even k then slice n k else 0) =
      ∑ i ∈ range K, term n i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [Nat.even_add_one, even_two_mul, not_true_eq_false, if_false, if_true, add_zero]
    congr 1
    unfold slice term
    push_cast
    ring

theorem qc_formula {n K : ℕ} (hn : 0<n) (hK : n≤K) :
    qc n (3*n) 0 = ∑ i ∈ range (K+1), term n i := by
  rw [qc_sum (by omega), ← even_pairs]
  simp only [Nat.zero_add]
  let g : ℕ → ℚ := fun k => if Even k then slice n k else 0
  have extSum (t : ℕ) (ht : n+1 ≤ t) : ∑ k ∈ range (n+1), g k = ∑ k ∈ range t, g k := by
    apply sum_subset (range_mono ht)
    intro k hk h
    have hz : ¬0 ≤ (n:ℤ)-k := by simp only [mem_range] at h; omega
    simp only [g, slice, invF, if_neg hz, mul_zero, zero_mul, ite_self]
  exact (extSum _ (by omega)).symm.trans (extSum _ (by omega))

theorem sum_coeff (n : ℕ) (hn : 5≤n) :
    coeff n (∑ i ∈ range (n+1), term n i) (∑ i ∈ range (n+1), term ((n:ℤ)-1) i)
      (∑ i ∈ range (n+1), term ((n:ℤ)-2) i) (∑ i ∈ range (n+1), term ((n:ℤ)-3) i) = 0 := by
  have h := Finset.sum_congr (s₁ := range (n+1)) rfl (fun (i : ℕ) _ => telescoper (n:ℤ) i (by omega))
  rw [show (∑ i ∈ range (n+1), (flux n ((i:ℤ)+1) - flux n i)) =
      flux n ((n+1:ℕ):ℤ) - flux n 0 from Finset.sum_range_sub (fun k : ℕ => flux n k) _] at h
  rw [flux_zero _ _ (by omega)] at h
  simpa [coeff, mul_sum, sum_add_distrib, sum_sub_distrib, flux, cert] using h

theorem entry_formula (k K : ℕ) (hk : 0<k) (hb : k≤K) :
    (a k : ℚ) = ∑ i ∈ range (K+1), term k i := by
  classical
  rw [a_eq_wordCard hk]
  unfold wordCard
  rw [tally_card]
  exact qc_formula hk hb

theorem result (n : ℕ) (hn : 4 ≤ n) :
    coeff n (a n) (a (n-1)) (a (n-2)) (a (n-3)) = 0 := by
  rw [entry_formula n n (by omega) (by omega), entry_formula (n-1) n (by omega) (by omega),
      entry_formula (n-2) n (by omega) (by omega), entry_formula (n-3) n (by omega) (by omega)]
  by_cases h : n=4
  · subst n
    exact small_values
  · push_cast [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 2≤n by omega),
        Nat.cast_sub (show 3≤n by omega)]
    exact sum_coeff n (by omega)

end A011553

theorem OMA.solution : type_of% @OMA.S_oeis_a011553.main := by
  intro n hn
  have h := A011553.result n hn
  unfold A011553.coeff at h
  exact_mod_cast h
