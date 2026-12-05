import OMAStatements.S_oeis_a341838

/-!
Amato's entropy formula follows from counting repeated cyclic differences. Every cyclic
order repeats a difference. For odd n the differences add to zero modulo n, which rules out
a lone double. The even Walecki order and an odd order obtained by inserting zero into a
rotational terrace attain the resulting lower bounds on the entropy loss.
-/

namespace OMA.A341838
open OMA.S_oeis_a341838

/- The Walecki order alternates the smallest and largest unused values.
   Its consecutive differences cover all nonzero residues before the closing edge.
   Andrea G. Amato describes this construction in “How well can you shuffle a deck of cards?” -/
private def evenOrder (m : ℕ) (j : Fin (2*m)) : Fin (2*m) :=
  ⟨if j.val % 2 = 0 then j.val / 2 else 2*m-1-j.val / 2,
    by have := j.isLt; split <;> omega⟩

private noncomputable def evenPerm (m : ℕ) : Equiv.Perm (Fin (2*m)) :=
  Equiv.ofBijective (evenOrder m) (Finite.injective_iff_bijective.mp (by
    intro i j he
    have hh := congrArg Fin.val he
    change (if i.val % 2 = 0 then i.val / 2 else 2*m-1-i.val / 2) =
      (if j.val % 2 = 0 then j.val / 2 else 2*m-1-j.val / 2) at hh
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    split_ifs at hh <;> omega))

private theorem evenOrder_rotate {n : ℕ} (j : Fin n) :
    (finRotate n j).val = if j.val+1=n then 0 else j.val+1 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : j=Fin.last n
    · subst j; simp
    · have h' : j.val ≠ n := fun ho => h (Fin.ext ho)
      simp [h, h']

private theorem evenDiff (m : ℕ) (j : Fin (2*m)) :
    diff (evenPerm m) j =
      if j.val+1=2*m then m else if j.val%2=0 then 2*m-1-j.val else j.val+1 := by
  have lim := j.isLt
  have normalize {a v : ℕ} (hv : v < 2*m) (ha : a=v ∨ a=2*m+v) :
      a%(2*m)=v := by
    rcases ha with rfl | rfl
    · exact Nat.mod_eq_of_lt hv
    · simpa using Nat.mod_eq_of_lt hv
  unfold diff
  change ((if (finRotate (2*m) j).val%2=0 then (finRotate (2*m) j).val/2 else
      2*m-1-(finRotate (2*m) j).val/2) + 2*m -
      (if j.val%2=0 then j.val/2 else 2*m-1-j.val/2)) % (2*m) = _
  rw [evenOrder_rotate]
  apply normalize
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem even_witness (m : ℕ) (hm : 2 ≤ m) :
    ∃ σ : Equiv.Perm (Fin (2*m)), cnt σ m = 2 ∧ ∀ v : ℕ, v ≠ m → cnt σ v ≤ 1 := by
  classical
  refine ⟨evenPerm m, ?_, ?_⟩
  · let a : Fin (2*m) := ⟨m-1, by omega⟩
    let b : Fin (2*m) := ⟨2*m-1, by omega⟩
    have ab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have eqs : (Finset.univ.filter fun j => diff (evenPerm m) j=m) = {a,b} := by
      ext j
      have := j.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evenDiff, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      dsimp [a,b]
      split_ifs <;> omega
    simp [cnt, eqs, ab]
  · intro v hv
    rw [cnt, Finset.card_le_one]
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rw [evenDiff] at hi' hj'
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    split_ifs at hi' hj' <;> omega

end OMA.A341838

namespace OMA.A341838
open OMA.S_oeis_a341838

/- The Walecki graceful ordering of 1,...,m gives the directed rotational
terrace of Friedlander, Gordon and Miller (see Hicks, Ollis and Schmitt,
Lemma 4.1). Insert 0 on the edge from m+1 to 1 in that terrace. -/
private def wlabel (m i : ℕ) := if i%2=0 then i/2+1 else m-i/2

private def oval (m i : ℕ) : ℕ :=
  if i=0 then 0 else if i ≤ m then wlabel m (i-1) else m+wlabel m (2*m-i)

private lemma wl_bounds {m i : ℕ} (hi : i < m) : 0 < wlabel m i ∧ wlabel m i ≤ m := by
  unfold wlabel
  split <;> omega

private lemma wl_inj {m i j : ℕ} (hi : i < m) (hj : j < m) (h : wlabel m i=wlabel m j) : i=j := by
  unfold wlabel at h
  split_ifs at h <;> omega

private lemma oval_bound {m i : ℕ} (hi : i < 2*m+1) : oval m i < 2*m+1 := by
  unfold oval
  split_ifs with hz h
  · omega
  · have := wl_bounds (show i-1 < m by omega)
    omega
  · have := wl_bounds (show 2*m-i < m by omega)
    omega

private def omap (m : ℕ) (i : Fin (2*m+1)) : Fin (2*m+1) :=
  ⟨oval m i.val, oval_bound i.isLt⟩

private lemma omap_inj (m : ℕ) : Function.Injective (omap m) := by
  intro ⟨i,hi⟩ ⟨j,hj⟩ eq
  have eq := congrArg Fin.val eq
  change oval m i=oval m j at eq
  apply Fin.ext
  change i=j
  unfold oval at eq
  split_ifs at eq with iz im jz jm jz jm jz jm <;>
    first
    | omega
    | (have := wl_bounds (show j-1 < m by omega); omega)
    | (have := wl_bounds (show i-1 < m by omega); omega)
    | (have H := wl_inj (show i-1 < m by omega) (show j-1 < m by omega) eq; omega)
    | (have H := wl_inj (show 2*m-i < m by omega) (show 2*m-j < m by omega)
          (Nat.add_left_cancel eq); omega)
    | (have H := wl_bounds (show i-1 < m by omega)
       have K := wl_bounds (show 2*m-j < m by omega)
       omega)
    | (have H := wl_bounds (show j-1 < m by omega)
       have K := wl_bounds (show 2*m-i < m by omega)
       omega)

private noncomputable def oddPerm (m : ℕ) : Equiv.Perm (Fin (2*m+1)) :=
  Equiv.ofBijective (omap m) (Finite.injective_iff_bijective.mp (omap_inj m))

private def oedge (m i : ℕ) : ℕ :=
  if i=0 then 1 else if i=m ∨ i=2*m then m else
    if i < m then (if i%2=1 then m-i else m+1+i)
    else (if i%2=1 then 3*m+1-i else i-m)

private lemma mod_delta {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (b+n-a)%n = if a ≤ b then b-a else b+n-a := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

private lemma diff_odd {m : ℕ} (hm : 2 ≤ m) (i : Fin (2*m+1)) :
    diff (oddPerm m) i = oedge m i.val := by
  obtain ⟨i,hi⟩ := i
  by_cases last : i=2*m
  · subst i
    simp only [diff,finRotate_last',oddPerm,Equiv.ofBijective_apply,omap,Fin.val_mk]
    rw [mod_delta (oval_bound (by omega)) (oval_bound (by omega))]
    simp [oval,wlabel,oedge,show 2*m ≠ 0 by omega,show ¬2*m ≤ m by omega]
    omega
  · have il : i < 2*m := by omega
    simp only [diff,finRotate_of_lt il,oddPerm,Equiv.ofBijective_apply,omap,Fin.val_mk]
    rw [mod_delta (oval_bound hi) (oval_bound (by omega))]
    by_cases iz : i=0
    · subst i
      simp [oval,wlabel,oedge,show 1 ≤ m by omega]
    by_cases mid : i=m
    · subst i
      simp only [oval,oedge,if_neg iz,if_pos (show m ≤ m by omega),true_or,
        if_true,if_neg (show m+1≠0 by omega),if_neg (show ¬m+1 ≤ m by omega)]
      have H : 2*m-(m+1)=m-1 := by omega
      rw [H]
      split_ifs <;> omega
    by_cases im : i < m
    · simp only [oedge,if_neg iz,if_neg (show ¬(i=m ∨ i=2*m) by omega),if_pos im,oval,
        if_pos im.le,if_neg (show i+1≠0 by omega),if_pos (show i+1 ≤ m by omega),wlabel]
      split_ifs <;> omega
    · simp only [oedge,if_neg iz,if_neg (show ¬(i=m ∨ i=2*m) by omega),if_neg im,oval,
        if_neg (show ¬i ≤ m by omega),if_neg (show i+1≠0 by omega),if_neg (show ¬i+1 ≤ m by omega),wlabel]
      split_ifs <;> omega

private lemma card_two_of {n : ℕ} {f : Fin n → ℕ} {x : ℕ} (i j : Fin n) (ne : i≠j)
    (hf : ∀ z, f z=x ↔ z=i ∨ z=j) : (Finset.univ.filter (fun z => f z=x)).card=2 := by
  have heq : Finset.univ.filter (fun z => f z=x) = {i,j} := by ext z; simp [hf]
  rw [heq,Finset.card_pair ne]

theorem odd_witness (m : ℕ) (hm : 2 ≤ m) :
    ∃ σ : Equiv.Perm (Fin (2*m+1)), cnt σ 1=2 ∧ cnt σ m=2 ∧
      ∀ v : ℕ, v≠1 → v≠m → cnt σ v ≤ 1 := by
  refine ⟨oddPerm m,?_,?_,?_⟩
  · let t : Fin (2*m+1) := ⟨if (m-1)%2=1 then m-1 else m+1,by split <;> omega⟩
    apply card_two_of (0 : Fin (2*m+1)) t (by
      intro eq; have e := congrArg Fin.val eq; change 0=(if (m-1)%2=1 then m-1 else m+1) at e
      split at e <;> omega)
    intro ⟨j,hj⟩
    rw [diff_odd hm,Fin.ext_iff,Fin.ext_iff]
    change oedge m j=1 ↔ j=0 ∨ j=if (m-1)%2=1 then m-1 else m+1
    unfold oedge
    split_ifs <;> omega
  · apply card_two_of (⟨m,by omega⟩ : Fin (2*m+1)) ⟨2*m,by omega⟩ (by
      intro h; have e := congrArg Fin.val h; dsimp at e; omega)
    intro ⟨j,hj⟩
    rw [diff_odd hm,Fin.ext_iff,Fin.ext_iff]
    change oedge m j=m ↔ j=m ∨ j=2*m
    unfold oedge
    split_ifs <;> omega
  · intro v v1 vm
    apply Finset.card_le_one.mpr
    intro ⟨i,hi⟩ h1 ⟨j,hj⟩ h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [diff_odd hm] at e1 e2
    change oedge m i=v at e1
    change oedge m j=v at e2
    apply Fin.ext
    change i=j
    unfold oedge at e1 e2
    split_ifs at e1 <;> split_ifs at e2 <;> omega

end OMA.A341838

namespace OMA.A341838
open Finset OMA.S_oeis_a341838

theorem sum_counts {R : Type*} [AddCommMonoid R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : ℕ → R) : ∑ v ∈ range n, cnt σ v • f v = ∑ j, f (diff σ j) := by
  classical
  simp_rw [cnt, ← sum_const, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mem_range.mpr (show diff σ j < n from Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))]

theorem sum_cnt {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∑ v ∈ range n, cnt σ v = n := by
  simpa using sum_counts σ (fun _ => (1:ℕ))

private theorem cast_diff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (diff σ j : ZMod n) = ((σ (finRotate n j)).val : ZMod n) - ((σ j).val : ZMod n) := by
  rw [diff,ZMod.natCast_mod,Nat.cast_sub (by have := (σ j).isLt; omega),Nat.cast_add]
  simp

theorem weighted_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ v ∈ range n, cnt σ v • (v : ZMod n) = 0 := by
  rw [sum_counts]
  simp_rw [cast_diff]
  rw [sum_sub_distrib, Equiv.sum_comp (finRotate n) (fun i => ((σ i).val : ZMod n)),sub_self]

theorem cnt_zero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : cnt σ 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j h
  have z := (mem_filter.mp h).2
  have eq := cast_diff σ j
  rw [z,Nat.cast_zero] at eq
  have cong := (ZMod.natCast_eq_natCast_iff ..).mp (sub_eq_zero.mp eq.symm)
  have same := cong.eq_of_lt_of_lt (σ (finRotate n j)).isLt (σ j).isLt
  have fixed := σ.injective (Fin.ext same)
  cases n with
  | zero => omega
  | succ m =>
    rw [finRotate_apply] at fixed
    have val := congrArg Fin.val fixed
    simp only [Fin.val_add,Fin.val_one'] at val
    have jlt := j.isLt
    rw [Nat.mod_eq_of_lt (by omega : 1 < m+1)] at val
    by_cases h : j.val+1 < m+1
    · rw [Nat.mod_eq_of_lt h] at val
      omega
    · rw [show j.val+1=m+1 by omega,Nat.mod_self] at val
      omega

private def base (v : ℕ) := if v=0 then 0 else 1

private theorem base_total {n : ℕ} (hn : 0 < n) : ∑ v ∈ range n, base v = n-1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [sum_range_succ',base]

theorem repeated {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ v ∈ range n, 2 ≤ cnt σ v := by
  by_contra! none
  have le := sum_le_sum (s:=range n) (g:=base) (f:=cnt σ) (fun v hv => by
    by_cases h : v=0
    · simp [h,base,cnt_zero (by omega) σ]
    · simpa [base,h] using (show cnt σ v ≤ 1 by have := none v hv; omega))
  rw [sum_cnt,base_total (by omega)] at le
  omega

theorem odd_obstruction {n : ℕ} (hn : 4 ≤ n) (ho : Odd n) (σ : Equiv.Perm (Fin n)) :
    (∃ v ∈ range n, 3 ≤ cnt σ v) ∨
      ∃ v ∈ range n, ∃ w ∈ range n, v ≠ w ∧ 2 ≤ cnt σ v ∧ 2 ≤ cnt σ w := by
  obtain ⟨r,hr,h2⟩ := repeated hn σ
  by_contra! fail
  obtain ⟨h3,hpair⟩ := fail
  have rz : r≠0 := by rintro rfl; rw [cnt_zero (by omega) σ] at h2; omega
  let bound (v : ℕ) := base v + if r=v then 1 else 0
  have upper (v : ℕ) (hv : v∈range n) : cnt σ v ≤ bound v := by
    by_cases a : v=0
    · simp [a,cnt_zero (by omega) σ]
    by_cases b : r=v
    · have := h3 v hv
      simp [bound,base,a,b]
      omega
    · have := hpair r hr v hv b h2
      simpa [bound,base,a,b] using (show cnt σ v≤1 by omega)
  have total : ∑ v ∈ range n, bound v = n := by
    simp [bound,sum_add_distrib,base_total (by omega : 0<n),hr]
    omega
  have eq (v : ℕ) (hv : v∈range n) : cnt σ v = bound v := by
    by_contra neq
    have strict := sum_lt_sum upper ⟨v,hv,lt_of_le_of_ne (upper v hv) neq⟩
    rw [sum_cnt,total] at strict
    omega
  have modsum : ∑ v ∈ range n, (v : ZMod n) = 0 := by
    rw [← Nat.cast_sum, sum_range_id]
    obtain ⟨m,hm⟩ := ho
    have h : n*(n-1)/2=n*m := by
      rw [show n-1=m*2 by omega,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
    simp [h]
  have w := weighted_zero σ
  rw [sum_congr rfl (fun v hv => by rw [eq v hv]), show
      (∑ v ∈ range n, bound v • (v : ZMod n)) =
        (∑ v ∈ range n, (v : ZMod n)) + (r : ZMod n) by
    simp_rw [bound,add_nsmul,sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro v hv
      by_cases z : v=0 <;> simp [base,z]
    · simp [ite_smul,hr]] at w
  rw [modsum,zero_add] at w
  have d := (ZMod.natCast_eq_zero_iff r n).mp w
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero rz) d
  have := mem_range.mp hr
  omega

end OMA.A341838

namespace OMA.A341838
open S_oeis_a341838 Finset

private noncomputable def cost (c : ℕ) : ℝ := c * Real.log c

private theorem cost_nonneg (c : ℕ) : 0 ≤ cost c := by
  rcases c with _ | c
  · simp [cost]
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos c))

private theorem cost_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : cost a ≤ cost b := by
  unfold cost
  exact mul_le_mul (by exact_mod_cast hab)
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab))
    (Real.log_nonneg (by exact_mod_cast ha)) (by positivity)

private theorem cost_one_or_zero {c : ℕ} (hc : c ≤ 1) : cost c = 0 := by
  interval_cases c <;> simp [cost]

private theorem log_four : Real.log 4 = cost 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; simp [cost]
private theorem log_sixteen : Real.log 16 = cost 2 + cost 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; simp [cost]; ring

private theorem entropy_cost {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hs : ∑ v ∈ range n, cnt σ v = n) :
    entropy σ = Real.log n - (∑ v ∈ range n, cost (cnt σ v)) / n := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have hsum : ∑ v ∈ range n, (cnt σ v:ℝ) = n := by exact_mod_cast hs
  have term (c : ℕ) : Real.negMulLog ((c:ℝ)/n) = (c * Real.log n - cost c)/n := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [Real.negMulLog, cost]
    · rw [Real.negMulLog, Real.log_div (by exact_mod_cast hc) n0]
      unfold cost
      ring
  simp only [entropy, term, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  field_simp

private theorem even_cost_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∃ v ∈ range n, 2 ≤ cnt σ v) :
    Real.log 4 ≤ ∑ v ∈ range n, cost (cnt σ v) := by
  obtain ⟨v,hv,hc⟩ := h
  rw [log_four]
  exact (cost_mono (by decide) hc).trans (single_le_sum (fun i _ => cost_nonneg (cnt σ i)) hv)

private theorem odd_cost_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : (∃ v ∈ range n, 3 ≤ cnt σ v) ∨
      ∃ v ∈ range n, ∃ w ∈ range n, v ≠ w ∧ 2 ≤ cnt σ v ∧ 2 ≤ cnt σ w) :
    Real.log 16 ≤ ∑ v ∈ range n, cost (cnt σ v) := by
  rcases h with ⟨v,hv,hc⟩ | ⟨v,hv,w,hw,hvw,cv,cw⟩
  · have hlog : Real.log 16 ≤ cost 3 := by
      have := Real.log_le_log (show (0:ℝ) < 16 by norm_num) (show (16:ℝ) ≤ 3^3 by norm_num)
      simpa [Real.log_pow, cost] using this
    exact hlog.trans ((cost_mono (by decide) hc).trans
      (single_le_sum (fun i _ => cost_nonneg (cnt σ i)) hv))
  · rw [log_sixteen, ← add_sum_erase _ _ hv]
    exact add_le_add (cost_mono (by decide) cv) ((cost_mono (by decide) cw).trans
      (single_le_sum (fun i _ => cost_nonneg (cnt σ i)) (mem_erase.mpr ⟨hvw.symm,hw⟩)))

private theorem even_cost_eq {n m : ℕ} (hm : m < n) (σ : Equiv.Perm (Fin n))
    (hv : cnt σ m = 2) (hi : ∀ v, v ≠ m → cnt σ v ≤ 1) :
    (∑ v ∈ range n, cost (cnt σ v)) = Real.log 4 := by
  rw [log_four, ← Finset.add_sum_erase _ _ (mem_range.mpr hm), hv]
  simp only [add_eq_left]
  exact sum_eq_zero fun i h => cost_one_or_zero (hi i (mem_erase.mp h).1)

private theorem odd_cost_eq {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) (σ : Equiv.Perm (Fin n))
    (h1 : cnt σ 1 = 2) (hm2 : cnt σ m = 2) (hi : ∀ v, v ≠ 1 → v ≠ m → cnt σ v ≤ 1) :
    (∑ v ∈ range n, cost (cnt σ v)) = Real.log 16 := by
  rw [log_sixteen, ← add_sum_erase _ _ (mem_range.mpr (by omega : 1<n))]
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(by omega : m ≠ 1),mem_range.mpr hmn⟩)]
  rw [h1,hm2]
  have z : ∑ i ∈ ((range n).erase 1).erase m, cost (cnt σ i) = 0 :=
    sum_eq_zero fun i h => cost_one_or_zero (hi i (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1)
  rw [z, add_zero]

end OMA.A341838

namespace OMA.A341838
open S_oeis_a341838 Finset

theorem max_entropy (n : ℕ) (hn : 4 ≤ n) :
    (∃ σ : Equiv.Perm (Fin n), entropy σ = Real.log n - Real.log (10 - 6 * (-1)^n) / n) ∧
    ∀ σ : Equiv.Perm (Fin n), entropy σ ≤ Real.log n - Real.log (10 - 6 * (-1)^n) / n := by
  rcases Nat.even_or_odd n with ⟨m,he⟩ | ⟨m,ho⟩
  · have en : n = 2*m := by omega
    clear he
    subst n
    have hm : 2 ≤ m := by omega
    have hv : (10 - 6 * (-1:ℝ)^(2*m)) = 4 := by norm_num [pow_mul]
    rw [hv]
    obtain ⟨σ,hx,rest⟩ := even_witness m hm
    constructor
    · refine ⟨σ, ?_⟩
      rw [entropy_cost (by omega) σ (sum_cnt σ), even_cost_eq (by omega) σ hx rest]
    · intro τ
      rw [entropy_cost (by omega) τ (sum_cnt τ)]
      gcongr
      exact even_cost_bound τ (repeated hn τ)
  · have en : n = 2*m+1 := by omega
    clear ho
    subst n
    have hm : 2 ≤ m := by omega
    have hv : (10 - 6 * (-1:ℝ)^(2*m+1)) = 16 := by norm_num [pow_succ, pow_mul]
    rw [hv]
    obtain ⟨σ,h1,hx,rest⟩ := odd_witness m hm
    constructor
    · refine ⟨σ, ?_⟩
      rw [entropy_cost (by omega) σ (sum_cnt σ), odd_cost_eq hm (by omega) σ h1 hx rest]
    · intro τ
      rw [entropy_cost (by omega) τ (sum_cnt τ)]
      gcongr
      exact odd_cost_bound τ (odd_obstruction hn ⟨m, by omega⟩ τ)

end OMA.A341838

theorem OMA.solution : type_of% @OMA.S_oeis_a341838.main := OMA.A341838.max_entropy
