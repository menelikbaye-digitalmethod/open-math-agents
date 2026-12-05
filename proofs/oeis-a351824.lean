import OMAStatements.S_oeis_a351824
namespace OMA.S_oeis_a351824
-- Floor-difference proof adapted from the A249351 formalization, PR 64042.
lemma side_mono (n k : ℕ) (hk : 1 ≤ k) : side n (k + 1) ≤ side n k := by
  dsimp [side,tri]
  rw [show k + 1 + 1 = k + 2 by ring]
  split_ifs with h1 h2
  · apply Nat.add_le_add_left
    have hkpos : 0 < k := by omega
    have htri : k * (k + 1) / 2 ≤ (k + 1) * (k + 2) / 2 := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ (k + 1))
    calc
      (n - (k + 1) * (k + 2) / 2) / (k + 1)
          ≤ (n - (k + 1) * (k + 2) / 2) / k := Nat.div_le_div_left (Nat.le_succ k) hkpos
      _ ≤ (n - k * (k + 1) / 2) / k := Nat.div_le_div_right (Nat.sub_le_sub_left htri n)
  · exfalso
    have htri : k * (k + 1) / 2 ≤ (k + 1) * (k + 2) / 2 := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ (k + 1))
    omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma div_sub_pred_div (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ((m / j : ℕ) : ℤ) - (((m - 1) / j : ℕ) : ℤ) = if j ∣ m then 1 else 0 := by
  by_cases hd : j ∣ m
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    have hq : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    have h1 : j * q / j = q := Nat.mul_div_cancel_left q hj
    have hsub : j * q - 1 = j * (q - 1) + (j - 1) := by
      calc
        j * q - 1 = j * (q - 1 + 1) - 1 := by congr 2; omega
        _ = j * (q - 1) + j - 1 := by rw [Nat.mul_add, Nat.mul_one]
        _ = j * (q - 1) + (j - 1) := by omega
    have h2 : (j * q - 1) / j = q - 1 := by
      rw [hsub, Nat.mul_add_div hj, Nat.div_eq_of_lt (by omega : j - 1 < j), add_zero]
    rw [h1, h2]
    omega
  · rw [if_neg hd]
    have hrem : 0 < m % j := by
      by_contra h0
      have hm0 : m % j = 0 := by omega
      exact hd (Nat.dvd_of_mod_eq_zero hm0)
    have hdiv_eq : m = j * (m / j) + m % j := (Nat.div_add_mod m j).symm
    have hmod_lt : m % j < j := Nat.mod_lt m hj
    have hsub : m - 1 = j * (m / j) + (m % j - 1) := by omega
    have h2 : (m - 1) / j = m / j := by
      rw [hsub, Nat.mul_add_div hj, Nat.div_eq_of_lt (by omega : m % j - 1 < j), add_zero]
    rw [h2, sub_self]

lemma side_delta (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    (side n j : ℤ) - (side (n - 1) j : ℤ) = ((if retained n j then 1 else 0 : ℕ) : ℤ) := by
  dsimp [side,retained,tri]
  set t := j * (j + 1) / 2
  by_cases hle : t ≤ n
  · by_cases hlt : t < n
    · have hle_prev : t ≤ n - 1 := by omega
      rw [if_pos hle, if_pos hle_prev]
      have hm : 1 ≤ n - t := by omega
      have hsub : n - 1 - t = (n - t) - 1 := by omega
      have hdiv := div_sub_pred_div (n - t) j hm hj
      by_cases hd : j ∣ n - t
      · rw [if_pos ⟨hle, hd⟩]
        rw [if_pos hd] at hdiv
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hsub]
        linarith
      · rw [if_neg (fun h => hd h.2)]
        rw [if_neg hd] at hdiv
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_zero, hsub]
        linarith
    · have heq : n = t := by omega
      have hnot_prev : ¬ (t ≤ n - 1) := by omega
      rw [if_pos hle, if_neg hnot_prev, heq, Nat.sub_self, Nat.zero_div]
      rw [if_pos ⟨le_rfl, dvd_zero j⟩]
      norm_num
  · have hnot_prev : ¬ (t ≤ n - 1) := by omega
    rw [if_neg hle, if_neg hnot_prev, if_neg (fun h => hle h.1)]
    norm_num


end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

def eps (i : ℕ) : ℤ := if i%2=0 then 1 else -1
def extent (n j q : ℕ) : ℤ := (side n j-q : ℕ)

theorem path_eq (n M q : ℕ) :
  pathX n M q=(∑ i ∈ Finset.range M, eps i*extent n (i+1) q)-
    (if M%2=1 then extent n (M+1) q else 0) := by
  induction M with
  | zero => simp [pathX]
  | succ i ih =>
    change (∑ k ∈ Finset.range (i+1), if k%2=0 then extent n (k+1) q-extent n (k+2) q else 0)=_
    simp only [Finset.sum_range_succ]
    change pathX n i q + _ = _
    rw [ih]
    by_cases e : i%2=0
    · simp [e,eps,show (i+1)%2=1 by omega]; ring
    · simp [eps,show i%2=1 by omega,show (i+1)%2=0 by omega]; ring

theorem tri_next (j : ℕ) : tri (j+1)=tri j+j+1 := by
  unfold tri
  have even : 2∣j*(j+1) := by
    rcases Nat.even_or_odd j with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨k*(j+1),by rw [h]; ring⟩
    · exact ⟨j*(k+1),by rw [h]; ring⟩
  have e : (j+1)*(j+1+1)=j*(j+1)+2*(j+1) := by ring
  rw [e]; omega

theorem tri_ge (j : ℕ) : j ≤ tri j := by
  induction j with
  | zero => decide
  | succ j ih => rw [tri_next]; omega

theorem side_tail {m n : ℕ} (h : m ≤ n) : side m (n+1)=0 := by
  have hi := tri_ge (n+1)
  exact if_neg (show ¬tri (n+1) ≤ m by omega)

theorem coord (n q : ℕ) (hn : 1 ≤ n) :
    width n q=∑ i ∈ Finset.range n,
      if retained n (i+1) ∧ q<side n (i+1) then eps i else 0 := by
  rw [width,path_eq,path_eq]
  simp only [extent,side_tail (le_refl n),side_tail (Nat.sub_le n 1),Nat.zero_sub,Nat.cast_zero,
    ite_self,sub_zero,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd := side_delta n (i+1) hn (by omega)
  by_cases h : retained n (i+1)
  · rw [if_pos h] at hd
    by_cases hh : q<side n (i+1)
    · rw [if_pos ⟨h,hh⟩,←mul_sub]
      have eql : (((side n (i+1)-q : ℕ) : ℤ)-((side (n-1) (i+1)-q : ℕ) : ℤ))=1 := by omega
      rw [eql,mul_one]
    · simp [hh,show side n (i+1)-q=0 by omega,show side (n-1) (i+1)-q=0 by omega]
  · rw [if_neg h] at hd
    have eq : side n (i+1)=side (n-1) (i+1) := by omega
    rw [if_neg (fun t => h t.1),eq,sub_self]

theorem side_strict {n j : ℕ} (hj : 0<j) (ht : tri j ≤ n) : side n (j+1)<side n j := by
  by_cases h : tri (j+1) ≤ n
  · simp [side,ht,h]
    let v := (n-tri (j+1))/(j+1)
    have bound : (j+1)*v ≤ n-tri (j+1) := Nat.mul_div_le _ _
    have lo : v+1  ≤  (n-tri j)/j := by
      apply (Nat.le_div_iff_mul_le hj).2
      rw [tri_next] at bound h
      nlinarith [Nat.sub_add_cancel h,Nat.sub_add_cancel ht]
    change (n-tri (j+1))/(j+1) < (n-tri j)/j
    exact lo
  · simp [side,ht,h]

theorem side_compare {j k n : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : side n k ≤ side n j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k h ih => exact (side_mono n k (by omega)).trans ih

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

def increment (n j : ℕ) : ℤ := if retained n j then eps (j-1) else 0
def depth (n t : ℕ) : ℤ := ∑ i ∈ Finset.range t, increment n (i+1)
theorem cut_le (n q : ℕ) : cut n q ≤ n := Nat.findGreatest_le n

theorem in_cut {n j q : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) : j ≤ cut n q ↔ q < side n j := by
  constructor
  · intro h
    have z : cut n q≠0 := by omega
    have hit : q<side n (cut n q) := Nat.findGreatest_of_ne_zero (P:=fun j=>q<side n j) (n:=n) rfl z
    exact lt_of_lt_of_le hit (side_compare hj h)
  · exact Nat.le_findGreatest (P:=fun j=>q<side n j) hn

theorem width_cut (n q : ℕ) (hn : 1 ≤ n) : width n q=depth n (cut n q) := by
  rw [coord _ _ hn,depth]
  have hsub : Finset.range (cut n q) ⊆ Finset.range n := Finset.range_mono (cut_le _ _)
  have small : (∑ i ∈ Finset.range (cut n q), if retained n (i+1) ∧ q<side n (i+1) then eps i else 0)
      =∑ i ∈ Finset.range (cut n q),increment n (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh : i < cut n q := Finset.mem_range.1 hi
    have ok := (in_cut (n:=n) (q:=q) (j:=i+1) (by omega) (by have h:=cut_le n q;omega)).mp (by omega)
    simp only [ok,and_true,increment,Nat.add_sub_cancel]
  rw [←small]
  symm
  apply Finset.sum_subset hsub
  intro i hi ho
  simp only [Finset.mem_range] at hi ho
  have bad : ¬q<side n (i+1) := fun h=>ho (show i< cut n q from (in_cut (by omega) (by omega)).2 h)
  simp [bad]

theorem cut_outer {n j : ℕ} (hj : 1 ≤ j) (ht : tri j ≤ n) : cut n (side n j)=j-1 := by
  have hi := tri_ge j
  have up : ¬j ≤ cut n (side n j) := fun e=>(lt_irrefl _) ((in_cut hj (by omega)).1 e)
  by_cases hj₁ : 1<j
  · have hh : tri (j-1) ≤ n := by have ex := tri_next (j-1); rw [Nat.sub_add_cancel hj] at ex; omega
    have hlt := side_strict (n:=n) (j:=j-1) (by omega) hh
    rw [Nat.sub_add_cancel hj] at hlt
    have lo := (in_cut (by omega : 1 ≤ j-1) (by omega)).2 hlt
    omega
  · omega

theorem cut_inner {n j : ℕ} (hj : 1 ≤ j) (ht : tri j ≤ n) :
    cut n (side n j-1)=j := by
  have hi := tri_ge j
  have hs := side_strict hj ht
  have low := (in_cut hj (by omega : j ≤ n)).2 (by omega : side n j-1<side n j)
  by_contra! bad
  have bound := cut_le n (side n j-1)
  have e := (in_cut (by omega : 1 ≤ j+1) (by omega)).1 (by omega : j+1 ≤ cut n (side n j-1))
  omega

theorem depth_next (n j : ℕ) : depth n (j+1)=depth n j+increment n (j+1) :=
  Finset.sum_range_succ _ j

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

def hit (n j : ℕ) : ℤ := if j∣n then 1 else 0
def event (n j : ℕ) : ℤ := if retained n j then eps (j-1) else 0

theorem odd_ret (n k : ℕ) (h : tri (2*k+1)  ≤  n) : retained n (2*k+1) ↔ (2*k+1)∣n := by
  have t : tri (2*k+1)=(2*k+1)*(k+1) := by
    unfold tri
    have eq : (2*k+1)*(2*k+1+1)=2*((2*k+1)*(k+1)) := by ring
    rw [eq]; omega
  change (_ ∧ (2*k+1)∣n-tri (2*k+1)) ↔ _
  rw [and_iff_right h, Nat.dvd_sub_iff_left h (t ▸ dvd_mul_right (2*k+1) (k+1))]

theorem even_ret (n k : ℕ) (hk : 0<k) (h : tri (2*k)  ≤  n) :
    retained n (2*k) ↔ k∣n ∧ ¬2*k∣n := by
  have t : tri (2*k)=k*(2*k+1) := by
    unfold tri; rw [show 2*k*(2*k+1)=2*(k*(2*k+1)) by ring]; omega
  change (_ ∧ (2*k)∣n-tri (2*k)) ↔ _
  rw [and_iff_right h,t]
  by_cases hd : k∣n
  · obtain ⟨m,rfl⟩ := hd
    have le : 2*k+1  ≤  m := (Nat.le_of_mul_le_mul_left (t ▸ h) hk)
    rw [←Nat.mul_sub,show 2*k=k*2 by ring]
    simp only [Nat.mul_dvd_mul_iff_left hk,dvd_mul_right]
    change (2 ∣ m-(k*2+1)) ↔ (True ∧ ¬2 ∣ m)
    have hx := Nat.sub_add_cancel (by omega : k*2+1 ≤ m)
    generalize m-(k*2+1)=z at hx ⊢
    simp only [true_and, Nat.dvd_iff_mod_eq_zero]
    omega
  · simp only [hd,false_and,iff_false]
    intro e
    have ee := dvd_trans (dvd_mul_left k 2) e
    exact hd ((Nat.dvd_sub_iff_left (t ▸ h) (dvd_mul_right k (2*k+1))).mp ee)

theorem event_repr (n j : ℕ) (hj : 1  ≤  j) (ht : tri j  ≤  n) :
    event n j=hit n j-(if j%2=0 then hit n (j/2) else 0) := by
  rcases Nat.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [show k+k=2*k by omega] at *
    rw [event,if_congr (even_ret n k (by omega) ht) rfl rfl]
    simp only [eps,show (2*k-1)%2=1 by omega,show (2*k)%2=0 by omega,
      show 2*k/2=k by omega,hit]
    have imp : 2*k∣n → k∣n := dvd_trans (dvd_mul_left k 2)
    split_ifs <;> first | omega | tauto
  · rw [event,if_congr (odd_ret n k ht) rfl rfl]
    simp [eps,hit,show (2*k+1)%2=1 by omega]

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

def divcount (n t : ℕ) : ℤ := ∑ i ∈ Finset.range t, hit n (i+1)
theorem divstep (n t : ℕ) : divcount n (t+1)=divcount n t+hit n (t+1) := Finset.sum_range_succ _ _

theorem depthFormula {n t : ℕ} (h : tri t ≤ n) : depth n t=divcount n t-divcount n (t/2) := by
  induction t with
  | zero => simp [depth,divcount]
  | succ t ih =>
    have ih' := ih (by rw [tri_next] at h; omega)
    rw [depth_next,divstep,ih']
    change _ + event n (t+1) = _
    rw [event_repr _ _ (by omega) h]
    by_cases e : (t+1)%2=0
    · rw [if_pos e,show (t+1)/2=t/2+1 by omega,divstep]; ring
    · rw [if_neg e,show (t+1)/2=t/2 by omega]; ring

theorem divmono (n : ℕ) : Monotone (divcount n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [divstep]
  dsimp [hit]; split <;> omega

theorem depthNN (n t : ℕ) : 0 ≤ depth n t := by
  induction t with
  | zero => simp [depth]
  | succ t ih =>
    by_cases h : tri (t+1) ≤ n
    · rw [depthFormula h]
      exact sub_nonneg.2 (divmono n (by omega))
    · have bad : ¬retained n (t+1) := fun h' => h h'.1
      simpa [depth_next,increment,bad] using ih

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

/-- The next index at which the birth level has disappeared, with n+1
for a layer passing through the center. -/
noncomputable def stop (n j : ℕ) := sInf {e : ℕ | j<e ∧ (e=n+1 ∨ depth n e ≤ depth n (j-1))}

theorem stopSpec {n j : ℕ} (hj : j ≤ n) :
    j< stop n j ∧ stop n j ≤ n+1 ∧
    (stop n j=n+1 ∨ depth n (stop n j) ≤ depth n (j-1)) := by
  let s : Set ℕ := {e | j<e ∧ (e=n+1 ∨ depth n e ≤ depth n (j-1))}
  have he : n+1∈s := ⟨by omega,Or.inl rfl⟩
  have hs := Nat.sInf_mem (⟨n+1,he⟩ : s.Nonempty)
  exact ⟨hs.1,Nat.sInf_le he,hs.2⟩

theorem beforeStop {n j t : ℕ} (h : j<t) (he : t< stop n j) : depth n (j-1)< depth n t := by
  by_contra! bad
  have early : stop n j ≤ t := Nat.sInf_le (show t∈{e : ℕ | j<e ∧
    (e=n+1 ∨ depth n e ≤ depth n (j-1))} from ⟨h,Or.inr bad⟩)
  omega

theorem cutOuterWidth {n j : ℕ} (h : 1 ≤ j) (ht : tri j ≤ n) :
    width n (side n j)=depth n (j-1) := by
  have hi := tri_ge j
  rw [width_cut _ _ (by omega),cut_outer h ht]

theorem cutInnerWidth {n j : ℕ} (h : 1 ≤ j) (ht : tri j ≤ n) :
    width n (side n j-1)=depth n j := by
  have hi := tri_ge j
  rw [width_cut _ _ (by omega),cut_inner h ht]

theorem oddDepth {n j : ℕ} (hj : 1 ≤ j) (odd : j%2=1) (h : retained n j) :
    depth n j=depth n (j-1)+1 := by
  have eq := depth_next n (j-1)
  rw [Nat.sub_add_cancel hj] at eq
  simpa only [increment,if_pos h,eps,if_pos (show (j-1)%2=0 by omega)] using eq

theorem deadRun {n j : ℕ} (hj : 1 ≤ j) (ht : tri j ≤ n) (inactive : ¬retained n j) :
    runCells n j=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro q h
  obtain ⟨hq,cond⟩ := Finset.mem_filter.1 h
  rw [Finset.mem_range] at hq
  have e := cond (side n j-1) (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
  rw [cutOuterWidth hj ht,cutInnerWidth hj ht] at e
  have eq := depth_next n (j-1)
  rw [Nat.sub_add_cancel hj] at eq
  simp [increment,inactive] at eq
  omega

theorem stopDrops {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (ho : j%2=1) (act : retained n j)
    (hreal : stop n j ≤ n) : retained n (stop n j) ∧ stop n j%2=0 := by
  obtain ⟨lo,_,e|drop⟩ := stopSpec hn
  · omega
  have hp : depth n (j-1)< depth n (stop n j-1) := by
    rcases eq_or_lt_of_le (by omega : j ≤ stop n j-1) with eq|lt
    · rw [←eq,oddDepth hj ho act]; omega
    · exact beforeStop lt (by omega)
  have hh := depth_next n (stop n j-1)
  rw [Nat.sub_add_cancel (by omega)] at hh
  by_cases live : retained n (stop n j)
  · refine ⟨live,?_⟩
    simp only [increment,if_pos live,eps] at hh
    split at hh <;> omega
  · simp [increment,live] at hh; omega

theorem run_eq {n j : ℕ} (hj : 1 ≤ j) (odd : j%2=1) (act : retained n j) :
    runCells n j=Finset.Ico (side n (stop n j)) (side n j) := by
  have ht : tri j ≤ n := act.1
  have hi := tri_ge j
  have hn : j ≤ n := by omega
  have npos : 1 ≤ n := by omega
  obtain ⟨se,sb,sd⟩ := stopSpec hn
  have positive := side_strict hj ht
  ext q
  rw [runCells,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨hq,all⟩
    refine ⟨?_,hq⟩
    by_contra! small
    rcases sd with e | hd
    · rw [e,side_tail (le_refl n)] at small; omega
    · have real : stop n j ≤ n := by
        by_contra! h
        have e : stop n j=n+1 := by omega
        rw [e,side_tail (le_refl n)] at small; omega
      obtain ⟨ret,_⟩ := stopDrops hj hn odd act real
      have le := side_compare (n:=n) hj se.le
      have h := all (side n (stop n j)-1) (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
      rw [cutOuterWidth hj ht,cutInnerWidth (by omega) ret.1] at h
      omega
  · rintro ⟨hlo,hhi⟩
    refine ⟨hhi,?_⟩
    intro z hz
    obtain ⟨hzq,hzj⟩ := Finset.mem_Ico.1 hz
    rw [cutOuterWidth hj ht,width_cut n z npos]
    have dj := (in_cut hj hn).2 hzj
    have lt : cut n z< stop n j := by
      by_contra! ee
      have cn := cut_le n z
      have bad := (in_cut (q:=z) (n:=n) (j:=stop n j) (by omega) (by omega)).1 ee
      omega
    rcases eq_or_lt_of_le dj with e|e
    · rw [←e,oddDepth hj odd act]; omega
    · exact beforeStop e lt

end OMA.S_oeis_a351824

namespace StairStack

/-- The list is ordered from the top down. A rise pushes the time of the rise. -/
def stack (h : ℕ → ℤ) : ℕ → List ℕ
  | 0 => []
  | t+1 =>
    if h t < h (t+1) then (t+1) :: stack h t
    else if h (t+1) < h t then (stack h t).tail else stack h t

def UnitSteps (h : ℕ → ℤ) : Prop :=
  ∀ t, -1 ≤ h (t+1) - h t ∧ h (t+1) - h t ≤ 1

theorem length_eq {h : ℕ → ℤ} (hz : h 0 = 0) (hn : ∀ t, 0 ≤ h t)
    (hs : UnitSteps h) (t : ℕ) : ((stack h t).length : ℤ) = h t := by
  induction t with
  | zero => simp [stack, hz]
  | succ t ih =>
    obtain ⟨lo, hi⟩ := hs t
    have pos := hn (t+1)
    rw [stack]
    split
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
    · split
      · rw [List.length_tail]; omega
      · omega

/-- Throughout a positive excursion the original push remains in the same
place above the older labels. The existential list records newer labels. -/
theorem active {h : ℕ → ℤ} (hz : h 0 = 0) (hn : ∀ t, 0 ≤ h t)
    (hs : UnitSteps h) {j t : ℕ} (jt : j < t)
    (above : ∀ k, j < k → k ≤ t → h j < h k) :
    ∃ newer, stack h t = newer ++ (j+1) :: stack h j := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ t) with eq | lt
    · subst t
      exact ⟨[], by simp [stack, above (j+1) (by omega) (by omega)]⟩
    · obtain ⟨xs, hx⟩ := ih lt (fun k h₁ h₂ => above k h₁ (by omega))
      rw [stack, hx]
      split
      · exact ⟨(t+1)::xs, rfl⟩
      · split
        · cases xs with
          | nil =>
            have before := length_eq hz hn hs t
            have start := length_eq hz hn hs j
            rw [hx] at before
            simp only [List.nil_append, List.length_cons, Nat.cast_add, Nat.cast_one] at before
            have after := above (t+1) (by omega) (by omega)
            omega
          | cons x rest => exact ⟨rest, rfl⟩
        · exact ⟨xs, rfl⟩

/-- At the first return, the label of the original rise is the top of the stack
immediately before the pop. After that pop, the entire original stack is restored. -/
theorem first_return {h : ℕ → ℤ} (hz : h 0 = 0) (hn : ∀ t, 0 ≤ h t)
    (hs : UnitSteps h) {j t : ℕ} (jt : j < t)
    (above : ∀ k, j < k → k ≤ t → h j < h k) (back : h (t+1) = h j) :
    stack h t = (j+1) :: stack h j ∧ stack h (t+1) = stack h j := by
  obtain ⟨xs, hx⟩ := active hz hn hs jt above
  have here := above t jt (by omega)
  have step := (hs t).1
  have before := length_eq hz hn hs t
  have start := length_eq hz hn hs j
  rw [hx] at before
  simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one] at before
  have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
  subst xs
  simp only [List.nil_append] at hx
  exact ⟨hx, by simp [stack, hx, back, not_lt_of_ge (le_of_lt here), here]⟩

theorem time_bound {h : ℕ → ℤ} {t x : ℕ} (hx : x ∈ stack h t) : x ≤ t := by
  induction t with
  | zero => simp [stack] at hx
  | succ t ih =>
    rw [stack] at hx
    split at hx
    · rcases List.mem_cons.mp hx with eq | old
      · omega
      · exact (ih old).trans (by omega)
    · split at hx
      · have old : x ∈ stack h t := by
          cases hv : stack h t with
          | nil => simp [hv] at hx
          | cons y ys => rw [hv] at hx; exact hv ▸ List.mem_cons_of_mem y hx
        exact (ih old).trans (by omega)
      · exact (ih hx).trans (by omega)

private theorem prior_mem {h : ℕ → ℤ} {j t : ℕ} (lt : j < t+1)
    (hm : j ∈ stack h (t+1)) : j ∈ stack h t := by
  rw [stack] at hm
  split at hm
  · rcases List.mem_cons.mp hm with eq | old
    · omega
    · exact old
  · split at hm
    · cases hv : stack h t with
      | nil => simp [hv] at hm
      | cons y ys => rw [hv] at hm; exact List.mem_cons_of_mem y hm
    · exact hm

theorem mem_iff {h : ℕ → ℤ} (hz : h 0 = 0) (hn : ∀ t, 0 ≤ h t)
    (hs : UnitSteps h) {j t : ℕ} (hj : 0 < j) (jt : j ≤ t) (push : h (j-1) < h j) :
    j ∈ stack h t ↔ ∀ k, j ≤ k → k ≤ t → h (j-1) < h k := by
  constructor
  · intro hm
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases eq : j = t+1
      · subst j
        intro k lo hi
        simpa [show k = t+1 by omega] using push
      · have jt' : j ≤ t := by omega
        have earlier := ih jt' (prior_mem (by omega) hm)
        intro k lo hi
        by_cases kt : k ≤ t
        · exact earlier k lo kt
        · have ke : k = t+1 := by omega
          subst k
          by_contra! low
          have high := earlier t jt' le_rfl
          have step := (hs t).1
          have eqh : h (t+1) = h (j-1) := by omega
          have ret := first_return hz hn hs (j:=j-1) (t:=t) (by omega)
            (fun l jl tl => earlier l (by omega) tl) eqh
          rw [ret.2] at hm
          have := time_bound hm
          omega
  · intro high
    obtain ⟨xs, eq⟩ := active hz hn hs (j:=j-1) (t:=t) (by omega)
      (fun l jl tl => high l (by omega) tl)
    rw [eq, show j-1+1=j by omega]
    simp

end StairStack
namespace OMA.S_oeis_a351824

theorem unit (n : ℕ) : StairStack.UnitSteps (depth n) := by
  intro t
  rw [depth_next]
  simp only [increment,eps,Nat.add_sub_cancel]
  split_ifs <;> first | rfl | omega

theorem open_eq (n t : ℕ) : openLabels n t=StairStack.stack (depth n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [openLabels,StairStack.stack,←ih,depth_next]
    simp only [increment,Nat.add_sub_cancel,eps]
    split_ifs <;> first | rfl | omega

theorem member {n j t : ℕ} (hj : 1 ≤ j) (ht : j ≤ t) (ho : j%2=1) (a : retained n j) :
    j∈openLabels n t ↔ ∀ k, j ≤ k → k ≤ t → depth n (j-1)< depth n k := by
  rw [open_eq]
  exact StairStack.mem_iff (by simp [depth]) (depthNN n) (unit n) hj ht
    (by rw [oddDepth hj ho a]; omega)

theorem member_iff_before {n j t : ℕ} (hj : 1 ≤ j) (ht : j ≤ t) (tn : t ≤ n)
    (ho : j%2=1) (a : retained n j) :
    j∈openLabels n t ↔ t< stop n j := by
  rw [member hj ht ho a]
  constructor
  · intro ok
    by_contra! small
    obtain ⟨lo,_,hd|hd⟩ := stopSpec (ht.trans tn)
    · omega
    · have bad := ok _ lo.le small; omega
  · intro bound k jk kt
    rcases eq_or_lt_of_le jk with rfl|h
    · rw [oddDepth hj ho a];omega
    · exact beforeStop h (by omega)

theorem partner_eq {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (a : retained n j) :
    partner n j=stop n j := by
  have jn : j ≤ n := le_trans (tri_ge _) a.1
  obtain ⟨lo,hi,drop⟩ := stopSpec jn
  let S : Set ℕ := {e : ℕ | j<e ∧ (e=n+1 ∨ j∉openLabels n e)}
  have ends : stop n j∈S := by
    refine ⟨lo,?_⟩
    rcases eq_or_lt_of_le hi with e|r
    · exact Or.inl e
    · exact Or.inr (by rw [member_iff_before hj lo.le (by omega) ho a]; omega)
  have pe : partner n j∈S := Nat.sInf_mem (⟨_,ends⟩ : S.Nonempty)
  have upper : partner n j ≤ stop n j := Nat.sInf_le ends
  by_contra! e
  rcases pe.2 with h|h
  · omega
  · have bad := (member_iff_before hj pe.1.le (by omega) ho a).2 (by omega)
    exact h bad

theorem zig_eq {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (a : retained n j) :
    zigCells n j=runCells n j := by
  have jn : j ≤ n := le_trans (tri_ge _) a.1
  rw [run_eq hj ho a]
  ext q
  rw [zigCells,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨qj,_,alive⟩
    have reached := (in_cut hj jn).2 qj
    have endgt := (member_iff_before hj reached (cut_le n q) ho a).1 alive
    refine ⟨?_,qj⟩
    by_contra! bad
    obtain ⟨se,sb,_⟩ := stopSpec jn
    by_cases en : stop n j ≤ n
    · have wrong := (in_cut (by omega : 1 ≤ stop n j) en).2 bad; omega
    · have e : stop n j=n+1 := by omega
      rw [e,side_tail (le_refl n)] at bad; omega
  · rintro ⟨eq,qj⟩
    have dj := (in_cut hj jn).2 qj
    refine ⟨qj,a,(member_iff_before hj dj (cut_le n q) ho a).2 ?_⟩
    by_contra! e
    have se := (stopSpec jn).1
    have cn := cut_le n q
    have bad := (in_cut (q:=q) (n:=n) (j:=stop n j) (by omega) (by omega)).1 e
    omega

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

theorem part_spec {n j : ℕ} (hj : 1 ≤ j) :
    (partitions n j).card=if retained n j then 1 else 0 := by
  by_cases h : retained n j
  · obtain ⟨ht,u,hu⟩ := h
    change n-tri j=j*u at hu
    have le : u ≤ n := by
      have b : u ≤ j*u := Nat.le_mul_of_pos_left _ hj
      omega
    have eq : partitions n j={u} := by
      ext v
      simp only [partitions,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      constructor
      · rintro ⟨_,hv⟩
        apply Nat.eq_of_mul_eq_mul_left hj
        omega
      · rintro rfl
        exact ⟨by omega,by change tri j  ≤  n at ht;omega⟩
    rw [eq,if_pos (show retained n j from ⟨ht,u,hu⟩),Finset.card_singleton]
  · rw [if_neg h,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.2
    intro u hu
    obtain ⟨_,eq⟩ := Finset.mem_filter.1 hu
    exact h ⟨by change tri j ≤ n;omega,⟨u,by change n-tri j=j*u;omega⟩⟩

theorem octant_eq {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (ht : tri j ≤ n) :
    octant n j=(partitions n j).card := by
  rw [part_spec hj,octant,cutOuterWidth hj ht,cutInnerWidth hj ht,Nat.card_Ioc]
  have nn := depthNN n (j-1)
  have eq := depth_next n (j-1)
  rw [Nat.sub_add_cancel hj] at eq
  by_cases a : retained n j
  · rw [if_pos a,oddDepth hj ho a]; omega
  · rw [if_neg a]
    simp only [increment,if_neg a,add_zero] at eq
    rw [eq,Nat.sub_self]

theorem label_sizes {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (ht : tri j ≤ n) :
    srs n j=numerical n j := by
  by_cases a : retained n j
  · have jn : j ≤ n := le_trans (tri_ge _) ht
    obtain ⟨lo,hi,_⟩ := stopSpec jn
    have lower := side_strict hj ht
    have le := side_compare (n:=n) (j:=j+1) (k:=stop n j) (by omega) (by omega)
    have lt : side n (stop n j)< side n j := by omega
    have ne : Finset.Ico (side n (stop n j)) (side n j) ≠ ∅ :=
      (Finset.nonempty_Ico.2 lt).ne_empty
    rw [srs,run_eq hj ho a,numerical,if_neg (not_not_intro a),partner_eq hj ho a,reflected,if_neg ne]
    by_cases real : stop n j ≤ n
    · obtain ⟨sa,_⟩ := stopDrops hj jn ho a real
      have sp := side_strict (n:=n) (by omega : 1 ≤ stop n j) sa.1
      have z : 0∉Finset.Ico (side n (stop n j)) (side n j) := by
        rw [Finset.mem_Ico]; omega
      rw [if_neg z,if_pos real,Nat.card_Ico,stairs,stairs,if_pos a,if_pos sa]
      congr 1 <;> congr 1 <;> omega
    · have st : stop n j=n+1 := by omega
      rw [if_neg real,st,side_tail (le_refl n)]
      have z : 0∈Finset.Ico 0 (side n j) := Finset.mem_Ico.2 ⟨by omega,by omega⟩
      rw [if_pos z,Nat.card_Ico,Nat.sub_zero,stairs,if_pos a]
  · simp [srs,deadRun hj ht a,reflected,numerical,a]

theorem supports {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (ht : tri j ≤ n) :
    ((partitions n j).card=1 ↔ 0< zigArea n j) ∧
    ((partitions n j).card=1 ↔ 0<(srs n j).sum) ∧
    ((partitions n j).card=1 ↔ 0<(srs n j).card) := by
  rw [part_spec hj]
  by_cases a : retained n j
  · have jn : j ≤ n := le_trans (tri_ge _) ht
    obtain ⟨lo,_,_⟩ := stopSpec jn
    have l := side_strict hj ht
    have b := side_compare (n:=n) (j:=j+1) (k:=stop n j) (by omega) (by omega)
    have lt : side n (stop n j)< side n j := by omega
    have nz : (runCells n j).Nonempty := (run_eq hj ho a) ▸ (Finset.nonempty_Ico.2 lt)
    have hc : 0<(runCells n j).card := Finset.card_pos.2 nz
    have area : 0< zigArea n j := by
      rw [zigArea,zig_eq hj ho a]
      obtain ⟨q,hq⟩ := nz
      have ih (v : ℕ) : 0<(if v=0 then 1 else 2)*(1+j*(side n j-1-v)) := by split <;> omega
      exact lt_of_lt_of_le (ih q) (Finset.single_le_sum (f:=fun v : ℕ => (if v=0 then 1 else 2)*(1+j*(side n j-1-v))) (fun i _ => Nat.zero_le _) hq)
    rw [if_pos a]
    simp only [srs,reflected,if_neg nz.ne_empty]
    split <;> simp [area] <;> omega
  · have ze : zigCells n j=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro q h; exact a (Finset.mem_filter.1 h).2.1
    simp [a,zigArea,ze,srs,deadRun hj ht a,reflected]

end OMA.S_oeis_a351824
namespace OMA.S_oeis_a351824

theorem side_one (n : ℕ) (hn : 1 ≤ n) : side n 1=n := by
  change (if 1 ≤ n then 1+(n-1)/1 else 0)=n
  rw [if_pos hn,Nat.div_one];omega

theorem label_birth {n j : ℕ} (h : j∈labels n) : side n j∈births n := by
  obtain ⟨hj,ho,a⟩ := Finset.mem_filter.1 h
  obtain ⟨jp,jn⟩ := Finset.mem_Icc.1 hj
  have upper := side_compare (n:=n) (j:=1) (by decide) jp
  rw [side_one n (by omega)] at upper
  have strict := side_strict jp a.1
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega,upper⟩,?_⟩
  rw [cutOuterWidth jp a.1,cutInnerWidth jp a.1,oddDepth jp ho a]; omega

theorem birth_label {n b : ℕ} (hn : 1 ≤ n) (h : b∈births n) :
    ∃ j∈labels n, side n j=b := by
  obtain ⟨hb,up⟩ := Finset.mem_filter.1 h
  obtain ⟨bp,bn⟩ := Finset.mem_Icc.1 hb
  let j := cut n (b-1)
  have jn : j ≤ n := cut_le _ _
  have nb : cut n b ≠ j := by
    intro eq
    rw [width_cut _ _ hn,width_cut _ _ hn,eq] at up
    exact lt_irrefl _ up
  have less : cut n b< j := by
    by_contra! bad
    have epos : 1 ≤ cut n b := by omega
    have a := (in_cut (n:=n) (q:=b) epos (cut_le _ _)).1 le_rfl
    have e := (in_cut (n:=n) (q:=b-1) epos (cut_le _ _)).2 (by omega)
    change cut n b ≤ j at e;omega
  have jp : 1 ≤ j := by omega
  have eq : side n j=b := by
    have low := (in_cut (q:=b-1) jp jn).1 (le_refl j)
    by_contra! ne
    have hi := (in_cut (q:=b) jp jn).2 (by omega)
    omega
  have ht : tri j ≤ n := by
    by_contra! bad
    have zero : side n j=0 := if_neg (not_le.2 bad)
    omega
  rw [←eq,cutOuterWidth jp ht,cutInnerWidth jp ht] at up
  have ed := depth_next n (j-1)
  rw [Nat.sub_add_cancel jp] at ed
  by_cases a : retained n j
  · have o : j%2=1 := by
      simp only [increment,if_pos a,eps] at ed
      split at ed <;> omega
    exact ⟨j,Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨jp,jn⟩,o,a⟩,eq⟩
  · simp only [increment,if_neg a,add_zero] at ed; omega

theorem all_sizes (n : ℕ) (hn : 1 ≤ n) : sigmaParts n=∑ j∈labels n,numerical n j := by
  symm
  unfold sigmaParts
  apply Finset.sum_bij (fun j _ => side n j)
  · exact fun j h => label_birth h
  · intro j hj k hk eq
    obtain ⟨bj,_,aj⟩ := Finset.mem_filter.1 hj
    obtain ⟨bk,_,ak⟩ := Finset.mem_filter.1 hk
    have jj := (Finset.mem_Icc.1 bj).1
    have kk := (Finset.mem_Icc.1 bk).1
    have x := cut_outer jj aj.1; have y := cut_outer kk ak.1
    rw [eq] at x; omega
  · intro b hb
    obtain ⟨j,hj,e⟩ := birth_label hn hb
    exact ⟨j,hj,e⟩
  · intro j hj
    obtain ⟨bj,oj,aj⟩ := Finset.mem_filter.1 hj
    have jp := (Finset.mem_Icc.1 bj).1
    have high := cutInnerWidth jp aj.1
    have low := cutOuterWidth jp aj.1
    have rise := oddDepth jp oj aj
    have nn := depthNN n (j-1)
    have e : (width n (side n j-1)).toNat=(width n (side n j)).toNat+1 := by omega
    rw [e,Nat.Ioc_succ_singleton,Finset.sum_singleton,←label_sizes jp oj aj.1]
    unfold srs
    congr 1
    ext q
    simp only [runCells,Finset.mem_filter]
    constructor
    · rintro ⟨hq,h⟩
      exact ⟨hq,fun z hz => by have ee := h z hz; omega⟩
    · rintro ⟨hq,h⟩
      exact ⟨hq,fun z hz => by have ee := h z hz; omega⟩

end OMA.S_oeis_a351824

open OMA.S_oeis_a351824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351824.main := by
  intro n hn
  refine ⟨all_sizes n hn,?_⟩
  intro k hk
  dsimp only
  let j := 2*k-1
  have hj : 1≤j := by dsimp [j];omega
  have ho : j%2=1 := by dsimp [j];omega
  intro ht
  obtain ⟨h₁,h₂,h₃⟩ := supports hj ho ht
  refine ⟨octant_eq hj ho ht,h₁,h₂,h₃,label_sizes hj ho ht,?_⟩
  by_cases act : retained n j
  · exact zig_eq hj ho act
  · rw [deadRun hj ht act]
    apply Finset.eq_empty_iff_forall_notMem.2
    intro x hx
    exact act (Finset.mem_filter.1 hx).2.1
