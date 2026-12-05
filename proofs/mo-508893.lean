import OMAStatements.S_mo_508893
open OMA.S_mo_508893 Finset

namespace WalkBound

def tent (n i : ℕ) : ℝ := min (i : ℝ) (2*(n : ℝ)-i)

lemma center (n i : ℕ) : T n n i = n * tent n i := by
  rcases le_total (i : ℝ) n with hi | hi
  · rw [T,tent,min_eq_right hi,max_eq_left hi,min_eq_left (by linarith)]
    ring
  · rw [T,tent,min_eq_left hi,max_eq_right hi,min_eq_right (by linarith)]
    
lemma outer {n q i : ℕ} (hq : q ≤ n) :
    T n i q + T n i (2*n-q) = 2*(n : ℝ)*min (tent n i) (q : ℝ) := by
  have hnq : q ≤ 2*n := by omega
  have hh : (q : ℝ) ≤ n := by exact_mod_cast hq
  unfold T tent
  push_cast [Nat.cast_sub hnq]
  rcases le_total (i : ℝ) q with hi | hi
  · have hil : (i : ℝ) ≤ 2*n-q := by linarith
    rw [min_eq_left hi,max_eq_right hi,min_eq_left hil,max_eq_right hil,
      min_eq_left (by linarith : (i : ℝ) ≤ 2*n-i),min_eq_left hi]
    ring
  · rcases le_total (i : ℝ) (2*n-q) with hj | hj
    · have hx : (q : ℝ) ≤ min (i : ℝ) (2*n-i) := le_min hi (by linarith)
      rw [min_eq_right hi,max_eq_left hi,min_eq_left hj,max_eq_right hj,min_eq_right hx]
      ring
    · rw [min_eq_right hi,max_eq_left hi,min_eq_right hj,max_eq_left hj,
        min_eq_right (by linarith : 2*(n:ℝ)-i ≤ i),min_eq_left (by linarith)]
      ring

lemma lipschitz (up : Finset ℕ) (i j : ℕ) :
    |height up i - height up j| ≤ |(i : ℝ) - j| := by
  have step (k : ℕ) : |height up (k+1) - height up k| ≤ 1 := by
    simp only [height,range_add_one,Nat.cast_add,Nat.cast_one]
    by_cases h : k ∈ up
    · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp)]
      push_cast
      rw [abs_le]; constructor <;> linarith
    · rw [inter_insert_of_notMem h,abs_le]; constructor <;> linarith
  have ordered (a b : ℕ) (hab : a ≤ b) :
      |height up b - height up a| ≤ (b : ℝ) - a := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      have hh := abs_sub_le (height up (b+1)) (height up b) (height up a)
      push_cast
      linarith [step b]
  rcases le_total i j with h | h
  · rw [abs_sub_comm (height up i) (height up j),abs_of_nonpos (show (i : ℝ)-j ≤ 0 from sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    simpa [neg_sub] using ordered i j h
  · rw [abs_of_nonneg (show 0 ≤ (i : ℝ)-j from sub_nonneg.mpr (by exact_mod_cast h))]
    exact ordered j i h

def mass (a : ℕ) (c : ℝ) (j : ℕ) : ℝ := if j = a then c else 0

lemma mass_sum {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) (c : ℝ) :
    ∑ j ∈ s, mass a c j = c := by simp [mass,ha]

lemma mass_weight {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) (c : ℝ) (w : ℕ → ℝ) :
    ∑ j ∈ s, w j * mass a c j = w a*c := by simp [mass,mul_ite,ha]

lemma phi_le {n : ℕ} {h u : ℕ → ℝ} (h₀ : ∀ j ∈ Ico 1 (2*n), 0 ≤ u j)
    (h₁ : ∀ i ∈ Ico 1 (2*n), T n n i ≤ ∑ j ∈ Ico 1 (2*n), C n h i j * u j) :
    phi n h ≤ ∑ j ∈ Ico 1 (2*n), u j := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨v,hv,_,rfl⟩
    exact sum_nonneg hv
  · exact ⟨u,h₀,h₁,rfl⟩

lemma center_only {n : ℕ} (hn : 0 < n) {h : ℕ → ℝ}
    (hh : ∀ i ∈ Ico 1 (2*n), 0 ≤ h i*h n) : phi n h < 3 := by
  have hm : n ∈ Ico 1 (2*n) := mem_Ico.mpr (by omega)
  apply lt_of_le_of_lt (phi_le (u := mass n 2) (by intros; simp [mass]; split <;> norm_num) ?_)
  · rw [mass_sum hm]; norm_num
  · intro i hi
    rw [mass_weight hm]
    have he : T n i n = T n n i := by simp [T,min_comm,max_comm]
    unfold C
    rw [he]
    linarith [hh i hi]

lemma oriented {n q : ℕ} (hn : 0 < n) (hq : q ≤ n) (h : ℕ → ℝ)
    (hzero : h 0 = 0) (hend : h (2*n) = 0)
    (hlip : ∀ i j : ℕ, |h i - h j| ≤ |(i : ℝ) - j|)
    (hmid : h n = 2*(q : ℝ)-n) (hneg : h n ≤ 0) :
    phi n h < 3 := by
  by_cases hp : ∃ k ∈ Ico 1 (2*n), 0 < h k
  swap
  · apply center_only hn
    intro i hi
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt (fun hh => hp ⟨i,hi,hh⟩)) hneg
  by_cases hz : h n = 0
  · exact center_only hn (by simp [hz])
  have hstrict : h n < 0 := lt_of_le_of_ne hneg hz
  have hnq : q ≤ 2*n := by omega
  have hcast : ((2*n-q : ℕ) : ℝ) = 2*(n : ℝ)-q := by push_cast [Nat.cast_sub hnq]; rfl
  have htent (i : ℕ) (hi : i ≤ 2*n) :
      -tent n i ≤ h i ∧ h i ≤ tent n i ∧ h i ≤ 2*(q : ℝ)-tent n i := by
    have hi' : (i : ℝ) ≤ 2*n := by exact_mod_cast hi
    have h1 := hlip i 0
    have h2 := hlip i (2*n)
    have h3 := hlip i n
    simp only [hzero,Nat.cast_zero,sub_zero,abs_of_nonneg (show (0 : ℝ) ≤ i by positivity),abs_le] at h1
    simp only [hend,sub_zero,Nat.cast_mul,Nat.cast_ofNat,abs_of_nonpos (show (i:ℝ)-2*n≤0 by linarith),abs_le] at h2
    rw [hmid,abs_le] at h3
    rcases le_total (i : ℝ) n with H | H
    · rw [tent,min_eq_left (by linarith)]
      rw [abs_of_nonpos (sub_nonpos.mpr H)] at h3
      exact ⟨by linarith,by linarith,by linarith⟩
    · rw [tent,min_eq_right (by linarith)]
      rw [abs_of_nonneg (sub_nonneg.mpr H)] at h3
      exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨k,hk,hpos⟩ := hp
  have hk' := (mem_Ico.mp hk).2.le
  obtain ⟨_,hkt,hkt'⟩ := htent k hk'
  have hkq : 0 < q := by
    by_contra! hf
    have := Nat.eq_zero_of_le_zero hf
    simp [this] at hkt'
    linarith
  have hm : n ∈ Ico 1 (2*n) := mem_Ico.mpr (by omega)
  have hqmem : q ∈ Ico 1 (2*n) := mem_Ico.mpr (by omega)
  have hrmem : 2*n-q ∈ Ico 1 (2*n) := mem_Ico.mpr (by omega)
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hq
  have htq : tent n q = q := min_eq_left (by linarith)
  have htr : tent n (2*n-q) = q := by
    rw [tent,hcast,min_eq_right (by linarith)]
    ring
  have hleft := (htent q hnq).1
  have hright := (htent (2*n-q) (by omega)).1
  rw [htq] at hleft
  rw [htr] at hright
  have hs : -2*(q : ℝ) < h q+h (2*n-q) := by
    by_cases hkn : (k : ℝ) ≤ n
    · rw [show tent n k = k from min_eq_left (by linarith)] at hkt hkt'
      have hh := (abs_le.mp (hlip k q)).2
      rw [abs_sub_comm] at hh
      rcases le_total (q : ℝ) k with H | H
      · rw [abs_of_nonpos (by linarith)] at hh; linarith
      · rw [abs_of_nonneg (by linarith)] at hh; linarith
    · rw [show tent n k = 2*(n : ℝ)-k from min_eq_right (by linarith)] at hkt hkt'
      have hh := (abs_le.mp (hlip k (2*n-q))).2
      rw [hcast] at hh
      rcases le_total (k : ℝ) (2*(n : ℝ)-q) with H | H
      · rw [abs_of_nonpos (by linarith)] at hh; linarith
      · rw [abs_of_nonneg (by linarith)] at hh; linarith
  let A := -h n
  let B := (n : ℝ)+h q+h (2*n-q)
  have hA : 0 < A := neg_pos.mpr hstrict
  have hAB : A < B := by dsimp [A,B]; linarith
  have hden : 0 < A+B := by linarith
  let b := 2*A/(A+B)
  let c := 2*B/(A+B)
  have hb : 0 < b := div_pos (by positivity) hden
  have hc : 0 < c := div_pos (by linarith) hden
  have hbl : b < 1 := (div_lt_one hden).mpr (by linarith)
  have hsum : b+c = 2 := by dsimp [b,c]; field_simp
  have hcancel : b*(h q+h (2*n-q)) + c*h n = -b*n := by
    have hbB : b*B = c*A := by dsimp [b,c]; ring
    dsimp [A,B] at hbB
    linarith only [hbB]
  let u := fun j => mass q b j + mass (2*n-q) b j + mass n c j
  have hn_u (a : ℕ) (d : ℝ) (hd : 0 ≤ d) (j : ℕ) : 0 ≤ mass a d j := by
    unfold mass; split <;> positivity
  apply lt_of_le_of_lt (phi_le (u := u) (fun j _ =>
    add_nonneg (add_nonneg (hn_u _ _ hb.le _) (hn_u _ _ hb.le _)) (hn_u _ _ hc.le _)) ?_)
  · simp only [u,sum_add_distrib,mass_sum hqmem,mass_sum hrmem,mass_sum hm]
    linarith
  · intro i hi
    have hti := htent i (mem_Ico.mp hi).2.le
    have hshape : h i ≤ 2*min (tent n i) (q : ℝ) - tent n i := by
      rcases le_total (tent n i) (q : ℝ) with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; exact hti.2.2
    simp only [u,mul_add,sum_add_distrib,mass_weight hqmem,mass_weight hrmem,mass_weight hm]
    have hT := outer (i := i) hq
    have hmT : T n i n = n*tent n i := by simpa [T,min_comm,max_comm] using center n i
    rw [center]
    unfold C
    rw [hmT]
    nlinarith only [mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg n)) (sub_nonneg.mpr hshape),
      congrArg (fun z : ℝ => z*b) hT,congrArg (fun z : ℝ => z*h i) hcancel,
      congrArg (fun z : ℝ => z*(n*tent n i)) hsum]

end WalkBound

open WalkBound in
theorem OMA.solution : type_of% @OMA.S_mo_508893.main := by
  intro n hn up hu hcard
  let q := (up ∩ range n).card
  have hq : q ≤ n := (card_le_card inter_subset_right).trans_eq (card_range n)
  have h0 : height up 0 = 0 := by simp [height]
  have hend : height up (2*n) = 0 := by simp [height,inter_eq_left.mpr hu,hcard]
  have hm : height up n = 2*(q : ℝ)-n := rfl
  by_cases H : height up n ≤ 0
  · exact oriented hn hq _ h0 hend (lipschitz up) hm H
  · have hnq : ((n-q : ℕ) : ℝ) = (n : ℝ)-q := Nat.cast_sub hq
    have h := oriented (q := n-q) hn (by omega) (fun i => -height up i)
      (by simp [h0]) (by simp [hend]) (by intro i j; rw [show -height up i - -height up j = -(height up i-height up j) by ring,abs_neg]; exact lipschitz up i j)
      (by rw [hnq,hm]; ring) (by simpa using (le_of_not_ge H))
    simpa [phi,C] using h
