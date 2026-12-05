import OMAReductions.R_mse_4815847_R1_H2_R2

-- Credit: @YOHSUKE-TAKAHASHI

namespace OMA.R_mse_4815847_R1_H2_R2_H2_R1
open Finset OMA.S_mse_4815847

def H1 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 1 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (2*a < 3*b) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H2 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 1 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (5*b < 3*a ∧ a < 2*b) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H3 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 1 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (2*b < a ∧ a < 3*b) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H4 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 1 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (3*b < a) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

open Finset

/- Bracket the mass at a common pivot and compare the endpoint directions. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem excluded (N : ℕ) (hn : 301 ≤ N) (hp : N%2=1) (a b d : ℤ)
    (hb : 0 < b) (hslope : (3*b ≤ 2*a ∧ 3*a ≤ 5*b) ∨ (a = 2*b) ∨ (a = 3*b)) :
    (∑ p ∈ (entries N).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
  -- Row weights and the central weight, used for normalization across sizes.
  let B (r k : ℕ) : ℚ := r.choose k
  let M (r : ℕ) := B r (r/2)
  have mpos (r : ℕ) : 0 < M r := by
    unfold M B
    exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)
  have bnonneg (r k : ℕ) : 0 ≤ B r k := by unfold B; positivity
  have bmax (r k : ℕ) : B r k ≤ M r := by unfold M B; exact_mod_cast Nat.choose_le_middle k r

  have boost (r k : ℕ) (hk : k ≤ r) :
      B (r+2) (k+1) * ((k:ℚ)+1) * ((r:ℚ)-k+1) =
      B r k * ((r:ℚ)+1) * ((r:ℚ)+2) := by
    have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq r k)
    have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
    push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at h g
    push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at g
    unfold B
    linear_combination ((r:ℚ)+2)*(-h) - ((k:ℚ)+1)*g

  have denom_max (r k : ℕ) (hk : k ≤ r) :
      ((k:ℚ)+1)*((r:ℚ)-k+1) ≤ (((r/2:ℕ):ℚ)+1)*((r:ℚ)-(r/2:ℕ)+1) := by
    let m := r / 2
    change _ ≤ ((m:ℚ)+1)*((r:ℚ)-m+1)
    have par : r = m+m ∨ r=m+m+1 := by dsimp [m]; omega
    rcases par with h|h
    · have hr : (r:ℚ)=m+m := by exact_mod_cast h
      rw [hr]; nlinarith only [sq_nonneg ((k:ℚ)-m)]
    · have hr : (r:ℚ)=m+m+1 := by exact_mod_cast h
      rw [hr]
      rcases le_or_gt k m with a|a
      · have a' : (k:ℚ) ≤ m := by exact_mod_cast a
        nlinarith only [mul_nonneg (show 0 ≤ (m:ℚ)-k by linarith) (show 0 ≤ (m:ℚ)-k+1 by linarith)]
      · have a' : (m:ℚ)+1 ≤ k := by exact_mod_cast a
        nlinarith only [mul_nonneg (show 0 ≤ (k:ℚ)-m by linarith) (show 0 ≤ (k:ℚ)-m-1 by linarith)]

  have relative_step (r k : ℕ) (hk : k ≤ r) :
      B r k / M r ≤ B (r+2) (k+1) / M (r+2) := by
    let m := r/2
    let c : ℚ := ((r:ℚ)+1)*((r:ℚ)+2)
    let den (j : ℕ) : ℚ := ((j:ℚ)+1)*((r:ℚ)-j+1)
    have fac (j : ℕ) (hj : j ≤ r) : B (r+2) (j+1) * den j = B r j * c := by
      simpa [den,c,mul_assoc] using boost r j hj
    have hm : (r+2)/2=m+1 := by dsimp [m]; omega
    have he : 0 < c := by dsimp [c]; positivity
    apply (div_le_div_iff₀ (mpos r) (mpos (r+2))).mpr
    change B r k * B (r+2) ((r+2)/2) ≤ B (r+2) (k+1) * B r m
    rw [hm, ← mul_le_mul_iff_left₀ he]
    calc
      _ = B (r+2) (k+1)*B (r+2) (m+1)*den k := by linear_combination -B (r+2) (m+1) * (fac k hk)
      _ ≤ B (r+2) (k+1)*B (r+2) (m+1)*den m :=
        mul_le_mul_of_nonneg_left (denom_max r k hk) (mul_nonneg (bnonneg _ _) (bnonneg _ _))
      _ = _ := by rw [mul_assoc, fac m (Nat.div_le_self _ _)]; ring

  have relative (r k x : ℕ) (hk : k ≤ r) :
      B r k / M r ≤ B (2*x+r) (x+k) / M (2*x+r) := by
    induction x with
    | zero => simp
    | succ x ih =>
      convert ih.trans (relative_step (2*x+r) (x+k) (by omega)) using 2 <;> congr 1 <;> omega

  have mid_even (m : ℕ) : M (2*m+1) * ((m:ℚ)+1) = M (2*m) * (2*m+1) := by
    simp only [M, B, show (2*m+1)/2=m by omega, show (2*m)/2=m by omega]
    have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (2*m) m)
    push_cast [Nat.cast_sub (by omega : m ≤ 2*m+1)] at g
    linarith

  have mid_odd (m : ℕ) : M (2*m+2) = 2*M (2*m+1) := by
    simp only [M, B, show (2*m+2)/2=m+1 by omega, show (2*m+1)/2=m by omega]
    rw [Nat.choose_succ_succ]
    have e : (2*m+1).choose (m+1) = (2*m+1).choose m := by
      simpa [show 2*m+1-m=m+1 by omega] using Nat.choose_symm (by omega : m ≤ 2*m+1)
    rw [e]; push_cast; ring

  have vertical (r : ℕ) : M (r+1) ≤ 2*M r ∧
      (1 ≤ r → 3*M r ≤ 2*M (r+1)) ∧ (200 ≤ r → 199*M r ≤ 100*M (r+1)) := by
    let m := r/2
    have par : r=2*m ∨ r=2*m+1 := by dsimp [m]; omega
    rcases par with h|h <;> rw [h]
    · have eq := mid_even m
      have mp := mpos (2*m)
      have fac : 0 < (m:ℚ)+1 := by positivity
      refine ⟨?_,?_,?_⟩
      · apply le_of_mul_le_mul_right _ fac; nlinarith only [eq,mp]
      · intro hh
        have hm : 1 ≤ (m:ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        apply le_of_mul_le_mul_right _ fac
        nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hm) mp.le]
      · intro hh
        have hm : 99 ≤ (m:ℚ) := by exact_mod_cast (show 99 ≤ m by omega)
        apply le_of_mul_le_mul_right _ fac
        nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hm) mp.le]
    · rw [show 2*m+1+1=2*m+2 by omega,mid_odd]
      have mp := mpos (2*m+1)
      exact ⟨le_rfl,fun _ => by linarith,fun _ => by linarith⟩

  have scaling (r j : ℕ) (hr : 200 ≤ r) :
      M (r+j) / 2^j ≤ M r ∧ M r ≤ (100/199:ℚ)^j * M (r+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h,_,g⟩ := vertical (r+j)
      specialize g (by omega)
      have e : r+(j+1)=r+j+1 := by omega
      rw [e,pow_succ,pow_succ]
      constructor
      · rw [div_le_iff₀ (by positivity)] at ih ⊢
        nlinarith only [ih.1,h]
      · apply ih.2.trans
        calc
          _ ≤ (100/199:ℚ)^j*((100/199:ℚ)*M (r+j+1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
          _ = _ := by ring

  -- Each tuple gives projection coefficients P, Q, pivot offset T, tail width w, and base size n.
  let Edge (P Q T w n : ℕ) : Prop :=
    (P,Q,T,w,n) = (3,1,4,2,301) ∨
    (P,Q,T,w,n) = (10,3,13,3,301) ∨
    (P,Q,T,w,n) = (4,1,5,3,301) ∨
    (P,Q,T,w,n) = (6,1,7,4,301)

  -- Reflect k to r−k. Only pairs on the same side contribute to the signed mass.
  let box (r : ℕ) := Ioo 0 r
  let lo (P Q r c : ℕ) := (box r).filter fun k => P*r+2*Q*k ≤ c ∧ P*r+2*Q*(r-k) ≤ c
  let hi (P Q r c : ℕ) := (box r).filter fun k => c < P*r+2*Q*k ∧ c < P*r+2*Q*(r-k)
  let W (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, B r k
  let D (P Q r c : ℕ) := W r (lo P Q r c) - W r (hi P Q r c)

  have signed_row (P Q r c : ℕ) : (∑ k ∈ box r, if P*r+2*Q*k ≤ c then B r k else -B r k) = D P Q r c := by
    let f (k : ℕ) : ℚ := if P*r+2*Q*k ≤ c then B r k else -B r k
    have reflected : (∑ k ∈ box r, f (r-k)) = ∑ k ∈ box r, f k := by
      apply sum_nbij' (fun k => r-k) (fun k => r-k)
      all_goals first | (intro k hk; simp only [box,mem_Ioo] at *; omega) | (intros; rfl)
    change (∑ k ∈ box r, f k) = _
    have both : (∑ k ∈ box r, f k) + (∑ k ∈ box r, f (r-k)) = 2*D P Q r c := by
      rw [← sum_add_distrib]; unfold D W lo hi
      simp only [sum_filter, mul_sub, mul_sum]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      have hkr : k ≤ r := by simp only [box,mem_Ioo] at hk; omega
      have hb : B r (r-k) = B r k := by unfold B; rw [Nat.choose_symm hkr]
      simp only [f,hb]
      split_ifs <;> first | omega | ring
    rw [reflected] at both
    linarith

  have earlier_pos {P Q T w n : ℕ} (he : Edge P Q T w n) (r j : ℕ) (hj : 10 ≤ j) : 0 ≤ D P Q r (((P+Q)*(r+j)-T)) := by
    have he : hi P Q r (((P+Q)*(r+j)-T)) = ∅ := by
      ext k; simp only [hi,box,mem_filter,mem_Ioo,notMem_empty,iff_false]
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    simp [D,W,he]; exact sum_nonneg fun k _ => bnonneg r k

  have earlier_upper {P Q T w n : ℕ} (he : Edge P Q T w n) (r j : ℕ) (hj : 10 ≤ j) :
      D P Q r (((P+Q)*(r+j)-T)-1) ≤ (2*w:ℚ)*(j:ℚ)*M r := by
    let s := lo P Q r (((P+Q)*(r+j)-T)-1)
    have upper : s ⊆ Ioc (r/2-w*j) (r/2+w*j) := by
      intro k hk
      simp only [s,lo,box,mem_filter,mem_Ioo,mem_Ioc] at *
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    have card : s.card ≤ 2*w*j := (card_le_card upper).trans (by rw [Nat.card_Ioc, Nat.mul_assoc]; omega)
    have h0 : 0 ≤ W r (hi P Q r (((P+Q)*(r+j)-T)-1)) := sum_nonneg fun i _ => bnonneg _ _
    change W r s - _ ≤ _
    have hw : W r s ≤ (s.card:ℚ)*M r := by
      calc
        _ ≤ ∑ _k ∈ s, M r := sum_le_sum (fun k _ => bmax r k)
        _ = _ := by simp
    have hcard : (s.card:ℚ) ≤ (2*w:ℚ)*(j:ℚ) := by exact_mod_cast card
    linarith only [h0,hw,mul_le_mul_of_nonneg_right hcard (mpos r).le]

  -- Geometric growth of the central coefficient bounds the sum of all earlier rows.
  have tail_upper {P Q T w n : ℕ} (he : Edge P Q T w n) (R j : ℕ) (hj : 10 ≤ j) :
      (∑ r ∈ range (R+1), D P Q r (((P+Q)*(R+j)-T)-1)) ≤ (6*w*(j:ℚ)+12*w)*M R := by
    induction R generalizing j with
    | zero =>
      simp [D,W,lo,hi,box,M,B]; positivity
    | succ R ih =>
      have e : R+1+j=R+(j+1) := by omega
      have h := ih (j+1) (by omega)
      have top := earlier_upper he (R+1) j hj
      rw [sum_range_succ]
      by_cases hr : R=0
      · subst R
        have em : Ioo 0 1 = (∅ : Finset ℕ) := by ext k; simp only [mem_Ioo,notMem_empty,iff_false]; omega
        simp [D,W,lo,hi,box,M,B,em]; positivity
      · rw [← e] at h
        push_cast at h
        obtain ⟨_,g,_⟩ := vertical R
        have hg := g (by omega)
        have fac := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2*w:ℚ)*(j:ℚ)+6*w by positivity)
        nlinarith only [h,top,fac]

  have shift_lo {P Q T w n : ℕ} (he : Edge P Q T w n) (r c x : ℕ) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      lo P Q (2*x+r) (2*(P+Q)*x+c) = (lo P Q r c).image (fun k => x+k) := by
    ext k; simp only [lo,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> refine ⟨k-x, ?_, by omega⟩ <;> omega
    · rintro ⟨i,hi,rfl⟩
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega

  have shift_hi {P Q T w n : ℕ} (he : Edge P Q T w n) (r c x : ℕ) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      hi P Q (2*x+r) (2*(P+Q)*x+c) = (hi P Q r c).image (fun k => x+k) := by
    ext k; simp only [hi,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> refine ⟨k-x, ?_, by omega⟩ <;> omega
    · rintro ⟨i,hi,rfl⟩
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega

  let fB (r k : ℕ) : ℚ := (r.factorial / (k.factorial*(r-k).factorial) : ℕ)
  let fM (r : ℕ) := fB r (r/2)
  let fW (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, fB r k
  let K (j : ℕ) : ℚ := (100/199:ℚ)^j

  have fast_eq (r k : ℕ) (hk : k ≤ r) : fB r k = B r k := by
    unfold fB B; rw [Nat.choose_eq_factorial_div_factorial hk]
  have fm_eq (r : ℕ) : fM r = M r := fast_eq _ _ (Nat.div_le_self r 2)

  let L (P Q r j c : ℕ) := fW r (lo P Q r c) / fM r / 2^j - ((hi P Q r c).card:ℚ)*K j
  let U (P Q r j c : ℕ) := ((lo P Q r c).card:ℚ)*K j - fW r (hi P Q r c) / fM r / 2^j

  have moved_sum (r j x : ℕ) (hr : 200 ≤ r) (s : Finset ℕ) (hs : s ⊆ box r) :
      (fW r s / fM r / 2^j)*M (2*x+r+j) ≤ W (2*x+r) (s.image (fun k => x+k)) ∧
       W (2*x+r) (s.image (fun k => x+k)) ≤ ((s.card:ℚ)*K j)*M (2*x+r+j) := by
    obtain ⟨small,large⟩ := scaling (2*x+r) j (by omega)
    change M (2*x+r) ≤ K j * M (2*x+r+j) at large
    unfold W fW
    rw [sum_image (by intro a ha b hb e; exact Nat.add_left_cancel e),fm_eq]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    constructor
    · apply sum_le_sum
      intro k hk
      have hkr : k ≤ r := by have := hs hk; simp only [box,mem_Ioo] at this; omega
      rw [fast_eq _ _ hkr]
      have rel := (div_le_div_iff₀ (mpos r) (mpos (2*x+r))).mp (relative r k x hkr)
      calc
        _ = (B r k * (M (2*x+r+j)/2^j)) / M r := by ring
        _ ≤ (B r k * M (2*x+r)) / M r := by
          apply div_le_div_of_nonneg_right _ (mpos r).le
          exact mul_le_mul_of_nonneg_left small (bnonneg _ _)
        _ ≤ _ := (div_le_iff₀ (mpos r)).mpr rel
    · calc
        _ ≤ ∑ _k ∈ s, (K j*M (2*x+r+j)) := sum_le_sum (fun k _ => (bmax _ _).trans large)
        _ = _ := by simp [mul_assoc]

  have local_bounds {P Q T w n : ℕ} (he : Edge P Q T w n) (r j c x : ℕ) (hr : 200 ≤ r) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      L P Q r j c * M (2*x+r+j) ≤ D P Q (2*x+r) (2*(P+Q)*x+c) ∧
      D P Q (2*x+r) (2*(P+Q)*x+c) ≤ U P Q r j c * M (2*x+r+j) := by
    have a := moved_sum r j x hr (lo P Q r c) (filter_subset _ _)
    have b := moved_sum r j x hr (hi P Q r c) (filter_subset _ _)
    unfold D L U
    rw [shift_lo he r c x hc hf,shift_hi he r c x hc hf]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

  -- Bound the mass after including the pivot and immediately before including it.
  let lower10 (P Q T n : ℕ) := ∑ j ∈ range 10, L P Q (n-j) j ((P+Q)*n-T)
  let upper10 (P Q T w n : ℕ) := (∑ j ∈ range 10, U P Q (n-j) j ((P+Q)*n-T-1)) + (72*w:ℚ)*K 10

  have checked_bounds {P Q T w n : ℕ} (he : Edge P Q T w n) :
      (0 : ℚ) < lower10 P Q T n ∧ upper10 P Q T w n < 0 := by
    dsimp only [lower10,upper10,L,U,fW,fM,fB,K,lo,hi,box]
    simp only [Edge, Prod.mk.injEq] at he
    rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> decide +kernel

  have split10 (f : ℕ → ℚ) (N : ℕ) (hn : 10 ≤ N) :
      ∑ r ∈ range (N+1), f r =
      (∑ r ∈ range (N-10+1), f r) + ∑ j ∈ range 10, f (N-j) := by
    rw [show N+1=(N-10+1)+10 by omega,sum_range_add]
    congr 1
    apply sum_nbij' (fun i => 9-i) (fun i => 9-i)
    all_goals first | (intro i hi; simp only [mem_range] at *; omega) |
      (intro i hi; simp only [mem_range] at hi; congr 1; omega)

  -- Transport the ten certified terminal rows in steps of two to an arbitrary size.
  have brackets {P Q T w n : ℕ} (he : Edge P Q T w n) (N : ℕ) (hN : n ≤ N) (hp : N%2=n%2) :
      0 < ∑ r ∈ range (N+1), D P Q r ((P+Q)*N-T) ∧
      (∑ r ∈ range (N+1), D P Q r ((P+Q)*N-T-1)) < 0 := by
    let x := (N-n)/2
    have size : N=2*x+n := by dsimp [x]; omega
    have hn : 301 ≤ n := by
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    obtain ⟨s,t⟩ := checked_bounds he
    have h0 := mul_pos s (mpos N)
    have h1 := mul_neg_of_neg_of_pos t (mpos N)
    unfold lower10 at h0; rw [sum_mul] at h0
    unfold upper10 at h1; rw [add_mul,sum_mul] at h1
    have near (j : ℕ) (hj : j ∈ range 10) (i : ℕ) (hi : i ≤ 1) :
        L P Q (n-j) j ((P+Q)*n-T-i)*M N ≤ D P Q (N-j) ((P+Q)*N-T-i) ∧
        D P Q (N-j) ((P+Q)*N-T-i) ≤ U P Q (n-j) j ((P+Q)*n-T-i)*M N := by
      simp only [mem_range] at hj
      have hnlo : P*(n-j) ≤ (P+Q)*n-T-i := by
        simp only [Edge, Prod.mk.injEq] at he
        rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
      have hnhi : (P+Q)*n-T-i < (P+2*Q)*(n-j) := by
        simp only [Edge, Prod.mk.injEq] at he
        rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
      have h := local_bounds he (n-j) j ((P+Q)*n-T-i) x (by omega) hnlo hnhi
      rwa [show 2*x+(n-j)+j=N by omega,show 2*x+(n-j)=N-j by omega,
        show 2*(P+Q)*x+((P+Q)*n-T-i)=(P+Q)*N-T-i by
          simp only [Edge, Prod.mk.injEq] at he
          rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega] at h
    have lower := sum_le_sum (s := range 10) (fun j hj => (near j hj 0 (by decide)).1)
    have upper := sum_le_sum (s := range 10) (fun j hj => (near j hj 1 (by decide)).2)
    simp only [Nat.sub_zero] at lower
    have tail₀ : 0 ≤ ∑ r ∈ range (N-10+1), D P Q r ((P+Q)*N-T) := by
      apply sum_nonneg
      intro r hr
      simp only [mem_range] at hr
      simpa only [show r+(N-r)=N by omega] using earlier_pos he r (N-r) (by omega)
    have tail₁ := tail_upper he (N-10) 10 (by decide)
    have sc := (scaling (N-10) 10 (by omega)).2
    rw [show N-10+10=N by omega] at tail₁ sc
    change M (N-10) ≤ K 10*M N at sc
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at tail₁
    rw [split10 (fun r => D P Q r ((P+Q)*N-T)) N (by omega),
        split10 (fun r => D P Q r ((P+Q)*N-T-1)) N (by omega)]
    constructor
    · linarith only [h0,lower,tail₀]
    · have scw := mul_le_mul_of_nonneg_left sc (show (0:ℚ) ≤ 72*w by positivity)
      nlinarith only [h1,upper,tail₁,scw]

  let score (P Q : ℕ) (p : ℕ × ℕ) : ℤ := (P:ℤ)*p.1+2*(Q:ℤ)*p.2
  let signed (P Q N : ℕ) (d : ℤ) : ℚ :=
    ∑ p ∈ entries N, if score P Q p ≤ d then B p.1 p.2 else -B p.1 p.2

  have signed_rows (P Q N c : ℕ) : signed P Q N c = ∑ r ∈ range (N+1), D P Q r c := by
    unfold signed entries
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro r hr
    rw [← signed_row]
    have boxeq : box r = (range (N+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r) := by
      ext k; simp only [box,mem_Ioo,mem_range,mem_filter] at *; omega
    rw [boxeq,sum_filter]
    apply sum_congr rfl
    intro k hk
    simp only [score]
    have cond : (P:ℤ)*r+2*(Q:ℤ)*k ≤ c ↔ P*r+2*Q*k ≤ c := by exact_mod_cast Iff.rfl
    simp only [cond]

  let unequal (N : ℕ) (a b d : ℤ) : Prop :=
      (∑ p ∈ (entries N).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
       ∑ p ∈ (entries N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

  have bracket_cut (N : ℕ) (a b d pivot : ℤ) {P Q R S : ℕ} {l u : ℤ}
      (hl : 0 < signed P Q N l) (hu : signed R S N (u-1) < 0)
      (closed : ∀ p ∈ entries N, score P Q p ≤ l → a*(p.1:ℤ)+b*p.2 ≤ pivot)
      (strict : ∀ p ∈ entries N, a*(p.1:ℤ)+b*p.2 < pivot → score R S p < u) :
      unequal N a b d := by
    intro balance
    let f (p : ℕ × ℕ) := a*(p.1:ℤ)+b*p.2
    have bal : (∑ p ∈ (entries N).filter (fun p => d < f p), B p.1 p.2) =
          ∑ p ∈ (entries N).filter (fun p => f p ≤ d), B p.1 p.2 := by
      unfold B; exact_mod_cast balance
    let s := ∑ p ∈ entries N, if f p ≤ d then B p.1 p.2 else -B p.1 p.2
    have hz : s = 0 := by
      have e : s =
          (∑ p ∈ (entries N).filter (fun p => f p ≤ d), B p.1 p.2) -
          (∑ p ∈ (entries N).filter (fun p => d < f p), B p.1 p.2) := by
        rw [sum_filter,sum_filter,←sum_sub_distrib]
        apply sum_congr rfl; intro p hp
        split_ifs <;> first | omega | ring
      rw [e,bal,sub_self]
    by_cases h : pivot ≤ d
    · have hle : signed P Q N l ≤ s := by
        apply sum_le_sum; intro p hp
        have imp : score P Q p ≤ l → f p ≤ d := fun g => (closed p hp g).trans h
        have hb := bnonneg p.1 p.2
        split_ifs <;> first | rfl | omega | linarith
      linarith
    · have hle : s ≤ signed R S N (u-1) := by
        apply sum_le_sum; intro p hp
        have imp (g : f p ≤ d) : score R S p ≤ u-1 := by
          have := strict p hp (lt_of_le_of_lt g (by omega)); omega
        have hb := bnonneg p.1 p.2
        split_ifs <;> first | rfl | omega | linarith
      linarith

  /- Monotonicity of a cut through a pivot, in rows at or below its index. -/
  have lower_at (P Q a b x y : ℤ) (hb : 0 < b) (hq : 0 < Q)
      (slope : P*b ≤ Q*a) (hx : 0 ≤ x ∨ P*b = Q*a) (h : Q*y ≤ P*x) : b*y ≤ a*x := by
    have h₁ : _*x ≤ _*x := hx.elim (fun g => mul_le_mul_of_nonneg_right slope g) (fun g => le_of_eq (congrArg (· * x) g))
    have h₂ := mul_le_mul_of_nonneg_left h hb.le
    apply le_of_mul_le_mul_left _ hq
    linarith only [show Q*(b*y) ≤ Q*(a*x) by nlinarith only [h₁,h₂]]

  have upper_at (P Q a b x y : ℤ) (hb : 0 < b)
      (slope : Q*a ≤ P*b) (hq : 0 < Q) (hx : 0 ≤ x ∨ Q*a = P*b) (h : b*y < a*x) : Q*y < P*x := by
    have h₁ : _*x ≤ _*x := hx.elim (fun g => mul_le_mul_of_nonneg_right slope g) (fun g => le_of_eq (congrArg (· * x) g))
    have h₂ := mul_lt_mul_of_pos_left h hq
    apply lt_of_mul_lt_mul_left (a := b) _ hb.le
    nlinarith only [h₁,h₂]

  have endpoint {P Q T w n : ℕ} (he : Edge P Q T w n) (N : ℕ) (hN : n ≤ N)
      (hp : N%2=n%2) (h : T < (P+Q)*N) :
      0 < signed P Q N (((P:ℤ)+Q)*N-T) ∧ signed P Q N (((P:ℤ)+Q)*N-T-1) < 0 := by
    obtain ⟨lo,hi⟩ := brackets he N hN hp
    rw [← signed_rows] at lo hi
    simpa only [Nat.cast_sub h.le,Nat.cast_sub (show 1 ≤ (P+Q)*N-T by omega),
      Nat.cast_one,Nat.cast_add,Nat.cast_mul] using And.intro lo hi

  have row_le (N : ℕ) (p : ℕ × ℕ) (hp : p ∈ entries N) : (p.1 : ℤ) ≤ N := by
    simp only [entries,mem_filter,mem_product,mem_range] at hp
    omega

  have last_row (a b y : ℤ) (hb : 0 < b) (h₁ : b < a) (h₂ : a < 2*b) :
      (b*y ≤ -a → y ≤ -2) ∧ (y ≤ -2 → b*y < -a) := by
    constructor
    · intro h
      by_contra! h'
      have := mul_le_mul_of_nonneg_left (show -1 ≤ y by omega) hb.le
      linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h hb.le
      linarith

  -- Rows below the pivot move monotonically with slope. Treat the exceptional last row separately.
  have interpolate (P Q R S N : ℕ) (a b d t k : ℤ) (hb : 0 < b)
      (hq : 0 < (Q:ℤ)) (hs : 0 < (S:ℤ))
      (sl : P*b ≤ 2*Q*a) (su : 2*S*a ≤ R*b)
      (hl : 0 < signed P Q N (P*t+2*Q*k)) (hu : signed R S N (R*t+2*S*k-1) < 0)
      (rows : ∀ p ∈ entries N, 0 ≤ t-p.1 ∨
        ((P:ℤ)*b=2*Q*a ∧ 2*S*a=R*b) ∨
        (t-p.1 = -1 ∧ b<a ∧ a<2*b ∧ 2*(Q:ℤ)<P ∧ (P:ℤ)<4*Q ∧
          2*(S:ℤ)<R ∧ (R:ℤ)<4*S)) : unequal N a b d := by
    apply bracket_cut N a b d (a*t+b*k) hl hu
    · intro p hp hit
      unfold score at hit
      have g : 2*(Q:ℤ)*((p.2:ℤ)-k) ≤ P*(t-(p.1:ℤ)) := by linarith
      suffices b*((p.2:ℤ)-k) ≤ a*(t-(p.1:ℤ)) by linarith
      rcases rows p hp with h|⟨h,_⟩|⟨h,hba,hab,hqp,hpq,_,_⟩
      · exact lower_at _ _ _ _ _ _ hb (by positivity) sl (.inl h) g
      · exact lower_at _ _ _ _ _ _ hb (by positivity) sl (.inr h) g
      · rw [h,mul_neg_one] at g ⊢
        have y := (last_row P (2*Q) _ (by positivity) hqp (by linarith)).1 g
        exact ((last_row a b _ hb hba hab).2 y).le
    · intro p hp hit
      unfold score
      have g : b*((p.2:ℤ)-k) < a*(t-(p.1:ℤ)) := by linarith
      suffices 2*(S:ℤ)*((p.2:ℤ)-k) < R*(t-(p.1:ℤ)) by linarith
      rcases rows p hp with h|⟨_,h⟩|⟨h,hba,hab,_,_,hsr,hrs⟩
      · exact upper_at _ _ _ _ _ _ hb su (by positivity) (.inl h) g
      · exact upper_at _ _ _ _ _ _ hb su (by positivity) (.inr h) g
      · rw [h,mul_neg_one] at g ⊢
        have y := (last_row a b _ hb hba hab).1 g.le
        exact (last_row R (2*S) _ (by positivity) hsr (by linarith)).2 y


  have odd_interval (N : ℕ) (hn : 301 ≤ N) (hp : N%2=1) (a b d : ℤ)
      (hb : 0 < b) (slope : 3*b ≤ 2*a ∧ 3*a ≤ 5*b) : unequal N a b d := by
    let t := (N:ℤ)-1
    let k := ((N:ℤ)-1)/2
    have hk : 2*k=(N:ℤ)-1 := by dsimp [k]; omega
    have low := (endpoint (P:=3) (Q:=1) (T:=4) (w:=2) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).1
    have high := (endpoint (P:=10) (Q:=3) (T:=13) (w:=3) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).2
    apply interpolate 3 1 10 3 N a b d t k hb (by decide) (by decide) (by omega) (by omega)
    · convert low using 2 <;> dsimp [t] <;> omega
    · convert high using 2 <;> dsimp [t] <;> omega
    · intro p hmem
      have hr := row_le N p hmem
      by_cases h : 0 ≤ t-p.1
      · exact Or.inl h
      · right; right
        exact ⟨by dsimp [t] at *; omega,by omega,by omega,by decide,by decide,by decide,by decide⟩

  have odd_two (N : ℕ) (hn : 301 ≤ N) (hp : N%2=1) (a b d : ℤ)
      (hb : 0 < b) (slope : a = 2*b) : unequal N a b d := by
    let t := (N:ℤ)-1
    let k := ((N:ℤ)-1)/2
    have hk : 2*k=(N:ℤ)-1 := by dsimp [k]; omega
    have low := (endpoint (P:=4) (Q:=1) (T:=5) (w:=3) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).1
    have high := (endpoint (P:=4) (Q:=1) (T:=5) (w:=3) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).2
    apply interpolate 4 1 4 1 N a b d t k hb (by decide) (by decide) (by omega) (by omega)
    · convert low using 2 <;> dsimp [t] <;> omega
    · convert high using 2 <;> dsimp [t] <;> omega
    · intro p hmem
      have hr := row_le N p hmem
      exact Or.inr (Or.inl ⟨by omega,by omega⟩)

  have odd_three (N : ℕ) (hn : 301 ≤ N) (hp : N%2=1) (a b d : ℤ)
      (hb : 0 < b) (slope : a = 3*b) : unequal N a b d := by
    let t := (N:ℤ)-1
    let k := ((N:ℤ)-1)/2
    have hk : 2*k=(N:ℤ)-1 := by dsimp [k]; omega
    have low := (endpoint (P:=6) (Q:=1) (T:=7) (w:=4) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).1
    have high := (endpoint (P:=6) (Q:=1) (T:=7) (w:=4) (n:=301)
      (by norm_num [Edge]) N (by omega) (by omega) (by omega)).2
    apply interpolate 6 1 6 1 N a b d t k hb (by decide) (by decide) (by omega) (by omega)
    · convert low using 2 <;> dsimp [t] <;> omega
    · convert high using 2 <;> dsimp [t] <;> omega
    · intro p hmem
      have hr := row_le N p hmem
      exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  rcases hslope with h|h|h
  · exact odd_interval N hn hp a b d hb h
  · exact odd_two N hn hp a b d hb h
  · exact odd_three N hn hp a b d hb h

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_4815847_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 n hn hp a b d ha hb hau hbu hd hr hab hquad hz
  by_cases known : (3*b ≤ 2*a ∧ 3*a ≤ 5*b) ∨ (a = 2*b) ∨ (a = 3*b)
  · exact excluded n (by omega) hp a b d hb known
  by_cases g : 2*a < 3*b
  · exact h1 n hn hp a b d ha hb hau hbu hd hr hab hquad hz g
  by_cases g : 5*b < 3*a ∧ a < 2*b
  · exact h2 n hn hp a b d ha hb hau hbu hd hr hab hquad hz g
  by_cases g : 2*b < a ∧ a < 3*b
  · exact h3 n hn hp a b d ha hb hau hbu hd hr hab hquad hz g
  exact h4 n hn hp a b d ha hb hau hbu hd hr hab hquad hz (by omega)

end OMA.R_mse_4815847_R1_H2_R2_H2_R1
