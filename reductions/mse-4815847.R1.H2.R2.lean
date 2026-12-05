import OMAReductions.R_mse_4815847_R1

/-!
# Pascal cuts in the unbounded range

Credit: @YOHSUKE-TAKAHASHI

In barycentric coordinates x=k and y=r-k, each of the two regions x≤m≤y
and y≤m≤x has mass equal to half the total plus m, with m=⌊N/2⌋.
Thus opposite coefficients of x,y can never bisect. For positive coefficients, comparison with a reference set of columns excludes
a≤b. A hockey-stick identity and a bound for the first third of a row exclude
a²+4Nab≥(Nb)² via telescoping adjacent binomial coefficients. Reflection and sign reversal
reduce all other cuts to the two parity cases below. For the interior direction
2a=3b, the closed mass for score 3r+2k crosses half the total at 4(N-1).
Reflection within rows, growth estimates for central binomial coefficients,
and exact rational bounds for ten terminal rows prove this for both parities.
For 251 ≤ N ≤ 300, a finite certificate covers the middle interval between 1 and N/4. The column bound and the parity-gap lemma cover the exterior, giving every direction. An induction on Pascal’s recurrence proves that each base-2^304 digit gives the correct row prefix; only the cone comparisons need numerical evaluation. The remaining
quadratic bound admits an integral witness of the same parity as N.
-/

namespace OMA.R_mse_4815847_R1_H2_R2
open OMA.S_mse_4815847

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 2 = 1 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

open Finset OMA.S_mse_4815847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_slice (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 300) (u v d : ℤ)
    (ha : v<u) (hv : 0<v) (hcut : 4*u<(n:ℤ)*v) :
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2), p.1.choose p.2) ≠
     ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2 := by
  let mass (n : ℕ) (u v d : ℤ) : ℕ :=
    ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

  let total (n : ℕ) := 2^(n+1) - 2*(n+1)

  let row (r : ℕ) (u v d : ℤ) : ℕ :=
    ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

  have mass_rows (n : ℕ) (u v d : ℤ) :
      mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
    unfold mass entries row
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [← he, sum_filter]

  have mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

  have mass_succ (n : ℕ) (u v d : ℤ) :
      mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
    simp only [mass_rows, sum_range_succ _ (n+1)]

  let rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

  have rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
  have rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) := by
    exact sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

  have full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
    have h := Nat.sum_range_choose (n+1)
    rw [sum_range_succ] at h
    have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
      have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
      rw [he,
        sum_insert (by simp), Nat.choose_zero_right]
    rw [hh,Nat.choose_self] at h
    omega

  have total_eq (n : ℕ) : mass n 0 0 0 = total n := by
    induction n with
    | zero => simp [mass_zero,total]
    | succ n ih =>
      rw [mass_succ, ih]
      have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
      rw [h]
      have h₁ := full_row n
      have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
      unfold total
      rw [pow_succ 2 (n+1),pow_succ 2 n]
      omega

  have complement (n : ℕ) (u v d : ℤ) :
      mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
    rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    unfold row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
    split_ifs <;> omega

  have reflect_mass (n : ℕ) (u v d : ℤ) :
      mass n (u+v) (-v) d = mass n u v d := by
    rw [mass_rows,mass_rows]
    refine sum_congr rfl fun r hr => ?_
    unfold row
    apply sum_nbij' (fun k => r-k) (fun k => r-k)
    · intro k hk
      simp only [mem_Ioc] at *
      omega
    · intro k hk
      simp only [mem_Ioc] at *
      omega
    · intro k hk
      simp only [mem_Ioc] at hk
      omega
    · intro k hk
      simp only [mem_Ioc] at hk
      omega
    · intro k hk
      simp only [mem_Ioc] at hk
      have hkr : k ≤ r := by omega
      rw [Nat.choose_symm hkr, Nat.cast_sub hkr]
      congr 1
      ring_nf

  have rowPrefix_le_row {n k : ℕ} {u v d : ℤ} (hk : k ≤ n-1)
      (H : ∀ x, 0 < x → x ≤ k → u*(n:ℤ)+v*x ≤ d) :
      rowPrefix n k ≤ row n u v d := by
    unfold rowPrefix row
    calc
      _ = ∑ x ∈ Ioc 0 k, (if u*(n:ℤ)+v*x ≤ d then n.choose x else 0) := by
        apply sum_congr rfl
        intro x hx
        rw [if_pos (H x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)]
      _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_Ioc.mpr
        ⟨(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2.trans hk⟩)





  let base : Nat := 2^304
  let ones : Nat := (2^(304*301)-1)/(base-1)
  let packed (r : Nat) := (base+1)^r * ones
  let val (r k : Nat) := ((packed r >>> (304*k)) % base) - 1

  have rowPrefix_pascal (r k : ℕ) :
      rowPrefix (r+1) (k+1) = rowPrefix r k + rowPrefix r (k+1) + 1 := by
    induction k with
    | zero => simp [rowPrefix_step,rowPrefix_zero,Nat.choose_succ_succ,Nat.choose_zero_right]; omega
    | succ k ih =>
      rw [rowPrefix_step (r+1) (k+1),ih,rowPrefix_step r (k+1),Nat.choose_succ_succ]
      rw [rowPrefix_step r k]
      simp only [Nat.succ_eq_add_one]
      omega

  let F (r k : ℕ) := rowPrefix r k + 1
  have F_zero (k : ℕ) : F 0 k = 1 := by
    have e : rowPrefix 0 k = 0 := by
      unfold rowPrefix
      apply Finset.sum_eq_zero
      intro i hi
      exact Nat.choose_eq_zero_of_lt (Finset.mem_Ioc.mp hi).1
    simp only [F,e]
  have F_first (r : ℕ) : F r 0 = 1 := by simp [F,rowPrefix_zero]
  have F_next (r k : ℕ) : F (r+1) (k+1) = F r k + F r (k+1) := by
    simp only [F,rowPrefix_pascal]; omega
  have F_bound (r k : ℕ) : F r k ≤ 2^r := by
    induction r generalizing k with
    | zero => simp [F_zero]
    | succ r ih =>
      cases k with
      | zero => rw [F_first]; exact (show 0 < 2^(r+1) by positivity)
      | succ k => rw [F_next,pow_succ]; have := ih k; have := ih (k+1); omega
  let word (r k : ℕ) := ∑ i ∈ range k, base^i * F r i
  have wzero (r : ℕ) : word r 0 = 0 := by simp [word]
  have wstep (r k : ℕ) : word r (k+1) = word r k + base^k*F r k := by
    simp only [word,sum_range_succ]
  have wbound (r k : ℕ) (hr : r ≤ 300) : word r k < base^k := by
    have cap : 2^300 < base := by decide +kernel
    have fc (i : ℕ) : F r i < base := (F_bound _ _).trans_lt
      ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr).trans_lt cap)
    induction k with
    | zero => simp [wzero]
    | succ k ih =>
      rw [wstep,pow_succ]
      have g := Nat.mul_le_mul_left (base^k) (fc k)
      rw [Nat.mul_succ] at g
      omega
  have next_word (r k : ℕ) :
      (base+1)*word r (k+1) = word (r+1) (k+1) + base^(k+1)*F r k := by
    induction k with
    | zero => simp [wstep,wzero,F_first,Nat.add_comm]
    | succ k ih =>
      rw [wstep r (k+1),wstep (r+1) (k+1),F_next,pow_succ base (k+1)]
      nlinarith only [ih]
  have suffix_word (r k j : ℕ) : ∃ q, word r (k+j) = word r k + base^k*q := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨q+base^j*F r (k+j),?_⟩
      rw [show k+(j+1)=k+j+1 by omega,wstep,hq,pow_add]; ring
  have baseword : packed 0 = word 0 301 := by
    simp only [word,F_zero,mul_one]
    decide +kernel
  have lowword (r k : ℕ) (hk : k ≤ 301) : ∃ q, packed r = word r k + base^k*q := by
    induction r with
    | zero =>
      rw [baseword]; simpa only [show k+(301-k)=301 by omega] using suffix_word 0 k (301-k)
    | succ r ih =>
      cases k with
      | zero => exact ⟨packed (r+1),by simp [wzero]⟩
      | succ k =>
        obtain ⟨q,h⟩ := ih
        have step : packed (r+1) = (base+1)*packed r := by simp only [packed,pow_succ]; ring
        refine ⟨F r k + (base+1)*q,?_⟩
        rw [step,h,mul_add,next_word]; ring
  have valid (r k : ℕ) (hr : r ≤ 300) (hk : k ≤ r) : val r k = rowPrefix r k := by
    obtain ⟨q,h⟩ := lowword r (k+1) (by omega)
    have e : packed r = word r k + base^k*(F r k+base*q) := by
      rw [h,wstep,pow_succ]; ring
    have bp : 0 < base := by decide +kernel
    have dg : F r k < base := (F_bound r k).trans_lt
      ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr).trans_lt (by decide +kernel : 2^300 < base))
    dsimp only [val]
    rw [Nat.shiftRight_eq_div_pow,show 2^(304*k)=base^k by simp only [base,pow_mul],
      e, Nat.add_mul_div_left _ _ (pow_pos bp _),Nat.div_eq_of_lt (wbound r k hr),zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt dg]
    simp [F]

  let atPt (s : (ℤ × ℕ)) (r k : ℕ) := s.1*(r:ℤ)+(s.2:ℤ)*k
  let mirror (s : (ℤ × ℕ)) : (ℤ × ℕ) := ⟨-s.1-s.2,s.2⟩
  let det (l h : (ℤ × ℕ)) := h.1*l.2-l.1*h.2
  let loOk (l : (ℤ × ℕ)) (u v : ℤ) := l.1*v ≤ u*l.2
  let hiOk (h : (ℤ × ℕ)) (u v : ℤ) := u*h.2 ≤ h.1*v

  have between {l h : (ℤ × ℕ)} {u v X Y : ℤ}
      (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
      (h₁ : l.1*X+(l.2:ℤ)*Y ≤ 0) (h₂ : h.1*X+(h.2:ℤ)*Y ≤ 0) :
      u*X+v*Y ≤ 0 := by
    have m₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁
    have m₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h₂
    apply nonpos_of_mul_nonpos_right _ hd
    dsimp [det]
    linarith only [m₁,m₂]

  have location {l h : (ℤ × ℕ)} {u v : ℤ} {i j r x : ℕ}
      (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
      (h₁ : atPt l r x ≤ atPt l i j) (h₂ : atPt h r x ≤ atPt h i j) :
      u*(r:ℤ)+v*x ≤ u*i+v*j := by
    unfold atPt at h₁ h₂
    have H := between (X := (r:ℤ)-i) (Y := (x:ℤ)-j) hd hl hh
      (by linarith only [h₁]) (by linarith only [h₂])
    linarith only [H]

  let cap (s : (ℤ × ℕ)) (i j r : ℕ) : ℕ :=
    if s.2 = 0 then
      if s.1*r ≤ s.1*i then r-1 else 0
    else ((atPt s i j - s.1*r) / (s.2:ℤ)).toNat

  have cap_safe (s : (ℤ × ℕ)) (i j r x : ℕ) (hx : 0 < x) (h : x ≤ cap s i j r) :
      atPt s r x ≤ atPt s i j := by
    unfold cap at h
    split at h
    next hb =>
      split at h
      next hh => simpa [atPt,hb] using hh
      next => omega
    next hb =>
      have hp : 0 < (s.2:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hb
      have he : (x:ℤ) ≤ (atPt s i j-s.1*r)/(s.2:ℤ) := by omega
      have ht := (Int.le_ediv_iff_mul_le hp).mp he
      unfold atPt
      unfold atPt at ht
      linarith only [ht]

  let roof (s : (ℤ × ℕ)) (i j r : ℕ) : Bool :=
    decide (s.1*2+s.2 ≤ atPt s i j) &&
      decide ((s.1+s.2)*r-s.2 ≤ atPt s i j)

  have roof_safe {s : (ℤ × ℕ)} {i j r t x : ℕ} (hr : roof s i j r)
      (ht : t ≤ r) (hx : 0 < x) (hxt : x < t) : atPt s t x ≤ atPt s i j := by
    simp only [roof,Bool.and_eq_true,decide_eq_true_eq] at hr
    have hx' : (x:ℤ) ≤ t-1 := by omega
    have hd := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg s.2)
    unfold atPt at hr ⊢
    by_cases h : 0 ≤ s.1+s.2
    · have he := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by exact_mod_cast ht) h
      linarith only [he,hd,hr.2]
    · have he := mul_le_mul_of_nonpos_left (show (2:ℤ) ≤ t by omega) (le_of_not_ge h)
      linarith only [he,hd,hr.1]

  have roof_total {l h : (ℤ × ℕ)} {u v : ℤ} {i j r : ℕ}
      (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
      (rl : roof l i j r) (rh : roof h i j r) :
      mass r u v (u*i+v*j) = total r := by
    rw [← total_eq r]
    apply congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, p.1.choose p.2)
    ext p
    simp only [mem_filter,zero_mul,zero_add,le_refl,and_true]
    constructor
    · exact And.left
    · intro hp
      obtain ⟨⟨hp₁,hp₂⟩, hk,ht⟩ := (show (p.1 < r+1 ∧ p.2 < r+1) ∧
        1 ≤ p.2 ∧ p.2+1 ≤ p.1 by simpa [entries] using hp)
      exact ⟨hp,location hd hl hh (roof_safe rl (by omega) hk (by omega))
        (roof_safe rh (by omega) hk (by omega))⟩

  let enough (l h : ℤ × ℕ) (i j r : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun need => need == 0) (fun r prev need =>
      if need = 0 then true else
      if roof l i j (r+1) && roof h i j (r+1) then decide (need ≤ total (r+1)) else
      let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
      prev (need-val (r+1) k)) r

  have enough_sound (valid : ∀ r k, r ≤ 300 → k ≤ r → val r k = rowPrefix r k)
      {l h : (ℤ × ℕ)} {u v : ℤ} {i j : ℕ}
      (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v) (r need : ℕ)
      (hr : r ≤ 300) (H : enough l h i j r need) :
      need ≤ mass r u v (u*i+v*j) := by
    induction r generalizing need with
    | zero => simp [enough] at H; omega
    | succ r ih =>
      simp only [enough, Nat.rec_add_one] at H
      split at H
      · omega
      split at H
      next hr' =>
        obtain ⟨rl,rh⟩ := Bool.and_eq_true_iff.mp hr'
        rw [roof_total hd hl hh rl rh]
        exact of_decide_eq_true H
      next =>
        let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
        have hk : k ≤ r := min_le_left .. 
        have HL : k ≤ cap l i j (r+1) := (min_le_right ..).trans (min_le_left ..)
        have HH : k ≤ cap h i j (r+1) := (min_le_right ..).trans (min_le_right ..)
        have ha := ih (need-val (r+1) k) (by omega) H
        rw [valid _ _ hr (by omega)] at ha
        have hb : rowPrefix (r+1) k ≤ row (r+1) u v (u*i+v*j) :=
          rowPrefix_le_row (by omega) fun x hx hxk => location hd hl hh
            (cap_safe _ _ _ _ _ hx (hxk.trans HL)) (cap_safe _ _ _ _ _ hx (hxk.trans HH))
        rw [mass_succ]
        omega





  let target (n : ℕ) := total n / 2 + 1

  let good (n : ℕ) (l h : (ℤ × ℕ)) (i j : ℕ) : Bool :=
    decide (0 < det l h) && decide (j ≤ i) &&
      enough l h i j n (target n) &&
      enough (mirror h) (mirror l) i (i-j) n (target n)

  have mass_mono (n : ℕ) (u v : ℤ) {s t : ℤ} (hst : s ≤ t) :
      mass n u v s ≤ mass n u v t := by
    unfold mass
    apply Finset.sum_le_sum_of_subset
    intro p hp
    obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,h.trans hst⟩

  have good_sound (valid : ∀ r k, r ≤ 300 → k ≤ r → val r k = rowPrefix r k)
      (n : ℕ) (hn : n ≤ 300) (l h : (ℤ × ℕ)) (i j : ℕ) (u v d : ℤ)
      (hl : loOk l u v) (hh : hiOk h u v) (H : good n l h i j) :
      2*mass n u v d ≠ total n := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨⟨⟨hdet,hji⟩,H₁⟩,H₂⟩ := H
    by_cases hs : u*(i:ℤ)+v*j ≤ d
    · have hle := (enough_sound valid hdet hl hh n _ hn H₁).trans (mass_mono _ _ _ hs)
      unfold target at hle
      omega
    · let u' := -u-v
      have hd' : 0 < det (mirror h) (mirror l) := by
        dsimp [det,mirror] at hdet ⊢
        linarith
      have hl' : loOk (mirror h) u' v := by
        dsimp [hiOk,loOk,mirror,u'] at hh ⊢
        linarith
      have hh' : hiOk (mirror l) u' v := by
        dsimp [hiOk,loOk,mirror,u'] at hl ⊢
        linarith
      have ht : u'*(i:ℤ)+v*((i-j:ℕ):ℤ) ≤ -d-1 := by
        rw [Nat.cast_sub hji]
        dsimp [u']
        linarith
      have hle := (enough_sound valid hd' hl' hh' n _ hn H₂).trans (mass_mono _ _ _ ht)
      have hr := reflect_mass n (-u) (-v) (-d-1)
      have hm : mass n u' v (-d-1) = mass n (-u) (-v) (-d-1) := by
        simpa [u',sub_eq_add_neg] using hr
      rw [hm] at hle
      have hc := complement n u v d
      unfold target at hle
      omega




  let coverPoints (n : ℕ) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : ℤ × ℕ) : Bool :=
    (List.zipWith (fun (left : ℤ × ℕ) item => match item with
      | some (pt,right) => good n left right pt.1 pt.2
      | none => decide ((n:ℤ)*left.2 ≤ 4*left.1))
      (l :: ps.map Prod.snd) (ps.map some ++ [none])).all id

  have coverPoints_sound (valid : ∀ r k, r ≤ 300 → k ≤ r → val r k = rowPrefix r k)
      (n : ℕ) (hn : n ≤ 300) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : (ℤ × ℕ)) (u v d : ℤ)
      (hl : loOk l u v) (edge : (n:ℤ)*l.2 ≤ 4*l.1 → l.1*v < u*l.2) (hv : 0 ≤ v) (cutoff : 4*u < (n:ℤ)*v)
      (H : coverPoints n ps l) : 2*mass n u v d ≠ total n := by
    induction ps generalizing l with
    | nil =>
      have e : decide ((n:ℤ)*l.2 ≤ 4*l.1) = true := by simpa [coverPoints] using H
      have ht := of_decide_eq_true e
      have ge := mul_le_mul_of_nonneg_right ht hv
      have le := mul_le_mul_of_nonneg_right cutoff.le (Int.natCast_nonneg l.2)
      have he := edge ht
      nlinarith only [ge,le,he]
    | cons p ps ih =>
      obtain ⟨H₁,H₂⟩ := Bool.and_eq_true_iff.mp H
      by_cases hh : hiOk p.2 u v
      · exact good_sound valid n hn _ _ _ _ u v d hl hh H₁
      · exact ih _ (le_of_not_ge hh) (fun _ => lt_of_not_ge hh) H₂





  let decode (count bits : ℕ) : List ((ℕ × ℕ) × (ℤ × ℕ)) :=
    (List.range count).map fun t =>
      let w := bits >>> (36*t)
      ((w%512,(w >>> 9)%512),(((w >>> 18)%512:ℕ):ℤ),(w >>> 27)%512)
  have certificates (r : ℕ) (lo : 251 ≤ r) (hi : r ≤ 300) :
      ∃ ps, coverPoints r ps ⟨1,1⟩ = true := by
    interval_cases r
    · exact ⟨decode 63 0x8fd38fa008f8bcfb008f536fa008f0befb008ed34fa008e8c0fb008e532fa008e0c2fb008d92efa008d4c4fb008d12cfa008ccc6fb008c92afa008c4c8fb008c128fa008bccafb008b926fa008b4ccfb008b124fa008accefb008a922fa008a4d0fb008a120fa0089cd2fb008991efa00894d4fb008911cfa0088cd6fb008891afa00884d8fb0088118fa0087cdafb0087916fa00874dcfb0086d12fa00868defb0086510fa00860e0fb0085d0efa00858e2fb008550cfa00850e4fb0084d0afa00848e6fb0108126f90107ce8fb0083904fa00834eafb0083102fa0082cecfb0082900fa00824eefb00820fefa0081cf0fb0103108f90102cf2fb0102504f901020f4fb0101900f901014f6fb00808fafa0281d08f503020f8fb, by decide +kernel⟩
    · exact ⟨decode 62 0x8fcbcfc008f938fb008f4befc008f136fb008ecc0fc008e934fb008e4c2fc008e132fb008dcc4fc008d52efb008d0c6fc008cd2cfb008c8c8fc008c52afb008c0cafc008bd28fb008b8ccfc008b526fb008b0cefc008ad24fb008a8d0fc008a522fb008a0d2fc0089d20fb00898d4fc008951efb00890d6fc0088d1cfb00888d8fc008851afb00880dafc0087d18fb00878dcfc0087114fb0086cdefc0086912fb00864e0fc0086110fb0085ce2fc008590efb00854e4fc008510cfb0084ce6fc008490afb00844e8fc0083d06fb00838eafc0083504fb00830ecfc0082d02fb00828eefc0082500fb00820f0fc0081cfefb00818f2fc020511af80204cf4fc00810fcfb0080cf6fc0101500fa01010f8fc0201502f8, by decide +kernel⟩
    · exact ⟨decode 64 0x900bcfd008fd3afc008f8befd008f538fc008f0c0fd008ed36fc008e8c2fd008e534fc008e0c4fd008d930fc008d4c6fd008d12efc008ccc8fd008c92cfc008c4cafd008c12afc008bcccfd008b928fc008b4cefd008b126fc008acd0fd008a924fc008a4d2fd008a122fc0089cd4fd0089920fc00894d6fd008911efc0088cd8fd008891cfc00884dafd008811afc0087cdcfd0087918fc00874defd0086d14fc00868e0fd0086512fc00860e2fd0085d10fc00858e4fd008550efc00850e6fd0084d0cfc00848e8fd0084108fc0083ceafd0083906fc00834ecfd0083104fc0082ceefd0082902fc00824f0fd0082100fc0081cf2fd010310afb0102cf4fd0102506fb01020f6fd0101902fb01014f8fd00808fcfc0402d12f404830fafd, by decide +kernel⟩
    · exact ⟨decode 63 0x9013cfd008fcbefe008f93afd008f4c0fe008f138fd008ecc2fe008e936fd008e4c4fe008dd32fd008d8c6fe008d530fd008d0c8fe008cd2efd008c8cafe008c52cfd008c0ccfe008bd2afd008b8cefe008b528fd008b0d0fe008ad26fd008a8d2fe008a524fd008a0d4fe0089d22fd00898d6fe0089520fd00890d8fe0088d1efd00888dafe008851cfd00880dcfe0087d1afd00878defe0087116fd0086ce0fe0086914fd00864e2fe0086112fd0085ce4fe0085910fd00854e6fe008510efd0084ce8fe008490cfd00844eafe0083d08fd00838ecfe0083506fd00830eefe0082d04fd00828f0fe0082502fd00820f2fe0081d00fd00818f4fe0183d12fb01838f6fe00810fefd0080cf8fe0101502fc01010fafe0201504fa, by decide +kernel⟩
    · exact ⟨decode 64 0x900beff008fd3cfe008f8c0ff008f53afe008f0c2ff008ed38fe008e8c4ff008e536fe008e0c6ff008d932fe008d4c8ff008d130fe008cccaff008c92efe008c4ccff008c12cfe008bcceff008b92afe008b4d0ff008b128fe008acd2ff008a926fe008a4d4ff008a124fe0089cd6ff0089922fe00894d8ff0089120fe0088cdaff008891efe00884dcff008811cfe0087cdeff008791afe00874e0ff0086d16fe00868e2ff0086514fe00860e4ff0085d12fe00858e6ff0085510fe00850e8ff0084d0efe00848eaff008410afe0083cecff0083908fe00834eeff0083106fe0082cf0ff0082904fe00824f2ff0082102fe0081cf4ff010310cfd0102cf6ff0102508fd01020f8ff0101904fd01014faff00808fefe030210ef803824fcff, by decide +kernel⟩
    · exact ⟨decode 63 0x9013eff008fcc100008f93cff008f4c300008f13aff008ecc500008e938ff008e4c700008dd34ff008d8c900008d532ff008d0cb00008cd30ff008c8cd00008c52eff008c0cf00008bd2cff008b8d100008b52aff008b0d300008ad28ff008a8d500008a526ff008a0d7000089d24ff00898d9000089522ff00890db000088d20ff00888dd00008851eff00880df000087d1cff00878e1000087118ff0086ce3000086916ff00864e5000086114ff0085ce7000085912ff00854e9000085110ff0084ceb00008490eff00844ed000083d0aff00838ef000083508ff00830f1000082d06ff00828f3000082504ff00820f5000081d02ff00818f7000183d14fd01838f9000081100ff0080cfb000101504fe01010fd000201506fc, by decide +kernel⟩
    · exact ⟨decode 67 0x905410000900c101008fd3f00008f8c301008f53d00008f0c501008ed3b00008e8c701008e13700008dcc901008d93500008d4cb01008d13300008cccd01008c93100008c4cf01008c12f00008bcd101008b92d00008b4d301008b12b00008acd501008a92900008a4d701008a127000089cd90100899250000894db010089123000088cdd0100889210000884df01008811f000087ce101008751b0000870e3010086d190000868e50100865170000860e7010085d150000858e90100855130000850eb010084d110000848ed01008410d000083cef01008390b0000834f1010083109000082cf30100829070000824f5010082105000081cf7010081903000205d30fc018450eff0102cf901010250aff01020fb010101906ff01014fd010080901000302110fa03824ff01, by decide +kernel⟩
    · exact ⟨decode 64 0x904c102009014101008fcc302008f93f01008f4c502008f13d01008ecc702008e93b01008e4c902008dd3701008d8cb02008d53501008d0cd02008cd3301008c8cf02008c53101008c0d102008bd2f01008b8d302008b52d01008b0d502008ad2b01008a8d702008a52901008a0d9020089d270100898db0200895250100890dd020088d230100888df0200885210100880e1020087d1f0100878e302008711b010086ce50200869190100864e7020086117010085ce90200859150100854eb020085113010084ced0200849110100844ef020083d0d0100838f102008350b0100830f3020082d090100828f50200825070100820f7020081d050100818f9020183d16ff01838fb020081103010080cfd0201015070001010ff020201508fe, by decide +kernel⟩
    · exact ⟨decode 66 0x905430200900c303008fd4102008f8c503008f53f02008f0c703008ed3d02008e8c903008e13902008dccb03008d93702008d4cd03008d13502008cccf03008c93302008c4d103008c13102008bcd303008b92f02008b4d503008b12d02008acd703008a92b02008a4d903008a129020089cdb0300899270200894dd030089125020088cdf0300889230200884e1030088121020087ce303008751d0200870e5030086d1b0200868e70300865190200860e9030085d170200858eb0300855150200850ed030084d130200848ef03008410f020083cf103008390d0200834f303008310b020082cf50300829090200824f7030082107020081cf9030081905020102d1b0001840fb03010250d0101020fd0301019090101014ff030080903020302112fc038250103, by decide +kernel⟩
    · exact ⟨decode 64 0x904c304009014303008fcc504008f94103008f4c704008f13f03008ecc904008e93d03008e4cb04008dd3903008d8cd04008d53703008d0cf04008cd3503008c8d104008c53303008c0d304008bd3103008b8d504008b52f03008b0d704008ad2d03008a8d904008a52b03008a0db040089d290300898dd0400895270300890df040088d250300888e10400885230300880e3040087d210300878e504008711d030086ce704008691b0300864e9040086119030085ceb0400859170300854ed040085115030084cef040108d350201088f1040083d0f0300838f304008350d0300830f5040082d0b0300828f70400825090300820f9040081d070300818fb040183d190101838fd040081105030080cff04010150902010110104020150b00, by decide +kernel⟩
    · exact ⟨decode 67 0x908c30500905450400900c505008fd4304008f8c705008f54104008f0c905008ed3f04008e8cb05008e13b04008dccd05008d93904008d4cf05008d13704008ccd105008c93504008c4d305008c13304008bcd505008b93104008b4d705008b12f04008acd905008a92d04008a4db05008a12b040089cdd0500899290400894df050089127040088ce10500889250400884e3050088123040087ce505008751f0400870e7050086d1d0400868e905008651b0400860eb050085d190400858ed0500855170400850ef050084d150400848f1050084111040083cf305008390f0400834f505008310d040082cf705008290b0400824f9050082109040081cfb050081907040102d1d0201840fd05010250f0301020ff05010190b03010150105008090504018110d01020150305, by decide +kernel⟩
    · exact ⟨decode 65 0x909470500904c506009014505008fcc706008f94305008f4c906008f14105008eccb06008e53d05008e0cd06008dd3b05008d8cf06008d53905008d0d106008cd3705008c8d306008c53505008c0d506008bd3305008b8d706008b53105008b0d906008ad2f05008a8db06008a52d05008a0dd060089d2b0500898df0600895290500890e1060088d270500888e30600885250500880e5060087d230500878e706008711f050086ce906008691d0500864eb06008611b050085ced0600859190500854ef060085117050084cf10600845130500840f3060083d110500838f506008350f0500830f7060082d0d0500828f906008250b0500820fb060081d090500818fd060183d1b0301838ff060081107050080d0106010150b04010110306020150d02, by decide +kernel⟩
    · exact ⟨decode 67 0x908c50700905470600900c707008fd4506008f8c907008f54306008f0cb07008ed4106008e8cd07008e13d06008dccf07008d93b06008d4d107008d13906008ccd307008c93706008c4d507008c13506008bcd707008b93306008b4d907008b13106008acdb07008a92f06008a4dd07008a12d060089cdf07008992b0600894e1070089129060088ce30700889270600884e5070088125060087ce70700875210600870e9070086d1f0600868eb07008651d0600860ed070085d1b0600858ef0700855190600850f1070084d170600848f3070084113060083cf50700839110600834f707008310f060082cf907008290d0600824fb07008210b060081cfd070081909060102d1f0401840ff07010251105010210107010190d05010150307008090706018110f03020150507, by decide +kernel⟩
    · exact ⟨decode 65 0x909490700904c708009014707008fcc908008f94507008f4cb08008f14307008eccd08008e53f07008e0cf08008dd3d07008d8d108008d53b07008d0d308008cd3907008c8d508008c53707008c0d708008bd3507008b8d908008b53307008b0db08008ad3107008a8dd08008a52f07008a0df080089d2d0700898e108008952b0700890e3080088d290700888e50800885270700880e70800879230700874e9080087121070086ceb08008691f0700864ed08008611d070085cef08008591b0700854f1080085119070084cf30800845150700840f5080083d130700838f70800835110700830f9080082d0f0700828fb08008250d0700820fd080081d0b0700818ff080183d1d050183901080081109070080d0308010150d06010110508020150f04, by decide +kernel⟩
    · exact ⟨decode 68 0x90d4b0800908c70900905490800900c909008fd4708008f8cb09008f54508008f0cd09008ed4308008e8cf09008e13f08008dcd109008d93d08008d4d309008d13b08008ccd509008c93908008c4d709008c13708008bcd909008b93508008b4db09008b13308008acdd09008a93108008a4df09008a12f080089ce109008992d0800894e309008912b080088ce50900889290800884e7090088127080087ce90900875230800870eb090086d210800868ed09008651f0800860ef090085d1d0800858f109008551b0800850f3090084d190800848f5090084115080083cf70900839130800834f9090083111080082cfb09008290f0800824fd09008210d080081cff09008190b080102d2106018410109010251307010210309010190f07010150509008090908018111105020150709, by decide +kernel⟩
    · exact ⟨decode 66 0x90cc70a009094b0900904c90a009014909008fccb0a008f94709008f4cd0a008f14509008eccf0a008e54109008e0d10a008dd3f09008d8d30a008d53d09008d0d50a008cd3b09008c8d70a008c53909008c0d90a008bd3709008b8db0a008b53509008b0dd0a008ad3309008a8df0a008a53109008a0e10a0089d2f0900898e30a008952d0900890e50a0088d2b0900888e70a00885290900880e90a00879250900874eb0a0087123090086ced0a00869210900864ef0a008611f090085cf10a008591d0900854f30a008511b090084cf50a00845170900840f70a0083d150900838f90a00835130900830fb0a0082d110900828fd0a008250f0900820ff0a0081d0d0900819010a0183d1f0701839030a008110b090080d050a010150f0801011070a020151106, by decide +kernel⟩
    · exact ⟨decode 68 0x90d4d0a00908c90b009054b0a00900cb0b008fd490a008f8cd0b008f5470a008f0cf0b008e9430a008e4d10b008e1410a008dcd30b008d93f0a008d4d50b008d13d0a008ccd70b008c93b0a008c4d90b008c1390a008bcdb0b008b9370a008b4dd0b008b1350a008acdf0b008a9330a008a4e10b008a1310a0089ce30b008992f0a00894e50b008912d0a0088ce70b008892b0a00884e90b00881290a0087ceb0b00875250a00870ed0b0086d230a00868ef0b00865210a00860f10b0085d1f0a00858f30b008551d0a00850f50b0084d1b0a00848f70b00841170a0083cf90b00839150a00834fb0b00831130a0082cfd0b00829110a00824ff0b008210f0a0081d010b008190d0a0102d230801841030b01025150901021050b01019110901015070b008090b0a01811130702015090b, by decide +kernel⟩
    · exact ⟨decode 66 0x90cc90c009094d0b00904cb0c009014b0b008fccd0c008f9490b008f4cf0c008f1470b008ecd10c008e5430b008e0d30c008dd410b008d8d50c008d53f0b008d0d70c008cd3d0b008c8d90c008c53b0b008c0db0c008bd390b008b8dd0c008b5370b008b0df0c008ad350b008a8e10c008a5330b008a0e30c0089d310b00898e50c008952f0b00890e70c0088d2d0b00888e90c008852b0b00880eb0c00879270b00874ed0c00871250b0086cef0c00869230b00864f10c00861210b0085cf30c008591f0b00854f50c008511d0b0084cf70c00845190b00840f90c0083d170b00838fb0c00835150b00830fd0c0082d130b00828ff0c00825110b00821010c0081d0f0b00819030c0183d210901839050c008110d0b0080d070c01015110a01011090c020151308, by decide +kernel⟩
    · exact ⟨decode 69 0x910c90d0090d4f0c00908cb0d009054d0c00900cd0d008fd4b0c008f8cf0d008f5490c008f0d10d008e9450c008e4d30d008e1430c008dcd50d008d9410c008d4d70d008d13f0c008ccd90d008c93d0c008c4db0d008c13b0c008bcdd0d008b9390c008b4df0d008b1370c008ace10d008a9350c008a4e30d008a1330c0089ce50d00899310c00894e70d008912f0c0088ce90d008892d0c00884eb0d008812b0c0087ced0d00875270c00870ef0d0086d250c00868f10d00865230c00860f30d0085d210c00858f50d008551f0c00850f70d0084d1d0c00848f90d00841190c0083cfb0d00839170c00834fd0d00831150c0082cff0d00829130c00825010d00821110c0081d030d008190f0c0102d250a01841050d01025170b01021070d01019130b01015090d008090d0c018111509020150b0d, by decide +kernel⟩
    · exact ⟨decode 67 0x911510d0090ccb0e009094f0d00904cd0e009014d0d008fccf0e008f94b0d008f4d10e008ed470d008e8d30e008e5450d008e0d50e008dd430d008d8d70e008d5410d008d0d90e008cd3f0d008c8db0e008c53d0d008c0dd0e008bd3b0d008b8df0e008b5390d008b0e10e008ad370d008a8e30e008a5350d008a0e50e0089d330d00898e70e00895310d00890e90e0088d2f0d00888eb0e008852d0d00880ed0e00879290d00874ef0e00871270d0086cf10e00869250d00864f30e00861230d0085cf50e00859210d00854f70e008511f0d0084cf90e008451b0d00840fb0e0083d190d00838fd0e00835170d00830ff0e0082d150d00829010e00825130d00821030e0081d110d00819050e01029190c01025070e008110f0d0080d090e01015130c010110b0e02015150a, by decide +kernel⟩
    · exact ⟨decode 68 0x910cb0f0090d510e00908cd0f009054f0e00900cf0f008fd4d0e008f8d10f008f54b0e008f0d30f008e9470e008e4d50f008e1450e008dcd70f008d9430e008d4d90f008d1410e008ccdb0f008c93f0e008c4dd0f008c13d0e008bcdf0f008b93b0e008b4e10f008b1390e008ace30f008a9370e008a4e50f008a1350e0089ce70f00899330e00894e90f00891310e0088ceb0f008892f0e00884ed0f008812d0e0087cef0f00875290e00870f10f0086d270e00868f30f00865250e00860f50f0085d230e00858f70f00855210e00850f90f008491d0e00844fb0f008411b0e0083cfd0f00839190e00834ff0f00831170e0082d010f00829150e00825030f00821130e0081d050f00819110e00815070f01025190d01021090f01019150d010150b0f008090f0e01811170b020150d0f, by decide +kernel⟩
    · exact ⟨decode 67 0x911530f0090ccd1000909510f00904cf10009014f0f008fcd110008f94d0f008f4d310008ed490f008e8d510008e5470f008e0d710008dd450f008d8d910008d5430f008d0db10008cd410f008c8dd10008c53f0f008c0df10008bd3d0f008b8e110008b53b0f008b0e310008ad390f008a8e510008a5370f008a0e7100089d350f00898e91000895330f00890eb100088d310f00888ed10008852f0f00880ef10008792b0f00874f11000871290f0086cf31000869270f00864f51000861250f0085cf71000859230f00854f91000851210f0084cfb10008451d0f00840fd100083d1b0f00838ff1000835190f0083101100082d170f00829031000825150f0082105100081d130f008190710010291b0e01025091000811110f0080d0b1001015150e010110d1002015170c, by decide +kernel⟩
    · exact ⟨decode 69 0x915551000910cd110090d531000908cf1100905511000900d111008fd4f10008f8d311008f54d10008f0d511008e94910008e4d711008e14710008dcd911008d94510008d4db11008d14310008ccdd11008c94110008c4df11008c13f10008bce111008b93d10008b4e311008b13b10008ace511008a93910008a4e711008a137100089ce91100899351000894eb110089133100088ced1100889311000884ef110087d2d1000878f111008752b1000870f3110086d291000868f51100865271000860f7110085d251000858f91100855231000850fb11008491f1000844fd11008411d100083cff11008391b100083501110083119100082d03110082917100082505110082115100081d0711008191310008150911010251b0f010210b1101019170f010150d1100809111001811190d020150f11, by decide +kernel⟩
    · exact ⟨decode 68 0x914cd120091155110090ccf1200909531100904d112009015111008fcd312008f94f11008f4d512008ed4b11008e8d712008e54911008e0d912008dd4711008d8db12008d54511008d0dd12008cd4311008c8df12008c54111008c0e112008bd3f11008b8e312008b53d11008b0e512008ad3b11008a8e712008a53911008a0e9120089d371100898eb1200895351100890ed120088d331100888ef1200885311100880f112008792d1100874f312008712b110086cf51200869291100864f7120086127110085cf91200859251100854fb120085123110084cfd12008451f1100840ff120083d1d11008390112008351b110083103120082d19110082905120082517110082107120081d1511008190912010291d10010250b120081113110080d0d12010151710010110f1202015190e, by decide +kernel⟩
    · exact ⟨decode 69 0x915571200910cf130090d551200908d11300905531200900d313008fd5112008f8d513008f14d12008ecd713008e94b12008e4d913008e14912008dcdb13008d94712008d4dd13008d14512008ccdf13008c94312008c4e113008c14112008bce313008b93f12008b4e513008b13d12008ace713008a93b12008a4e913008a139120089ceb1300899371200894ed130089135120088cef1300889331200884f1130087d2f1200878f313008752d1200870f5130086d2b1200868f71300865291200860f9130085d271200858fb1300855251200850fd1300849211200844ff13008411f120083d0113008391d12008350313008311b120082d05130082919120082507130082117120081d0913008191512008150b13010251d11010210d13010191911010150f13008091312018111b0f020151113, by decide +kernel⟩
    · exact ⟨decode 68 0x914cf140091157130090cd11400909551300904d314009015313008fcd514008f95113008f4d714008ed4d13008e8d914008e54b13008e0db14008dd4913008d8dd14008d54713008d0df14008cd4513008c8e114008c54313008c0e314008bd4113008b8e514008b53f13008b0e714008ad3d13008a8e914008a53b13008a0eb140089d391300898ed1400895371300890ef140088d351300888f11400885331300880f314008792f1300874f514008712d130086cf714008692b1300864f9140086129130085cfb1400859271300854fd140085125130084cff140084521130084101140083d1f13008390314008351d130083105140082d1b130082907140082519130082109140081d1713008190b14010291f12010250d140081115130080d0f14010151912010111114020151b10, by decide +kernel⟩
    · exact ⟨decode 70 0x918cf1500915591400910d1150090d571400908d31500905551400900d515008fd5314008f8d715008f14f14008ecd915008e94d14008e4db15008e14b14008dcdd15008d94914008d4df15008d14714008cce115008c94514008c4e315008c14314008bce515008b94114008b4e715008b13f14008ace915008a93d14008a4eb15008a13b140089ced1500899391400894ef150089137140088cf11500889351400884f3150087d311400878f515008752f1400870f7150086d2d1400868f915008652b1400860fb150085d291400858fd1500855271400850ff150084923140084501150084121140083d0315008391f14008350515008311d140082d0715008291b140082509150082119140081d0b15008191714008150d15010251f13010210f15010191b13010151115008091514018111d11020151315, by decide +kernel⟩
    · exact ⟨decode 69 0x9195b1500914d1160091159150090cd31600909571500904d516009015515008fcd716008f55115008f0d916008ed4f15008e8db16008e54d15008e0dd16008dd4b15008d8df16008d54915008d0e116008cd4715008c8e316008c54515008c0e516008bd4315008b8e716008b54115008b0e916008ad3f15008a8eb16008a53d15008a0ed160089d3b1500898ef1600895391500890f1160088d371500888f31600885351500880f51600879311500874f716008712f150086cf916008692d1500864fb16008612b150085cfd1600859291500854ff160085127150084d01160084523150084103160083d2115008390516008351f150083107160082d1d15008290916008251b15008210b160081d1915008190d16010292114010250f160081117150080d1116010151b14010111316020151d12, by decide +kernel⟩
    · exact ⟨decode 70 0x918d117009155b1600910d3170090d591600908d51700905571600900d717008fd5516008f8d917008f15116008ecdb17008e94f16008e4dd17008e14d16008dcdf17008d94b16008d4e117008d14916008cce317008c94716008c4e517008c14516008bce717008b94316008b4e917008b14116008aceb17008a93f16008a4ed17008a13d160089cef17008993b1600894f1170089139160088cf31700889371600884f5170087d331600878f71700875311600870f9170086d2f1600868fb17008652d1600860fd170085d2b1600858ff170085529160085101170084925160084503170084123160083d0517008392116008350717008311f160082d0917008291d16008250b17008211b160081d0d17008191916008150f17010252115010211117010191d15010151317008091716018111f13020151517, by decide +kernel⟩
    · exact ⟨decode 69 0x9195d1700914d318009115b170090cd51800909591700904d718009015717008fcd918008f55317008f0db18008ed5117008e8dd18008e54f17008e0df18008dd4d17008d8e118008d54b17008d0e318008cd4917008c8e518008c54717008c0e718008bd4517008b8e918008b54317008b0eb18008ad4117008a8ed18008a53f17008a0ef180089d3d1700898f118008953b1700890f3180088d391700888f5180088135170087cf71800879331700874f9180087131170086cfb18008692f1700864fd18008612d170085cff18008592b170085501180085129170084d03180084525170084105180083d23170083907180083521170083109180082d1f17008290b18008251d17008210d180081d1b17008190f180102923160102511180081119170080d1318010151d16010111518020151f14, by decide +kernel⟩
    · exact ⟨decode 71 0x91d5f1800918d319009155d1800910d5190090d5b1800908d71900905591800900d919008fd5718008f8db19008f15318008ecdd19008e95118008e4df19008e14f18008dce119008d94d18008d4e319008d14b18008cce519008c94918008c4e719008c14718008bce919008b94518008b4eb19008b14318008aced19008a94118008a4ef19008a13f180089cf119008993d1800894f319008913b180088cf51900889391800884f7190087d351800878f91900875331800870fb190086d311800868fd19008652f1800860ff190085d2d18008590119008552b180085103190084927180084505190084125180083d07190083923180083509190083121180082d0b19008291f18008250d19008211d180081d0f19008191b18008151119010252317010211319010191f17010151519008091918018112115020151719, by decide +kernel⟩
    · exact ⟨decode 70 0x91cd31a009195f1900914d51a009115d190090cd71a009095b1900904d91a009015919008fcdb1a008f55519008f0dd1a008ed5319008e8df1a008e55119008e0e11a008dd4f19008d8e31a008d54d19008d0e51a008cd4b19008c8e71a008c54919008c0e91a008bd4719008b8eb1a008b54519008b0ed1a008ad4319008a8ef1a008a54119008a0f11a0089d3f1900898f31a008953d1900890f51a0088d3b1900888f71a0088137190087cf91a00879351900874fb1a0087133190086cfd1a00869311900864ff1a008612f190085d011a008592d1900855031a0084d291900849051a00845271900841071a0083d251900839091a008352319008310b1a0082d2119008290d1a008251f19008210f1a0081d1d1900819111a01029251801025131a008111b190080d151a010151f1801011171a020152116, by decide +kernel⟩
    · exact ⟨decode 71 0x91d611a00918d51b009155f1a00910d71b0090d5d1a00908d91b009055b1a00900db1b008f9571a008f4dd1b008f1551a008ecdf1b008e9531a008e4e11b008e1511a008dce31b008d94f1a008d4e51b008d14d1a008cce71b008c94b1a008c4e91b008c1491a008bceb1b008b9471a008b4ed1b008b1451a008acef1b008a9431a008a4f11b008a1411a0089cf31b008993f1a00894f51b008913d1a0088cf71b008893b1a00884f91b0087d371a00878fb1b00875351a00870fd1b0086d331a00868ff1b00865311a00861011b0085d2f1a00859031b008552d1a00851051b00849291a00845071b00841271a0083d091b00839251a008350b1b00831231a0082d0d1b00829211a008250f1b008211f1a0081d111b008191d1a00815131b01025251901021151b01019211901015171b008091b1a01811231702015191b, by decide +kernel⟩
    · exact ⟨decode 70 0x91cd51c00919611b00914d71c009115f1b0090cd91c009095d1b00904db1c009015b1b008fcdd1c008f5571b008f0df1c008ed551b008e8e11c008e5531b008e0e31c008dd511b008d8e51c008d54f1b008d0e71c008cd4d1b008c8e91c008c54b1b008c0eb1c008bd491b008b8ed1c008b5471b008b0ef1c008ad451b008a8f11c008a5431b008a0f31c0089d411b00898f51c008953f1b00890f71c0088d3d1b00888f91c00881391b0087cfb1c00879371b00874fd1c00871351b0086cff1c00869331b00865011c00861311b0085d031c008592f1b00855051c0084d2b1b00849071c00845291b00841091c0083d271b008390b1c00835251b008310d1c0082d231b008290f1c00825211b00821111c0081d1f1b00819131c01029271a01025151c008111d1b0080d171c01015211a01011191c020152318, by decide +kernel⟩
    · exact ⟨decode 72 0x920d51d0091d631c00918d71d00915611c00910d91d0090d5f1c00908db1d009055d1c00900dd1d008f9591c008f4df1d008f1571c008ece11d008e9551c008e4e31d008e1531c008dce51d008d9511c008d4e71d008d14f1c008cce91d008c94d1c008c4eb1d008c14b1c008bced1d008b9491c008b4ef1d008b1471c008acf11d008a9451c008a4f31d008a1431c0089cf51d00899411c00894f71d008913f1c0088cf91d008893d1c00884fb1d0087d391c00878fd1d00875371c00870ff1d0086d351c00869011d00865331c00861031d0085d311c00859051d008552f1c00851071d008492b1c00845091d00841291c0083d0b1d00839271c008350d1d00831251c0082d0f1d00829231c00825111d00821211c0081d131d008191f1c00815151d01025271b01021171d01019231b01015191d008091d1c018112519020151b1d, by decide +kernel⟩
    · exact ⟨decode 71 0x921651d0091cd71e00919631d00914d91e00911611d0090cdb1e009095f1d00904dd1e009015d1d008fcdf1e008f5591d008f0e11e008ed571d008e8e31e008e5551d008e0e51e008dd531d008d8e71e008d5511d008d0e91e008cd4f1d008c8eb1e008c54d1d008c0ed1e008bd4b1d008b8ef1e008b5491d008b0f11e008ad471d008a8f31e008a5451d008a0f51e0089d431d00898f71e00895411d00890f91e0088d3f1d00888fb1e008813b1d0087cfd1e00879391d00874ff1e00871371d0086d011e00869351d00865031e00861331d0085d051e00859311d00855071e0084d2d1d00849091e008452b1d008410b1e0083d291d008390d1e00835271d008310f1e0082d251d00829111e00825231d00821131e0081d211d00819151e01029291c01025171e008111f1d0080d191e01015231c010111b1e02015251a, by decide +kernel⟩
    · exact ⟨decode 72 0x920d71f0091d651e00918d91f00915631e00910db1f0090d611e00908dd1f009055f1e00900df1f008f95b1e008f4e11f008f1591e008ece31f008e9571e008e4e51f008e1551e008dce71f008d9531e008d4e91f008d1511e008cceb1f008c94f1e008c4ed1f008c14d1e008bcef1f008b94b1e008b4f11f008b1491e008acf31f008a9471e008a4f51f008a1451e0089cf71f00899431e00894f91f00891411e0088cfb1f008853d1e00880fd1f0087d3b1e00878ff1f00875391e00871011f0086d371e00869031f00865351e00861051f0085d331e00859071f00855311e00851091f008492d1e008450b1f008412b1e0083d0d1f00839291e008350f1f00831271e0082d111f00829251e00825131f00821231e0081d151f00819211e00815171f01025291d01021191f01019251d010151b1f008091f1e01811271b020151d1f, by decide +kernel⟩
    · exact ⟨decode 71 0x921671f0091cd92000919651f00914db2000911631f0090cdd2000909611f00904df20008fd5d1f008f8e120008f55b1f008f0e320008ed591f008e8e520008e5571f008e0e720008dd551f008d8e920008d5531f008d0eb20008cd511f008c8ed20008c54f1f008c0ef20008bd4d1f008b8f120008b54b1f008b0f320008ad491f008a8f520008a5471f008a0f7200089d451f00898f92000895431f00890fb200088d411f00888fd20008813d1f0087cff20008793b1f00875012000871391f0086d032000869371f00865052000861351f0085d072000859331f0085509200084d2f1f008490b20008452d1f008410d200083d2b1f008390f2000835291f0083111200082d271f00829132000825251f0082115200081d231f008191720010292b1e01025192000811211f0080d1b2001015251e010111d2002015271c, by decide +kernel⟩
    · exact ⟨decode 73 0x925692000920d9210091d672000918db2100915652000910dd210090d632000908df2100905612000900e121008f95d20008f4e321008f15b20008ece521008e95920008e4e721008e15720008dce921008d95520008d4eb21008d15320008cced21008c95120008c4ef21008c14f20008bcf121008b94d20008b4f321008b14b20008acf521008a94920008a4f721008a147200089cf92100899452000894fb210089143200088cfd21008853f2000880ff210087d3d20008790121008753b200087103210086d39200086905210086537200086107210085d3520008590921008553320008510b21008492f20008450d21008412d200083d0f21008392b200083511210083129200082d13210082927200082515210082125200081d1721008192320008151921010252b1f010211b2101019271f010151d2100809212001811291d020151f21, by decide +kernel⟩
    · exact ⟨decode 72 0x924d9220092169210091cdb2200919672100914dd220091165210090cdf2200909632100904e122008fd5f21008f8e322008f55d21008f0e522008ed5b21008e8e722008e55921008e0e922008dd5721008d8eb22008d55521008d0ed22008cd5321008c8ef22008c55121008c0f122008bd4f21008b8f322008b54d21008b0f522008ad4b21008a8f722008a54921008a0f9220089d472100898fb2200895452100890fd220088d432100888ff22008813f210087d0122008793d21008750322008713b210086d05220086939210086507220086137210085d0922008593521008550b220084d3121008490d22008452f21008410f220083d2d21008391122008352b210083113220082d29210082915220082527210082117220081d2521008191922010292d20010251b220081123210080d1d22010152720010111f2202015291e, by decide +kernel⟩
    · exact ⟨decode 73 0x9256b2200920db230091d692200918dd2300915672200910df230090d652200908e123009016122008fce323008f95f22008f4e523008f15d22008ece723008e95b22008e4e923008e15922008dceb23008d95722008d4ed23008d15522008ccef23008c95322008c4f123008c15122008bcf323008b94f22008b4f523008b14d22008acf723008a94b22008a4f923008a149220089cfb2300899472200894fd230089145220088cff230088541220088101230087d3f22008790323008753d220087105230086d3b220086907230086539220086109230085d3722008590b230085133220084d0d23008493122008450f23008412f220083d1123008392d22008351323008312b220082d15230082929220082517230082127220081d1923008192522008151b23010252d21010211d23010192921010151f23008092322018112b1f020152123, by decide +kernel⟩
    · exact ⟨decode 72 0x924db24009216b230091cdd2400919692300914df240091167230090ce12400909652300904e324008fd6123008f8e524008f55f23008f0e724008ed5d23008e8e924008e55b23008e0eb24008dd5923008d8ed24008d55723008d0ef24008cd5523008c8f124008c55323008c0f324008bd5123008b8f524008b54f23008b0f724008ad4d23008a8f924008a54b23008a0fb240089d492300898fd2400895472300890ff240088d45230088901240088141230087d0324008793f23008750524008713d230086d0724008693b230086509240086139230085d0b24008593723008550d240084d3323008490f240084531230084111240083d2f23008391324008352d230083115240082d2b230082917240082529230082119240081d2723008191b24010292f22010251d240081125230080d1f24010152922010112124020152b20, by decide +kernel⟩
    · exact ⟨decode 74 0x928db25009256d2400920dd250091d6b2400918df2500915692400910e1250090d672400908e325009016324008fce525008f96124008f4e725008f15f24008ece925008e95d24008e4eb25008e15b24008dced25008d95924008d4ef25008d15724008ccf125008c95524008c4f325008c15324008bcf525008b95124008b4f725008b14f24008acf925008a94d24008a4fb25008a14b240089cfd2500899492400894ff250089147240088d01250088543240088103250087d4124008790525008753f240087107250086d3d24008690925008653b24008610b250085d3924008590d250085135240084d0f250084933240084511250084131240083d1325008392f24008351525008312d240082d1725008292b240082519250082129240081d1b25008192724008151d25010252f23010211f25010192b23010152125008092524018112d21020152325, by decide +kernel⟩
    · exact ⟨decode 73 0x9296f2500924dd26009216d250091cdf26009196b2500914e1260091169250090ce32600909672500904e526008fd6325008f8e726008f56125008f0e926008ed5f25008e8eb26008e55d25008e0ed26008dd5b25008d8ef26008d55925008d0f126008cd5725008c8f326008c55525008c0f526008bd5325008b8f726008b55125008b0f926008ad4f25008a8fb26008a54d25008a0fd260089d4b2500898ff260089549250089101260088945250088503260088143250087d0526008794125008750726008713f250086d0926008693d25008650b26008613b250085d0d26008593925008550f260084d35250084911260084533250084113260083d3125008391526008352f250083117260082d2d25008291926008252b25008211b260081d2925008191d26010293124010251f260081127250080d2126010152b24010112326020152d22, by decide +kernel⟩
    · exact ⟨decode 74 0x928dd27009256f2600920df270091d6d2600918e127009156b2600910e3270090d692600908e527009016526008fce727008f96326008f4e927008f16126008eceb27008e95f26008e4ed27008e15d26008dcef27008d95b26008d4f127008d15926008ccf327008c95726008c4f527008c15526008bcf727008b95326008b4f927008b15126008acfb27008a94f26008a4fd27008a14d260089cff27008994b260089501270089149260088d03270088545260088105270087d43260087907270087541260087109270086d3f26008690b27008653d26008610d270085d3b26008590f270085137260084d11270084935260084513270084133260083d1527008393126008351727008312f260082d1927008292d26008251b27008212b260081d1d27008192926008151f27010253125010212127010192d25010152327008092726018112f23020152527, by decide +kernel⟩
    · exact ⟨decode 73 0x929712700924df28009216f270091ce128009196d2700914e328009116b270090ce52800905672700900e728008fd6527008f8e928008f56327008f0eb28008ed6127008e8ed28008e55f27008e0ef28008dd5d27008d8f128008d55b27008d0f328008cd5927008c8f528008c55727008c0f728008bd5527008b8f928008b55327008b0fb28008ad5127008a8fd28008a54f27008a0ff280089d4d27008990128008954b270089103280088947270088505280088145270087d07280087943270087509280087141270086d0b28008693f27008650d28008613d270085d0f28008593b270085511280084d37270084913280084535270084115280083d33270083917280083531270083119280082d2f27008291b28008252d27008211d280081d2b27008191f280102933260102521280081129270080d2328010152d26010112528020152f24, by decide +kernel⟩
    · exact ⟨decode 75 0x92d732800928df2900925712800920e1290091d6f2800918e329009156d2800910e5290090d6b2800908e729009016728008fce929008f96528008f4eb29008f16328008eced29008e96128008e4ef29008e15f28008dcf129008d95d28008d4f329008d15b28008ccf529008c95928008c4f729008c15728008bcf929008b95528008b4fb29008b15328008acfd29008a95128008a4ff29008a14f280089d0129008994d28008950329008914b280088d05290088547280088107290087d4528008790929008754328008710b290086d4128008690d29008653f28008610f290085d3d280085911290085139280084d13290084937280084515290084135280083d17290083933280083519290083131280082d1b29008292f28008251d29008212d280081d1f29008192b28008152129010253327010212329010192f27010152529008092928018113125020152729, by decide +kernel⟩
    · exact ⟨decode 74 0x92cdf2a00929732900924e12a0092171290091ce32a009196f2900914e52a009116d290090ce72a00905692900900e92a008fd6729008f8eb2a008f56529008f0ed2a008ed6329008e8ef2a008e56129008e0f12a008dd5f29008d8f32a008d55d29008d0f52a008cd5b29008c8f72a008c55929008c0f92a008bd5729008b8fb2a008b55529008b0fd2a008ad5329008a8ff2a008a55129008a1012a0089d4f2900899032a008954d2900891052a00889492900885072a0088147290087d092a008794529008750b2a0087143290086d0d2a008694129008650f2a008613f290085d112a008593d2900855132a0084d392900849152a00845372900841172a0083d352900839192a008353329008311b2a0082d3129008291d2a008252f29008211f2a0081d2d2900819212a01029352801025232a008112b290080d252a010152f2801011272a020153126, by decide +kernel⟩
    · exact ⟨decode 75 0x92d752a00928e12b00925732a00920e32b0091d712a00918e52b009156f2a00910e72b0090d6d2a00908e92b00901692a008fceb2b008f9672a008f4ed2b008f1652a008ecef2b008e9632a008e4f12b008e1612a008dcf32b008d95f2a008d4f52b008d15d2a008ccf72b008c95b2a008c4f92b008c1592a008bcfb2b008b9572a008b4fd2b008b1552a008acff2b008a9532a008a5012b008a1512a0089d032b008994f2a00895052b008914d2a0088d072b00885492a00881092b0087d472a008790b2b00875452a008710d2b0086d432a008690f2b00865412a00861112b0085d3f2a00859132b008513b2a0084d152b00849392a00845172b00841372a0083d192b00839352a008351b2b00831332a0082d1d2b00829312a008251f2b008212f2a0081d212b008192d2a00815232b01025352901021252b01019312901015272b008092b2a01811332702015292b, by decide +kernel⟩
    · exact ⟨decode 74 0x92ce12c00929752b00924e32c00921732b0091ce52c00919712b00914e72c009116f2b0090ce92c009056b2b00900eb2c008fd692b008f8ed2c008f5672b008f0ef2c008ed652b008e8f12c008e5632b008e0f32c008dd612b008d8f52c008d55f2b008d0f72c008cd5d2b008c8f92c008c55b2b008c0fb2c008bd592b008b8fd2c008b5572b008b0ff2c008ad552b008a9012c008a5532b008a1032c0089d512b00899052c008954f2b00891072c008894b2b00885092c00881492b0087d0b2c00879472b008750d2c00871452b0086d0f2c00869432b00865112c00861412b0085d132c008593f2b00855152c0084d3b2b00849172c00845392b00841192c0083d372b008391b2c00835352b008311d2c0082d332b008291f2c00825312b00821212c0081d2f2b00819232c01029372a01025252c008112d2b0080d272c01015312a01011292c020153328, by decide +kernel⟩
  obtain ⟨ps,hps⟩ := certificates n hl hu
  have hb : 2*mass n u v d ≠ total n :=
    coverPoints_sound valid n hu ps ⟨1,1⟩ u v d (by dsimp [loOk]; omega)
      (by simp; omega) hv.le hcut hps
  have hf : (OMA.S_mse_4815847.entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2) =
      (OMA.S_mse_4815847.entries n).filter (fun p => (-u)*(p.1:ℤ)+(-v)*p.2 ≤ -d-1) := by
    apply Finset.filter_congr
    intro p _
    simp only [neg_mul]
    omega
  rw [hf]
  change mass n (-u) (-v) (-d-1) ≠ mass n u v d
  have hc := complement n u v d
  omega

open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem cut_ratio_three_two (N : ℕ) (hn : 251 ≤ N) (a b d : ℤ) (hb : 0 < b)
    (ratio : 2*a=3*b) :
    (∑ p ∈ (entries N).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
     ∑ p ∈ (entries N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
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



  let box (r : ℕ) := Ioo 0 r
  let lo (r c : ℕ) := (box r).filter fun k => 3*r+2*k ≤ c ∧ 3*r+2*(r-k) ≤ c
  let hi (r c : ℕ) := (box r).filter fun k => c < 3*r+2*k ∧ c < 3*r+2*(r-k)
  let W (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, B r k
  let D (r c : ℕ) := W r (lo r c) - W r (hi r c)

  have signed_row (r c : ℕ) : (∑ k ∈ box r, if 3*r+2*k ≤ c then B r k else -B r k) = D r c := by
    let f (k : ℕ) : ℚ := if 3*r+2*k ≤ c then B r k else -B r k
    have reflected : (∑ k ∈ box r, f (r-k)) = ∑ k ∈ box r, f k := by
      apply sum_nbij' (fun k => r-k) (fun k => r-k)
      all_goals first | (intro k hk; simp only [box,mem_Ioo] at *; omega) | (intros; rfl)
    change (∑ k ∈ box r, f k) = _
    have both : (∑ k ∈ box r, f k) + (∑ k ∈ box r, f (r-k)) = 2*D r c := by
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

  have earlier_pos (r j : ℕ) (hj : 1 ≤ j) : 0 ≤ D r (4*(r+j-1)) := by
    have he : hi r (4*(r+j-1)) = ∅ := by
      ext k; simp only [hi,box,mem_filter,mem_Ioo,notMem_empty,iff_false]; omega
    simp [D,W,he]; exact sum_nonneg fun k _ => bnonneg r k

  have earlier_upper (r j : ℕ) (hj : 1 ≤ j) :
      D r (4*(r+j-1)-1) ≤ 4*(j:ℚ)*M r := by
    let s := lo r (4*(r+j-1)-1)
    have upper : s ⊆ Ioc (r/2-2*j) (r/2+2*j) := by
      intro k hk
      simp only [s,lo,box,mem_filter,mem_Ioo,mem_Ioc] at *
      omega
    have card : s.card ≤ 4*j := (card_le_card upper).trans (by rw [Nat.card_Ioc]; omega)
    have h0 : 0 ≤ W r (hi r (4*(r+j-1)-1)) := sum_nonneg fun i _ => bnonneg _ _
    change W r s - _ ≤ _
    have hw : W r s ≤ (s.card:ℚ)*M r := by
      calc
        _ ≤ ∑ _k ∈ s, M r := sum_le_sum (fun k _ => bmax r k)
        _ = _ := by simp
    have hcard : (s.card:ℚ) ≤ 4*(j:ℚ) := by exact_mod_cast card
    linarith only [h0,hw,mul_le_mul_of_nonneg_right hcard (mpos r).le]

  have tail_upper (R j : ℕ) (hj : 1 ≤ j) :
      (∑ r ∈ range (R+1), D r (4*(R+j-1)-1)) ≤ (12*(j:ℚ)+24)*M R := by
    induction R generalizing j with
    | zero =>
      simp [D,W,lo,hi,box,M,B]; positivity
    | succ R ih =>
      have e : R+1+j=R+(j+1) := by omega
      have h := ih (j+1) (by omega)
      have top := earlier_upper (R+1) j hj
      rw [sum_range_succ]
      by_cases hr : R=0
      · subst R
        have em : Ioo 0 1 = (∅ : Finset ℕ) := by ext k; simp only [mem_Ioo,notMem_empty,iff_false]; omega
        simp [D,W,lo,hi,box,M,B,em]; positivity
      · rw [← e] at h
        push_cast at h
        obtain ⟨_,g,_⟩ := vertical R
        have hg := g (by omega)
        have fac := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*(j:ℚ)+12 by positivity)
        nlinarith only [h,top,fac]

  have shift_lo (r c x : ℕ) (hc : 3*r ≤ c) (hf : c < 5*r) :
      lo (2*x+r) (8*x+c) = (lo r c).image (fun k => x+k) := by
    ext k; simp only [lo,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h; refine ⟨k-x, ?_, by omega⟩; omega
    · rintro ⟨i,hi,rfl⟩; omega

  have shift_hi (r c x : ℕ) (hc : 3*r ≤ c) (hf : c < 5*r) :
      hi (2*x+r) (8*x+c) = (hi r c).image (fun k => x+k) := by
    ext k; simp only [hi,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h; refine ⟨k-x, ?_, by omega⟩; omega
    · rintro ⟨i,hi,rfl⟩; omega




  let fB (r k : ℕ) : ℚ := (r.factorial / (k.factorial*(r-k).factorial) : ℕ)
  let fM (r : ℕ) := fB r (r/2)
  let fW (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, fB r k
  let K (j : ℕ) : ℚ := (100/199:ℚ)^j

  have fast_eq (r k : ℕ) (hk : k ≤ r) : fB r k = B r k := by
    unfold fB B; rw [Nat.choose_eq_factorial_div_factorial hk]
  have fm_eq (r : ℕ) : fM r = M r := fast_eq _ _ (Nat.div_le_self r 2)

  let L (r j c : ℕ) := fW r (lo r c) / fM r / 2^j - ((hi r c).card:ℚ)*K j
  let U (r j c : ℕ) := ((lo r c).card:ℚ)*K j - fW r (hi r c) / fM r / 2^j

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

  have local_bounds (r j c x : ℕ) (hr : 200 ≤ r) (hc : 3*r ≤ c) (hf : c < 5*r) :
      L r j c * M (2*x+r+j) ≤ D (2*x+r) (8*x+c) ∧
      D (2*x+r) (8*x+c) ≤ U r j c * M (2*x+r+j) := by
    have a := moved_sum r j x hr (lo r c) (filter_subset _ _)
    have b := moved_sum r j x hr (hi r c) (filter_subset _ _)
    unfold D L U
    rw [shift_lo r c x hc hf,shift_hi r c x hc hf]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

  let lower10 (n : ℕ) := ∑ j ∈ range 10, L (n-j) j (4*(n-1))
  let upper10 (n : ℕ) := (∑ j ∈ range 10, U (n-j) j (4*(n-1)-1)) + 144*K 10



  have checked_bounds (n : ℕ) (hn : n=251 ∨ n=252) :
      (0 : ℚ) < lower10 n ∧ upper10 n < 0 := by
    dsimp only [lower10,upper10,L,U,fW,fM,fB,K,lo,hi,box]
    rcases hn with h|h <;> subst n <;> decide +kernel




  have split10 (f : ℕ → ℚ) (N : ℕ) (hn : 10 ≤ N) :
      ∑ r ∈ range (N+1), f r =
      (∑ r ∈ range (N-10+1), f r) + ∑ j ∈ range 10, f (N-j) := by
    rw [show N+1=(N-10+1)+10 by omega,sum_range_add]
    congr 1
    apply sum_nbij' (fun i => 9-i) (fun i => 9-i)
    all_goals first | (intro i hi; simp only [mem_range] at *; omega) |
      (intro i hi; simp only [mem_range] at hi; congr 1; omega)

  have brackets (N : ℕ) (hN : 251 ≤ N) :
      0 < ∑ r ∈ range (N+1), D r (4*(N-1)) ∧
      (∑ r ∈ range (N+1), D r (4*(N-1)-1)) < 0 := by
    let n := 251+(N-251)%2
    let x := (N-251)/2
    have size : N=2*x+n := by dsimp [n,x]; omega
    have parity : n=251 ∨ n=252 := by dsimp [n]; omega
    obtain ⟨s,t⟩ := checked_bounds n parity
    have h0 := mul_pos s (mpos N)
    have h1 := mul_neg_of_neg_of_pos t (mpos N)
    unfold lower10 at h0; rw [sum_mul] at h0
    unfold upper10 at h1; rw [add_mul,sum_mul] at h1
    have near (j : ℕ) (hj : j ∈ range 10) (i : ℕ) (hi : i ≤ 1) :
        L (n-j) j (4*(n-1)-i)*M N ≤ D (N-j) (4*(N-1)-i) ∧
        D (N-j) (4*(N-1)-i) ≤ U (n-j) j (4*(n-1)-i)*M N := by
      simp only [mem_range] at hj
      have h := local_bounds (n-j) j (4*(n-1)-i) x (by omega) (by omega) (by omega)
      rwa [show 2*x+(n-j)+j=N by omega,show 2*x+(n-j)=N-j by omega,
        show 8*x+(4*(n-1)-i)=4*(N-1)-i by omega] at h
    have lower := sum_le_sum (s := range 10) (fun j hj => (near j hj 0 (by decide)).1)
    have upper := sum_le_sum (s := range 10) (fun j hj => (near j hj 1 (by decide)).2)
    simp only [Nat.sub_zero] at lower
    have tail₀ : 0 ≤ ∑ r ∈ range (N-10+1), D r (4*(N-1)) := by
      apply sum_nonneg
      intro r hr
      simp only [mem_range] at hr
      simpa only [show r+(N-r)=N by omega] using earlier_pos r (N-r) (by omega)
    have tail₁ := tail_upper (N-10) 10 (by decide)
    have sc := (scaling (N-10) 10 (by omega)).2
    rw [show N-10+10=N by omega] at tail₁ sc
    change M (N-10) ≤ K 10*M N at sc
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at tail₁
    rw [split10 (fun r => D r (4*(N-1))) N (by omega),
        split10 (fun r => D r (4*(N-1)-1)) N (by omega)]
    constructor <;> linarith only [h0,h1,lower,upper,tail₀,tail₁,sc]

  let score (p : ℕ × ℕ) : ℤ := 3*(p.1:ℤ)+2*p.2
  let signed (N : ℕ) (d : ℤ) : ℚ :=
    ∑ p ∈ entries N, if score p ≤ d then B p.1 p.2 else -B p.1 p.2

  have signed_rows (N c : ℕ) : signed N c = ∑ r ∈ range (N+1), D r c := by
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
    have cond : 3*(r:ℤ)+2*k ≤ c ↔ 3*r+2*k ≤ c := by omega
    simp only [cond]

  have signed_mono (N : ℕ) {a b : ℤ} (h : a ≤ b) : signed N a ≤ signed N b := by
    unfold signed
    apply sum_le_sum
    intro p hp
    have h0 := bnonneg p.1 p.2
    split_ifs <;> first | rfl | omega | linarith

  have cut_three_two (N : ℕ) (hn : 251 ≤ N) (d : ℤ) :
      (∑ p ∈ (entries N).filter (fun p => d < 3*(p.1:ℤ)+2*p.2), p.1.choose p.2) ≠
       ∑ p ∈ (entries N).filter (fun p => 3*(p.1:ℤ)+2*p.2 ≤ d), p.1.choose p.2 := by
    intro he
    have he' : (∑ p ∈ (entries N).filter (fun p => d < score p), B p.1 p.2) =
            ∑ p ∈ (entries N).filter (fun p => score p ≤ d), B p.1 p.2 := by
      unfold B score; exact_mod_cast he
    have zero : signed N d = 0 := by
      have e : signed N d =
          (∑ p ∈ (entries N).filter (fun p => score p ≤ d), B p.1 p.2) -
          (∑ p ∈ (entries N).filter (fun p => d < score p), B p.1 p.2) := by
        unfold signed
        rw [sum_filter,sum_filter,←sum_sub_distrib]
        apply sum_congr rfl; intro p hp
        split_ifs <;> first | omega | ring
      rw [e,he',sub_self]
    obtain ⟨hlo,hhi⟩ := brackets N hn
    rw [← signed_rows] at hlo hhi
    by_cases h : (4*(N-1):ℕ) ≤ d
    · linarith only [hlo,zero,signed_mono N h]
    · have g : d ≤ ((4*(N-1)-1:ℕ):ℤ) := by omega
      linarith only [hhi,zero,signed_mono N g]
  let t := b/2
  have ht : 0<t := by dsimp [t]; omega
  have ha : a=3*t := by dsimp [t]; omega
  have hbb : b=2*t := by dsimp [t]; omega
  have cmp (p : ℕ × ℕ) : (3*(p.1:ℤ)+2*p.2 ≤ d/t) ↔ a*(p.1:ℤ)+b*p.2 ≤ d := by
    rw [Int.le_ediv_iff_mul_le ht,ha,hbb]; ring_nf
  have uc : (entries N).filter (fun p => d < a*(p.1:ℤ)+b*p.2) =
      (entries N).filter (fun p => d/t < 3*(p.1:ℤ)+2*p.2) := by
    apply filter_congr; intro p hp; simpa only [not_le] using (not_congr (cmp p)).symm
  have lc : (entries N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) =
      (entries N).filter (fun p => 3*(p.1:ℤ)+2*p.2 ≤ d/t) := by
    apply filter_congr; intro p hp; exact (cmp p).symm
  rw [uc,lc]
  exact cut_three_two N hn (d/t)


/-- All interior entries are at least their row index. -/
theorem entry_lower : ∀ n j : ℕ, 0 < j → j < n → n ≤ n.choose j
  | 0, j, _, _ => by omega
  | n+1, j, hj, hr => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · have := entry_lower n j h (by omega)
      have := Nat.choose_pos (show j+1 ≤ n by omega)
      omega

open Finset

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_mse_4815847_R1.H2 := by
  let weight (p : (ℕ × ℕ)) := (p.1+p.2).choose p.1
  let mass (s : Finset (ℕ × ℕ)) := ∑ p ∈ s, weight p
  let tri (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun p => p.1+p.2 ≤ n)
  let rect (a b : ℕ) := (Ioo 0 a) ×ˢ (Ioo 0 b : Finset ℕ)
  let wedge (n m : ℕ) := (tri n).filter (fun p => p.1 ≤ m ∧ m ≤ p.2)
  let mirror (n m : ℕ) := (tri n).filter (fun p => p.2 ≤ m ∧ m ≤ p.1)

  have mem_tri {n : ℕ} {p : (ℕ × ℕ)} :
      p ∈ tri n ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 ≤ n := by
    simp only [tri, mem_filter,mem_product,mem_Icc]
    omega

  have mass_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) : mass s ≤ mass t :=
    sum_le_sum_of_subset h

  have stick (a b : ℕ) (hb : 0 < b) :
      (∑ j ∈ Ioo 0 b, (a+j).choose a) + 1 = (a+b).choose (a+1) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have e : range (c+1) = insert 0 (Ioo 0 (c+1)) := by
      ext x
      simp only [mem_range,mem_insert,mem_Ioo]
      omega
    have h := Nat.sum_range_add_choose c a
    rw [e,sum_insert (by simp)] at h
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

  /- The interior rectangle has the weight of its far corner minus the two side lengths. -/
  have rectangle_mass (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      mass (rect a b) + a + b = (a+b).choose a := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    induction a with
    | zero =>
      have e : (Ioo 0 1 : Finset ℕ) = ∅ := by ext x; simp; omega
      simp [rect,mass,e]
    | succ a ih =>
      have e : Ioo 0 (a+1+1) = insert (a+1) (Ioo 0 (a+1)) := by
        ext x; simp only [mem_insert,mem_Ioo]; omega
      unfold mass rect at ih ⊢
      rw [sum_product] at ih ⊢
      rw [e,sum_insert (by simp)]
      have h := stick (a+1) b hb
      change (∑ j ∈ Ioo 0 b, weight (a+1,j)) + 1 = _ at h
      have step := Nat.choose_succ_succ (a+1+b) (a+1)
      rw [show a+1+1+b = (a+1+b)+1 by omega]
      simp only [Nat.succ_eq_add_one] at ih step h ⊢
      omega

  have swapped_mass (n m : ℕ) : mass (wedge n m) = mass (mirror n m) := by
    unfold mass
    apply sum_nbij' Prod.swap Prod.swap
    · intro p hp
      simpa [wedge,mirror,mem_tri,Nat.add_comm,and_comm,and_left_comm,and_assoc] using hp
    · intro p hp
      simpa [wedge,mirror,mem_tri,Nat.add_comm,and_comm,and_left_comm,and_assoc] using hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _
      change (p.1+p.2).choose p.1 = (p.2+p.1).choose p.2
      rw [Nat.add_comm p.2 p.1]
      exact Nat.choose_symm_of_eq_add rfl

  have middle_mass (n m : ℕ) (hm : 0 < m) (lo : 2*m ≤ n) (hi : n ≤ 2*m+1) :
      2 * mass (wedge n m) = mass (tri n) + 2*m := by
    have square : rect m m = (tri n).filter (fun p => p.1 < m ∧ p.2 < m) := by
      ext p
      simp only [rect,mem_product,mem_Ioo,mem_filter,mem_tri]
      omega
    have corner : {(m,m)} = (tri n).filter (fun p => p = (m,m)) := by
      ext p
      simp only [mem_singleton,mem_filter,mem_tri]
      constructor
      · rintro rfl
        exact ⟨⟨hm,hm,by omega⟩,rfl⟩
      · exact And.right
    have account : mass (wedge n m) + mass (mirror n m) + mass (rect m m) =
        mass (tri n) + mass {(m,m)} := by
      unfold mass wedge mirror
      rw [square,corner]
      simp only [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have h := (mem_tri.mp hp).2.2
      have eq : p = (m,m) ↔ p.1=m ∧ p.2=m := Prod.ext_iff
      simp only [eq]
      split_ifs <;> omega
    have hr := rectangle_mass m m hm hm
    rw [← swapped_mass] at account
    have hp : mass {(m,m)} = (m+m).choose m := by simp [mass,weight]
    rw [hp] at account
    omega

  let proj (A B : ℤ) (p : (ℕ × ℕ)) : ℤ := A*p.1 + B*p.2

  let high (n : ℕ) (A B d : ℤ) := (tri n).filter (fun p => d < proj A B p)
  let low (n : ℕ) (A B d : ℤ) := (tri n).filter (fun p => proj A B p ≤ d)

  have partition (n : ℕ) (A B d : ℤ) :
      mass (high n A B d) + mass (low n A B d) = mass (tri n) := by
    unfold mass high low
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> omega

  /- If both closed half-planes through a pivot have strict majorities, no parallel cut bisects. -/
  have pivot_majority {n : ℕ} (A B d : ℤ) (P : (ℕ × ℕ)) {L R : Finset (ℕ × ℕ)}
      (hl : mass (tri n) < 2*mass L) (hr : mass (tri n) < 2*mass R)
      (left : ∀ p ∈ L, p ∈ tri n ∧ proj A B p ≤ proj A B P)
      (right : ∀ p ∈ R, p ∈ tri n ∧ proj A B P ≤ proj A B p) :
      mass (high n A B d) ≠ mass (low n A B d) := by
    have total := partition n A B d
    by_cases h : proj A B P ≤ d
    · have hsub : L ⊆ low n A B d := by
        intro p hp
        obtain ⟨ht,hp'⟩ := left p hp
        exact mem_filter.mpr ⟨ht,hp'.trans h⟩
      have := mass_mono hsub
      omega
    · have hsub : R ⊆ high n A B d := by
        intro p hp
        obtain ⟨ht,hp'⟩ := right p hp
        exact mem_filter.mpr ⟨ht,(lt_of_not_ge h).trans_le hp'⟩
      have := mass_mono hsub
      omega

  have coord_compare {A B : ℤ} (ha : 0 ≤ A) (hb : B ≤ 0)
      {p q : (ℕ × ℕ)} (hx : p.1 ≤ q.1) (hy : q.2 ≤ p.2) : proj A B p ≤ proj A B q :=
    add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) ha)
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hy) hb)

  have opposite_coefficients (n : ℕ) (hn : 2 ≤ n) (A B d : ℤ) (hab : A*B ≤ 0) :
      mass (high n A B d) ≠ mass (low n A B d) := by
    let m := n/2
    have wedge_major : mass (tri n) < 2*mass (wedge n m) := by
      rw [middle_mass n m (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)]
      dsimp [m]
      omega
    have mirror_major := wedge_major
    rw [swapped_mass] at mirror_major
    rcases mul_nonpos_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply pivot_majority A B d (m,m) wedge_major mirror_major
      · intro p hp
        obtain ⟨ht,hx,hy⟩ := mem_filter.mp hp
        exact ⟨ht,coord_compare ha hb hx hy⟩
      · intro p hp
        obtain ⟨ht,hy,hx⟩ := mem_filter.mp hp
        exact ⟨ht,coord_compare ha hb hx hy⟩
    · have cmp {p q : (ℕ × ℕ)} (hx : q.1 ≤ p.1) (hy : p.2 ≤ q.2) : proj A B p ≤ proj A B q :=
        add_le_add (mul_le_mul_of_nonpos_left (by exact_mod_cast hx) ha)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) hb)
      apply pivot_majority A B d (m,m) mirror_major wedge_major
      · intro p hp
        obtain ⟨ht,hy,hx⟩ := mem_filter.mp hp
        exact ⟨ht,cmp hx hy⟩
      · intro p hp
        obtain ⟨ht,hx,hy⟩ := mem_filter.mp hp
        exact ⟨ht,cmp hx hy⟩

  have swap_filtered (n : ℕ) (A B : ℤ) (Q : ℤ → Prop) [DecidablePred Q] :
      mass ((tri n).filter (fun p => Q (proj A B p))) =
      mass ((tri n).filter (fun p => Q (proj B A p))) := by
    have flip (C D : ℤ) (p : (ℕ × ℕ)) :
        proj D C p.swap = proj C D p := by simp [proj,add_comm]
    have mem (C D : ℤ) (p : (ℕ × ℕ))
        (hp : p ∈ (tri n).filter (fun p => Q (proj C D p))) :
        p.swap ∈ (tri n).filter (fun p => Q (proj D C p)) := by
      obtain ⟨ht,hq⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨?_,(flip C D p) ▸ hq⟩
      simpa [mem_tri,Nat.add_comm,and_left_comm] using ht
    unfold mass
    apply sum_nbij' Prod.swap Prod.swap (mem A B) (mem B A) (fun _ _ => rfl) (fun _ _ => rfl)
    intro p _
    change (p.1+p.2).choose p.1 = (p.2+p.1).choose p.2
    rw [Nat.add_comm p.2 p.1]
    exact Nat.choose_symm_of_eq_add rfl

  have swap_unequal (n : ℕ) (A B d : ℤ) :
      (mass (high n A B d) ≠ mass (low n A B d)) ↔
      (mass (high n B A d) ≠ mass (low n B A d)) := by
    unfold high low
    rw [swap_filtered n A B (fun z => d < z),swap_filtered n A B (fun z => z ≤ d)]

  have neg_unequal (n : ℕ) (A B d : ℤ) :
      (mass (high n A B d) ≠ mass (low n A B d)) ↔
      (mass (high n (-A) (-B) (-d-1)) ≠ mass (low n (-A) (-B) (-d-1))) := by
    have hi : high n (-A) (-B) (-d-1) = low n A B d := by
      apply filter_congr
      intro p _
      simp only [proj,neg_mul]
      omega
    have lo : low n (-A) (-B) (-d-1) = high n A B d := by
      apply filter_congr
      intro p _
      simp only [proj,neg_mul]
      omega
    rw [hi,lo]
    exact ne_comm

  let bary (p : (ℕ × ℕ)) : (ℕ × ℕ) := (p.2,p.1-p.2)
  let rowCol (p : (ℕ × ℕ)) : (ℕ × ℕ) := (p.1+p.2,p.1)

  have mem_entries {n : ℕ} {p : (ℕ × ℕ)} :
      p ∈ entries n ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n := by
    simp only [entries,mem_filter,mem_product,mem_range]
    omega

  have reindex (n : ℕ) (f : (ℕ × ℕ) → ℕ) :
      (∑ p ∈ entries n, f (bary p)) = ∑ q ∈ tri n, f q := by
    apply sum_nbij' bary rowCol
    · intro p hp
      obtain ⟨_,_,_⟩ := mem_entries.mp hp
      simp only [mem_tri,bary]
      omega
    · intro q hq
      obtain ⟨_,_,_⟩ := mem_tri.mp hq
      simp only [mem_entries,rowCol]
      omega
    · intro p hp
      obtain ⟨_,_,_⟩ := mem_entries.mp hp
      apply Prod.ext <;> dsimp [bary,rowCol] <;> omega
    · intro q hq
      apply Prod.ext <;> dsimp [bary,rowCol] <;> omega
    · intro p _; rfl

  have mass_original (n : ℕ) (u v : ℤ) (Q : ℤ → Prop) [DecidablePred Q] :
      (∑ p ∈ (entries n).filter (fun p => Q (u*(p.1:ℤ)+v*p.2)), p.1.choose p.2) =
        mass ((tri n).filter (fun p => Q (proj (u+v) u p))) := by
    unfold mass
    rw [sum_filter,sum_filter,← reindex]
    apply sum_congr rfl
    intro p hp
    have h := (mem_entries.mp hp).2.1.le
    have hw : weight (bary p) = p.1.choose p.2 := by
      simp only [weight,bary,Nat.add_sub_of_le h]
    have he : proj (u+v) u (bary p) = u*p.1+v*p.2 := by
      simp only [proj,bary,Nat.cast_sub h]
      ring
    rw [he,hw]

  let Unequal (n : ℕ) (u v d : ℤ) : Prop :=
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2

  have original_iff (n : ℕ) (u v d : ℤ) :
      Unequal n u v d ↔ mass (high n (u+v) u d) ≠ mass (low n (u+v) u d) := by
    unfold Unequal high low
    rw [mass_original n u v (fun z => d < z),mass_original n u v (fun z => z ≤ d)]

  have central_sector (n : ℕ) (hn : 2 ≤ n) (u v d : ℤ) (h : u*(u+v) ≤ 0) :
      Unequal n u v d :=
    (original_iff n u v d).mpr (opposite_coefficients n hn (u+v) u d (by simpa [mul_comm] using h))

  let cutMass (n : ℕ) (u v d : ℤ) : ℕ :=
    ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

  let total (n : ℕ) := 2^(n+1) - 2*(n+1)

  let row (r : ℕ) (u v d : ℤ) : ℕ :=
    ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

  have mass_rows (n : ℕ) (u v d : ℤ) :
      cutMass n u v d = ∑ r ∈ range (n+1), row r u v d := by
    unfold cutMass entries row
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [← he, sum_filter]

  have mass_zero (u v d : ℤ) : cutMass 0 u v d = 0 := by simp [cutMass, entries]

  have mass_succ (n : ℕ) (u v d : ℤ) :
      cutMass (n+1) u v d = cutMass n u v d + row (n+1) u v d := by
    simp only [mass_rows, sum_range_succ _ (n+1)]

  let rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

  have full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
    have h := Nat.sum_range_choose (n+1)
    rw [sum_range_succ] at h
    have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
      have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
      rw [he,
        sum_insert (by simp), Nat.choose_zero_right]
    rw [hh,Nat.choose_self] at h
    omega

  have total_eq (n : ℕ) : cutMass n 0 0 0 = total n := by
    induction n with
    | zero => simp [mass_zero,total]
    | succ n ih =>
      rw [mass_succ, ih]
      have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
      rw [h]
      have h₁ := full_row n
      have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
      unfold total
      rw [pow_succ 2 (n+1),pow_succ 2 n]
      omega

  have complement (n : ℕ) (u v d : ℤ) :
      cutMass n u v d + cutMass n (-u) (-v) (-d-1) = total n := by
    rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    unfold row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
    split_ifs <;> omega

  have row_dominant (n : ℕ) (hn : 2 ≤ n) (u v d : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (slope : ((n:ℤ)-3)*v ≤ u) : cutMass n u v d ≠ cutMass n (-u) (-v) (-d-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change cutMass (k+1) u v d ≠ cutMass (k+1) (-u) (-v) (-d-1)
    have allmass : cutMass k u v d ≤ cutMass k 0 0 0 := by
      unfold cutMass
      apply sum_le_sum_of_subset
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,by simp⟩
    have gap : total (k+1) = 2*total k + 2*k := by
      have kpow : k+1 ≤ 2^k := Nat.lt_two_pow_self
      unfold total
      rw [pow_succ 2 (k+1),pow_succ 2 k]
      omega
    have comp := complement (k+1) u v d
    rw [mass_succ,gap,← total_eq] at comp
    rw [mass_succ]
    by_cases cut : d < u*((k:ℤ)+1)+v
    · have empty : row (k+1) u v d = 0 := by
        unfold row
        apply sum_eq_zero
        intro j hj
        obtain ⟨hj,_⟩ := mem_Ioc.mp hj
        have hjv : v*1 ≤ v*(j:ℤ) := mul_le_mul_of_nonneg_left (by omega) hv
        simp only [Nat.cast_add,Nat.cast_one]
        rw [if_neg (by omega)]
      rw [empty] at comp ⊢
      omega
    · have prior : cutMass k u v d = cutMass k 0 0 0 := by
        unfold cutMass
        congr 1
        apply filter_congr
        intro p hp
        obtain ⟨box,_,hk⟩ := mem_filter.mp hp
        have hr := mem_range.mp (mem_product.mp box).1
        have h₁ : u*(p.1:ℤ) ≤ u*k := mul_le_mul_of_nonneg_left (by omega) hu
        have h₂ : v*(p.2:ℤ) ≤ v*(k-1) := mul_le_mul_of_nonneg_left (by omega) hv
        push_cast at slope
        simp only [zero_mul,zero_add,le_refl,iff_true]
        nlinarith
      have head : k+1 ≤ row (k+1) u v d := by
        unfold row
        have hj : 1 ∈ Ioc 0 (k+1-1) := mem_Ioc.mpr ⟨by decide,by omega⟩
        have hh := single_le_sum (f := fun j : ℕ => if u*((k+1:ℕ):ℤ)+v*j ≤ d then (k+1).choose j else 0)
          (fun _ _ => Nat.zero_le _) hj
        simpa only [Nat.cast_one,mul_one, Nat.cast_add, if_pos (by omega : u*((k:ℤ)+1)+v ≤ d),
          Nat.choose_one_right] using hh
      rw [prior] at comp ⊢
      omega

  have clamp_threshold {n : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hau : a ≤ 2*(n:ℤ)) (hbu : b ≤ 2*(n:ℤ)) (d : ℤ) :
      ∃ t : ℤ, |t| ≤ 4*(n:ℤ)^2+1 ∧ (Unequal n a b d ↔ Unequal n a b t) := by
    let M := 4*(n:ℤ)^2
    let t := max (-1) (min M d)
    have hm : 0 ≤ M := by dsimp [M]; positivity
    have ht : |t| ≤ M+1 := by rw [abs_le]; dsimp [t]; omega
    have rng (p : (ℕ × ℕ)) (hp : p ∈ entries n) : 0 ≤ a*(p.1:ℤ)+b*p.2 ∧ a*(p.1:ℤ)+b*p.2 ≤ M := by
      obtain ⟨_,hk,hr⟩ := mem_entries.mp hp
      have h₁ : a*(p.1:ℤ) ≤ (2*(n:ℤ))*n := mul_le_mul hau (by exact_mod_cast hr) (by positivity) (by positivity)
      have h₂ : b*(p.2:ℤ) ≤ (2*(n:ℤ))*n := mul_le_mul hbu (by omega) (by positivity) (by positivity)
      exact ⟨by positivity, by dsimp [M]; nlinarith⟩
    have eqb (p : (ℕ × ℕ)) (hp : p ∈ entries n) : a*(p.1:ℤ)+b*p.2 ≤ d ↔ a*(p.1:ℤ)+b*p.2 ≤ t := by
      have := rng p hp
      dsimp [t]
      omega
    have hi : (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2) =
        (entries n).filter (fun p => t < a*(p.1:ℤ)+b*p.2) :=
      filter_congr fun p hp => by have := eqb p hp; omega
    have lo := filter_congr (s := entries n) (fun p hp => eqb p hp)
    exact ⟨t,ht,by unfold Unequal; rw [hi,lo]⟩

  have normalize (n : ℕ) (hn : 2 ≤ n)
      (pos : ∀ a b t : ℤ, 0 < a → 0 ≤ b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) →
        |t| ≤ 4*(n:ℤ)^2+1 → Unequal n a b t)
      (u v d : ℤ) (hu : |u| ≤ 2*(n:ℤ)) (hv : |v| ≤ 2*(n:ℤ)) : Unequal n u v d := by
    have pos' (a b t : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hau : a ≤ 2*(n:ℤ)) (hbu : b ≤ 2*(n:ℤ)) :
        mass (high n (a+b) a t) ≠ mass (low n (a+b) a t) := by
      obtain ⟨s,hs,he⟩ := clamp_threshold ha.le hb hau hbu t
      exact (original_iff ..).mp (he.mpr (pos a b s ha hb hau hbu hs))
    have liftPos (A B t : ℤ) (ha : 0 < A) (hb : 0 < B) (hB : B ≤ 2*(n:ℤ))
        (hD : |A-B| ≤ 2*(n:ℤ)) : mass (high n A B t) ≠ mass (low n A B t) := by
      rw [abs_le] at hD
      rcases le_total B A with ord | ord
      · simpa only [show B+(A-B)=A by omega] using pos' B (A-B) t hb (by omega) hB (by omega)
      · apply (swap_unequal n A B t).mpr
        simpa only [show A+(B-A)=B by omega] using pos' A (B-A) t ha (by omega) (by omega) (by omega)
    by_cases hc : u*(u+v) ≤ 0
    · exact central_sector n hn u v d hc
    · apply (original_iff ..).mpr
      rw [abs_le] at hu hv
      rcases mul_pos_iff.mp (lt_of_not_ge hc) with hp | hp
      · exact liftPos _ _ _ hp.2 hp.1 hu.2 (by rw [abs_le]; omega)
      · apply (neg_unequal n (u+v) u d).mpr
        exact liftPos _ _ _ (by omega) (by omega) (by omega) (by rw [abs_le]; omega)

  let wt (p : ℕ × ℕ) := p.1.choose p.2
  let weightOf (s : Finset (ℕ × ℕ)) := ∑ p ∈ s, wt p
  let tailCols (t J : ℕ) := (entries t).filter (fun p => J ≤ p.2)
  let upper (t : ℕ) (a b d : ℤ) := (entries t).filter (fun p => d < a*(p.1:ℤ)+b*p.2)

  have entry_iff {t : ℕ} {p : ℕ × ℕ} :
      p ∈ entries t ↔ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
    simp only [entries,mem_filter,mem_product,mem_range]
    omega

  have wt_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) : weightOf s ≤ weightOf t :=
    sum_le_sum_of_subset h

  have prefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) :=
    sum_Ioc_succ_top (by omega) _

  have column_total (t j : ℕ) (hj : 0 < j) (hjt : j ≤ t) :
      weightOf ((entries t).filter (fun p => p.2 = j)) + 1 = (t+1).choose (j+1) := by
    have he : weightOf ((entries t).filter (fun p => p.2 = j)) = ∑ r ∈ Ioc j t, r.choose j := by
      unfold weightOf
      apply sum_nbij' Prod.fst (fun r => (r,j))
      · intro p hp
        obtain ⟨he,hy⟩ := mem_filter.mp hp
        obtain ⟨_,_,_⟩ := entry_iff.mp he
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro r hr
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
        exact mem_filter.mpr ⟨entry_iff.mpr ⟨hi,hj,lo⟩,rfl⟩
      · intro p hp
        exact Prod.ext rfl (mem_filter.mp hp).2.symm
      · intro _ _; rfl
      · intro p hp; simp [wt,(mem_filter.mp hp).2]
    rw [he, ← Nat.sum_Icc_choose t j]
    have hset : Icc j t = insert j (Ioc j t) := by
      ext r; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
    rw [hset,sum_insert (by simp),Nat.choose_self,add_comm]

  /- Hockey-stick identity for comparison with a fixed column in every earlier row. -/
  have tail_prefix (t k : ℕ) (hk : k < t) :
      weightOf (tailCols t (t-k)) + k = rowPrefix (t+1) k := by
    induction k with
    | zero =>
      have he : tailCols t (t-0) = ∅ := by
        ext p; simp only [tailCols,mem_filter,entry_iff,notMem_empty,iff_false]; omega
      rw [he]; simp [weightOf,rowPrefix]
    | succ k ih =>
      let j := t-(k+1)
      have he : weightOf (tailCols t j) = weightOf (tailCols t (t-k)) +
          weightOf ((entries t).filter (fun p => p.2=j)) := by
        unfold weightOf tailCols
        simp only [sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        dsimp [j]
        split_ifs <;> omega
      have col := column_total t j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have sym : (t+1).choose (j+1) = (t+1).choose (k+1) :=
        Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
      specialize ih (by omega)
      rw [sym] at col
      rw [prefix_step]
      change weightOf (tailCols t j) + (k+1) = _
      omega

  have prefix_pascal (t k : ℕ) :
      rowPrefix (t+1) (k+1) = rowPrefix t (k+1) + rowPrefix t k + 1 := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step (t+1),ih,prefix_step t (k+1),Nat.choose_succ_succ]
      have e := prefix_step t k
      simp only [Nat.succ_eq_add_one]
      omega

  have double_choose (t j : ℕ) (h : 3*j+2 ≤ t) :
      2*t.choose j ≤ t.choose (j+1) := by
    refine Nat.le_of_mul_le_mul_right (c := j+1) ?_ (by omega)
    rw [Nat.choose_succ_right_eq]
    have := Nat.mul_le_mul_left (t.choose j) (show 2*(j+1) ≤ t-j by omega)
    rwa [show 2*t.choose j*(j+1) = t.choose j*(2*(j+1)) by ring]

  have prefix_bound (t k : ℕ) (h : 3*k ≤ t) :
      rowPrefix t k + 1 ≤ 2*t.choose k := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step]
      specialize ih (by omega)
      have := double_choose t k (by omega)
      omega

  have two_rows_bound (t k : ℕ) (hk : 3*k ≤ t) :
      rowPrefix (t+1) k ≤ rowPrefix t (k+1) := by
    cases k with
    | zero => simp [rowPrefix]
    | succ k =>
      rw [prefix_pascal,prefix_step t (k+1)]
      have h₁ := prefix_bound t k (by omega)
      have h₂ := double_choose t k (by omega)
      have h₃ : t.choose (k+1) ≤ t.choose (k+1+1) := by
        refine Nat.le_of_mul_le_mul_right (c := k+1+1) ?_ (by omega)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      omega



  have upper_eq (n : ℕ) (a b d : ℤ) :
      weightOf (upper n a b d) = cutMass n (-a) (-b) (-d-1) := by
    unfold weightOf upper cutMass wt
    congr 1
    apply filter_congr
    intro p _
    simp only [neg_mul]
    omega

  have cut_prefix (t : ℕ) (a b d : ℤ) (hb : 0 < b) :
      ∃ k ≤ t, row (t+1) a b d = rowPrefix (t+1) k ∧
        (0 < k → a*((t:ℤ)+1)+b*k ≤ d) := by
    let s := (Ioc 0 t).filter (fun j : ℕ => a*((t:ℤ)+1)+b*j ≤ d)
    have hr : row (t+1) a b d = ∑ j ∈ s, (t+1).choose j := by
      simp [row,s,sum_filter]
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have hkm : k ∈ s := max'_mem .. 
      obtain ⟨hi,hd⟩ := mem_filter.mp hkm
      obtain ⟨_,hkt⟩ := mem_Ioc.mp hi
      have es : s = Ioc 0 k := by
        ext j
        constructor
        · intro hj
          exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
        · intro hj
          have hp := mem_Ioc.mp hj
          have hm : b*(j:ℤ) ≤ b*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hb.le
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1,hp.2.trans hkt⟩,by omega⟩
      exact ⟨k,hkt,by simpa only [es,rowPrefix] using hr,fun _ => hd⟩
    · have e := not_nonempty_iff_eq_empty.mp hs
      exact ⟨0,Nat.zero_le _,by simp [hr,e,rowPrefix],by omega⟩

  have balance_gap {t k : ℕ} (a b d : ℤ) (hr : row (t+1) a b d = rowPrefix (t+1) k)
      (eq : cutMass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      rowPrefix (t+1) k = weightOf (upper t a b d) + t := by
    have gap : total (t+1) = 2*total t + 2*t := by
      have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
      unfold total
      rw [pow_succ 2 (t+1),pow_succ 2 t]
      omega
    have cn := complement (t+1) a b d
    have ct := complement t a b d
    rw [upper_eq] at eq ⊢
    rw [← eq,mass_succ,hr,gap] at cn
    omega

  have earlier_anchor {t k : ℕ} (hk : k < t) (a b d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (bal : rowPrefix (t+1) k = weightOf (upper t a b d) + t) :
      d < a*(t:ℤ)+b*((t:ℤ)-k-1) := by
    by_contra! hd
    let U := upper t a b d
    let C := tailCols t (t-k)
    have hsub : U ⊆ C := by
      intro p hp
      obtain ⟨he,hu⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨he,?_⟩
      obtain ⟨hr,_,_⟩ := entry_iff.mp he
      by_contra! he'
      have h₁ : a*(p.1:ℤ) ≤ a*t := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) ha
      have h₂ : b*(p.2:ℤ) ≤ b*((t:ℤ)-k-1) := mul_le_mul_of_nonneg_left (by omega) hb
      omega
    have gap := tail_prefix t k hk
    change weightOf C + k = _ at gap
    change _ = weightOf U + t at bal
    by_cases hrev : C ⊆ U
    · have := wt_mono hrev
      omega
    · obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hrev
      have ins : insert p U ⊆ C := insert_subset hp hsub
      have hi := wt_mono ins
      have hsum : weightOf (insert p U) = wt p + weightOf U := by
        unfold weightOf; rw [sum_insert hp']
      rw [hsum] at hi
      obtain ⟨he,hj⟩ := mem_filter.mp hp
      obtain ⟨hr,hj',hjlt⟩ := entry_iff.mp he
      have hwt : p.1 ≤ wt p := entry_lower _ _ hj' hjlt
      omega

  have penultimate_bound {t k : ℕ} (hk : k+1 < t) (a b d : ℤ) (hb : 0 ≤ b)
      (hcut : d < a*(t:ℤ)+b*((t:ℤ)-k-1)) :
      rowPrefix t (k+1) ≤ weightOf (upper t a b d) := by
    let f (j : ℕ) : ℕ × ℕ := (t,t-j)
    have sub : (Ioc 0 (k+1)).image f ⊆ upper t a b d := by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨hjpos,hjle⟩ := mem_Ioc.mp hj
      have hle : b*((t:ℤ)-k-1) ≤ b*((t-j:ℕ):ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) hb
      exact mem_filter.mpr ⟨entry_iff.mpr ⟨le_rfl,by dsimp [f]; omega,by dsimp [f]; omega⟩,
        by dsimp [f]; omega⟩
    have e : weightOf ((Ioc 0 (k+1)).image f) = rowPrefix t (k+1) := by
      unfold weightOf rowPrefix
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        change t.choose (t-j) = t.choose j
        exact Nat.choose_symm (by have := mem_Ioc.mp hj; omega)
      · intro j hj l hl hh
        have eq : t-j = t-l := congrArg Prod.snd hh
        have := mem_Ioc.mp hj
        have := mem_Ioc.mp hl
        omega
    exact e ▸ wt_mono sub



  /- A hypothetical balanced positive cut must satisfy both bounds on its last-row prefix. -/
  have balanced_locus (t : ℕ) (ht : 3 ≤ t) (a b d : ℤ) (ha : 0 < a) (hb : 0 < b)
      (bal : cutMass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      ∃ k : ℕ, t < 3*k ∧ k < t ∧ a*((t:ℤ)+1)+b*k ≤ d ∧
        d < a*(t:ℤ)+b*((t:ℤ)-k-1) ∧ rowPrefix (t+1) k = weightOf (upper t a b d)+t := by
    obtain ⟨k,hkt,hr,hd⟩ := cut_prefix t a b d hb
    have gap := balance_gap a b d hr bal
    have hk0 : 0 < k := by
      by_contra! hz
      have : k=0 := by omega
      simp [this,rowPrefix] at gap
      omega
    have hk : k < t := by
      by_contra! he
      have eqk : k=t := by omega
      have hprev := complement t a b d
      have htot : total t + 2*(t+1) = 2^(t+1) := by
        have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
        unfold total; rw [pow_succ]; omega
      rw [eqk,upper_eq] at gap
      have hrow := full_row t
      omega
    have hc := earlier_anchor hk a b d ha.le hb.le gap
    refine ⟨k,?_,hk,hd hk0,hc,gap⟩
    by_contra! hsmall
    have h₁ := two_rows_bound t k hsmall
    have h₂ := penultimate_bound (show k+1<t by omega) a b d hb.le hc
    omega

  have three_row_slope (n : ℕ) (hn : 4 ≤ n) (a b d : ℤ) (ha : 0 < a) (hb : 0 < b)
      (h : ((n:ℤ)-6)*b ≤ 3*a) :
      (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
        ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    intro eq
    obtain ⟨k,hl,_,hd,hc,_⟩ := balanced_locus t (by omega) a b d ha hb eq.symm
    have hv : b*((t:ℤ)+1) ≤ b*(3*k) := mul_le_mul_of_nonneg_left (by omega) hb.le
    push_cast at h
    nlinarith



  let capSet (R q : ℕ) := (entries R).filter (fun p => q ≤ p.2 ∧ p.1+(p.2-q) ≤ R)
  let baseline (n m q : ℕ) := (entries n).filter (fun p => p.2 < q ∧ p.1+p.2 ≤ 2*m+(q-1))
  let lowerSet (n : ℕ) (a b d : ℤ) := (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d)

  have choose_decrease (r q : ℕ) (h : r ≤ 2*q+1) : r.choose (q+1) ≤ r.choose q := by
    apply Nat.le_of_mul_le_mul_right (c:=q+1) _ (by omega)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

  /- Bound all additions to the right of the reference column by one binomial coefficient. -/
  have cap_bound (R q : ℕ) (hq : 0 < q) (h : R ≤ 2*q) :
      weightOf (capSet R q) ≤ (R+2).choose (q+2) := by
    induction R generalizing q with
    | zero =>
      have he : capSet 0 q = ∅ := by
        ext p; simp only [capSet,mem_filter,entry_iff,notMem_empty,iff_false]; omega
      simp [he,weightOf]
    | succ R ih =>
      by_cases hk : q ≤ R+1
      · have split : weightOf (capSet (R+1) q) =
            weightOf ((entries (R+1)).filter (fun p => p.2=q)) + weightOf (capSet R (q+1)) := by
          have lift : capSet R (q+1) = (entries (R+1)).filter
              (fun p => q+1 ≤ p.2 ∧ p.1+(p.2-(q+1)) ≤ R) := by
            ext p; simp only [capSet,mem_filter,entry_iff]; omega
          rw [lift]
          simp only [capSet,weightOf,sum_filter,←sum_add_distrib]
          apply sum_congr rfl
          intro p hp
          have hr := (entry_iff.mp hp).1
          split_ifs <;> omega
        have col := column_total (R+1) q hq hk
        have rest := ih (q+1) (by omega) (by omega)
        have dec := choose_decrease (R+2) (q+2) (by omega)
        have step := Nat.choose_succ_succ (R+2) (q+1)
        simp only [Nat.succ_eq_add_one] at step ⊢
        rw [split]
        change weightOf _ + 1 = (R+2).choose (q+1) at col
        change weightOf _ ≤ (R+2).choose (q+3) at rest
        change (R+2).choose (q+3) ≤ (R+2).choose (q+2) at dec
        change (R+3).choose (q+2) = (R+2).choose (q+1) + (R+2).choose (q+2) at step
        change _ ≤ (R+3).choose (q+2)
        omega
      · have he : capSet (R+1) q = ∅ := by
          ext p; simp only [capSet,mem_filter,entry_iff,notMem_empty,iff_false]; omega
        rw [he]; simp [weightOf]

  have total_add (n : ℕ) : weightOf (entries n) + 2*(n+1) = 2^(n+1) := by
    have he : cutMass n 0 0 0 = weightOf (entries n) := by simp [cutMass,weightOf,wt]
    rw [←he,total_eq]
    have hp : n+1 ≤ 2^n := Nat.lt_two_pow_self
    unfold total; rw [pow_succ]; omega

  have half_row (m : ℕ) : rowPrefix (2*m+1) m + 1 = 2^(2*m) := by
    have e : range (m+1) = insert 0 (Ioc 0 m) := by ext j; simp
    have h := Nat.sum_range_choose_halfway m
    rw [e,sum_insert (by simp),Nat.choose_zero_right] at h
    rw [pow_mul]
    simpa [rowPrefix,add_comm] using h

  have base_even (m : ℕ) (hm : 2 ≤ m) :
      2*weightOf (baseline (2*m) m m) + 2*m = weightOf (entries (2*m)) := by
    have account : weightOf (baseline (2*m) m m) + weightOf (tailCols (2*m) m) = weightOf (entries (2*m)) := by
      simp only [baseline,tailCols,weightOf,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have := (entry_iff.mp hp).1
      split_ifs <;> omega
    have c := tail_prefix (2*m) m (by omega)
    rw [show 2*m-m=m by omega] at c
    have ht := total_add (2*m)
    rw [pow_succ] at ht
    have := half_row m
    omega

  have base_odd (m : ℕ) (hm : 2 ≤ m) :
      2*weightOf (baseline (2*m+1) m (m+1)) + 2*(m+1) = weightOf (entries (2*m+1)) := by
    let n := 2*m+1
    let P : ℕ × ℕ := (n,m)
    have hP : P ∈ entries n := entry_iff.mpr ⟨le_rfl,by dsimp [P]; omega,by dsimp [P,n]; omega⟩
    have corner : {P} = (entries n).filter (fun p => p=P) := by
      ext p; simp only [mem_singleton,mem_filter]; exact ⟨fun e => ⟨e ▸ hP,e⟩,And.right⟩
    have account : weightOf (baseline n m (m+1)) + weightOf (tailCols n (m+1)) + wt P = weightOf (entries n) := by
      have s : wt P = weightOf {P} := by simp [weightOf]
      rw [s,corner]
      simp only [baseline,tailCols,weightOf,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have hr := (entry_iff.mp hp).1
      have e : p=P ↔ p.1=n ∧ p.2=m := Prod.ext_iff
      simp only [e]
      dsimp [n] at hr ⊢
      split_ifs <;> omega
    have c := tail_prefix n m (by dsimp [n]; omega)
    rw [show n-m=m+1 by dsimp [n]; omega] at c
    have half := half_row m
    change rowPrefix n m + 1 = _ at half
    have ht := total_add n
    rw [pow_succ] at ht
    have hz : 2^n = 2^(2*m)*2 := pow_succ 2 (2*m)
    have hrow : rowPrefix (n+1) m + wt P = 2^n-1 := by
      obtain ⟨j,hj⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
      have pas := prefix_pascal n j
      have st := prefix_step n j
      rw [←hj] at st pas
      change rowPrefix (n+1) m + n.choose m = _
      omega
    change 2*weightOf (baseline n m (m+1)) + 2*(m+1) = weightOf (entries n)
    dsimp only [n] at ht
    change weightOf (entries n) + 2*((2*m+1)+1) = 2^n*2 at ht
    omega



  have wt_union_le (s t : Finset (ℕ × ℕ)) : weightOf (s ∪ t) ≤ weightOf s + weightOf t := by
    classical
    have h : weightOf (s ∪ t) + weightOf (s ∩ t) = weightOf s + weightOf t := Finset.sum_union_inter
  
    omega

  have diagonal_sector_aux (m n q : ℕ) (hm : 2 ≤ m)
      (e : (n=2*m ∧ q=m) ∨ (n=2*m+1 ∧ q=m+1)) (a b d : ℤ) (ha : 0 < a) (hb : a ≤ b) :
      weightOf (upper n a b d) ≠ weightOf (lowerSet n a b d) := by
    let L := baseline n m q
    let D := lowerSet n a b d
    let P : ℕ × ℕ := (2*m,q-1)
    have hq : 0 < q := by omega
    have hP : P ∈ L := by
      apply mem_filter.mpr
      constructor
      · apply entry_iff.mpr; dsimp [P]; omega
      · dsimp [P]; omega
    have bg : 2*weightOf L + 2*q = weightOf (entries n) := by
      rcases e with ⟨hn,hq'⟩ | ⟨hn,hq'⟩
      · simpa only [L,hn,hq'] using base_even m hm
      · simpa only [L,hn,hq'] using base_odd m hm
    have both : weightOf (upper n a b d) + weightOf D = weightOf (entries n) := by
      simp only [D,upper,lowerSet,weightOf,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      split_ifs <;> omega
    intro eq
    change weightOf (upper n a b d) = weightOf D at eq
    by_cases hp : P ∈ D
    · have incl : L ⊆ D := by
        intro p hx
        obtain ⟨he,hk,hs⟩ := mem_filter.mp hx
        obtain ⟨_,hcmp⟩ := mem_filter.mp hp
        have hs' : a*((p.1:ℤ)+p.2) ≤ a*((P.1:ℤ)+P.2) :=
          mul_le_mul_of_nonneg_left (by dsimp [P]; omega) ha.le
        have hk' : (b-a)*(p.2:ℤ) ≤ (b-a)*P.2 :=
          mul_le_mul_of_nonneg_left (by dsimp [P]; omega) (by omega)
        exact mem_filter.mpr ⟨he,by nlinarith⟩
      by_cases rev : D ⊆ L
      · have := wt_mono rev
        omega
      · obtain ⟨p,hin,hout⟩ := Finset.not_subset.mp rev
        have he := (mem_filter.mp hin).1
        obtain ⟨hr,hlo,hlt⟩ := entry_iff.mp he
        have large : q < p.1 := by
          by_contra! small
          apply hout
          apply mem_filter.mpr
          exact ⟨he,by omega,by omega⟩
        have hw : p.1 ≤ wt p := entry_lower _ _ hlo hlt
        have ins := wt_mono (show insert p L ⊆ D from insert_subset hin incl)
        have add : weightOf (insert p L) = wt p + weightOf L := by unfold weightOf; rw [sum_insert hout]
        rw [add] at ins
        omega
    · have miss : d < a*(P.1:ℤ)+b*P.2 := by
        by_contra! hx
        exact hp (mem_filter.mpr ⟨(mem_filter.mp hP).1,hx⟩)
      let G := capSet (2*m-2) q
      have sub : D ⊆ (L.erase P) ∪ G := by
        intro p hin
        obtain ⟨he,hval⟩ := mem_filter.mp hin
        by_cases hl : p ∈ L
        · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨by rintro rfl; exact hp hin,hl⟩))
        · apply mem_union.mpr
          right
          obtain ⟨hr,hlo,hlt⟩ := entry_iff.mp he
          have hcol : q ≤ p.2 := by
            by_contra! hk
            have far : 2*m+(q-1) < p.1+p.2 := by
              by_contra! le
              exact hl (mem_filter.mpr ⟨he,hk,le⟩)
            have eqc : p.2=P.2 := by dsimp [P]; omega
            have hrow : a*(P.1:ℤ) ≤ a*(p.1:ℤ) :=
              mul_le_mul_of_nonneg_left (by dsimp [P]; omega) ha.le
            rw [eqc] at hval
            omega
          have hk' : (b-a)*(P.2:ℤ) ≤ (b-a)*p.2 :=
            mul_le_mul_of_nonneg_left (by dsimp [P]; omega) (by omega)
          have hlt' : (p.1:ℤ)+p.2 < (P.1:ℤ)+P.2 := by
            by_contra! ge
            have hm' := mul_le_mul_of_nonneg_left ge ha.le
            nlinarith
          have hs : p.1+(p.2-q) ≤ 2*m-2 := by dsimp [P] at hlt'; omega
          exact mem_filter.mpr ⟨entry_iff.mpr ⟨by omega,hlo,hlt⟩,hcol,hs⟩
      have bound := cap_bound (2*m-2) q hq (by omega)
      rw [show 2*m-2+2=2*m by omega] at bound
      have c : (2*m).choose (q+2) ≤ wt P := by
        change _ ≤ (2*m).choose (q-1)
        rcases e with ⟨_,hq'⟩ | ⟨_,hq'⟩
        · rw [hq', Nat.choose_symm_of_eq_add (show 2*m=(m-1)+(m+1) by omega)]
          exact choose_decrease _ (m+1) (by omega)
        · simp only [hq',Nat.add_sub_cancel]
          exact (choose_decrease _ (m+1+1) (by omega)).trans
            ((choose_decrease _ (m+1) (by omega)).trans (choose_decrease _ m (by omega)))
      have wbound : weightOf G ≤ wt P := bound.trans c
      have shrink : weightOf (L.erase P) + wt P = weightOf L := L.sum_erase_add wt hP
      have hsub := wt_mono sub
      have hun := wt_union_le (L.erase P) G
      omega

  /- Both parities, uniformly in the integer threshold. -/
  have column_dominant (n : ℕ) (hn : 4 ≤ n) (a b d : ℤ) (ha : 0 < a) (hb : a ≤ b) :
      (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
        ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
    let m := n/2
    have hm : 2 ≤ m := by dsimp [m]; omega
    rcases (show n=2*m ∨ n=2*m+1 by dsimp [m]; omega) with h | h
    · exact diagonal_sector_aux m n m hm (Or.inl ⟨h,rfl⟩) a b d ha hb
    · exact diagonal_sector_aux m n (m+1) hm (Or.inr ⟨h,rfl⟩) a b d ha hb



  /- Telescoping adjacent ratios bound a whole prefix using its last coefficient. -/
  have ratio_prefix (t k : ℕ) (hk : k ≤ t) :
      ((t:ℤ)-2*k-1) * (∑ j ∈ range k, (t.choose j : ℤ)) ≤
        ((k:ℤ)+1)*t.choose k := by
    have bound (i : ℕ) (hi : i ≤ k) :
        ((t:ℤ)-2*k-1)*(∑ j ∈ range i, (t.choose j : ℤ)) ≤ ((k:ℤ)+1)*t.choose i := by
      induction i with
      | zero => simp; omega
      | succ i ih =>
        specialize ih (by omega)
        have adj := Nat.choose_succ_right_eq t i
        have hsub : i ≤ t := by omega
        have adj' : ((i:ℤ)+1)*t.choose (i+1) = ((t:ℤ)-i)*t.choose i := by
          have hcast := congrArg (fun z : ℕ => (z:ℤ)) adj
          push_cast [Nat.cast_sub hsub] at hcast
          linarith
        have l : ((t:ℤ)-k)*t.choose i ≤ ((t:ℤ)-i)*t.choose i :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have r : ((i:ℤ)+1)*t.choose (i+1) ≤ ((k:ℤ)+1)*t.choose (i+1) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        rw [sum_range_succ]
        change _ ≤ ((k:ℤ)+1)*t.choose (i+1)
        linarith only [ih,l,r,adj']
    exact bound k le_rfl

  have prefix_row_identity (t k : ℕ) (hk : 0 < k) :
      rowPrefix (t+1) k = rowPrefix t k + ∑ j ∈ range k, t.choose j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have he : range (j+1) = insert 0 (Ioc 0 j) := by ext i; simp
    rw [prefix_pascal,he,sum_insert (by simp),Nat.choose_zero_right]
    simp only [rowPrefix,Nat.succ_eq_add_one]
    omega

  have balanced_parity_gap (n : ℕ) (hn : 4 ≤ n) (a b d : ℤ) (ha : 0 < a) (hb : 0 < b)
      (eq : (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) =
        ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2) :
      ∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a < z*b ∧ z^2+4*n*z < (n:ℤ)^2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    obtain ⟨k,large,hkt,low,high,gap⟩ := balanced_locus t (by omega) a b d ha hb eq.symm
    let N : ℤ := (t:ℤ)+1
    let X : ℤ := (t:ℤ)-k
    let Y : ℤ := (k:ℤ)+1
    let Z := X-Y
    let S : ℤ := ∑ j ∈ range k, (t.choose j : ℤ)
    have hab : a < Z*b := by dsimp [Z,X,Y]; linarith only [low,high]
    have hZ : 0 < Z := by
      by_contra! hz
      have := mul_nonpos_of_nonpos_of_nonneg hz hb.le
      omega
    have hY : 0 < Y := by dsimp [Y]; omega
    have hN : 0 < N := by dsimp [N]; omega
    have hu := penultimate_bound (show k+1<t by dsimp [Z,X,Y] at hZ; omega) a b d hb.le high
    rw [prefix_step] at hu
    rw [prefix_row_identity _ _ (by omega)] at gap
    have less : (t.choose (k+1):ℤ) < S := by
      dsimp [S]
      exact_mod_cast (show t.choose (k+1) < ∑ j ∈ range k, t.choose j by omega)
    have bnd : Z*S ≤ Y*t.choose k := by
      have sub : Z=(t:ℤ)-2*k-1 := by dsimp [Z,X,Y]; ring
      rw [sub]
      exact ratio_prefix t k hkt.le
    have adj : Y*t.choose (k+1) = X*t.choose k := by
      have hs := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq t k)
      push_cast [Nat.cast_sub hkt.le] at hs
      dsimp [Y,X]; linarith
    have lt₁ := (mul_lt_mul_of_pos_left less hZ).trans_le bnd
    have lt₂ := mul_lt_mul_of_pos_left lt₁ hY
    have lt₃ : Z*X*(t.choose k:ℤ) < Y^2*(t.choose k:ℤ) := by
      calc
        _ = Z*(X*t.choose k) := by ring
        _ = Z*(Y*t.choose (k+1)) := by rw [adj]
        _ = Y*(Z*t.choose (k+1)) := by ring
        _ < Y*(Y*t.choose k) := lt₂
        _ = _ := by ring
    have coeff : Z*X < Y^2 := by
      by_contra! hz
      have := mul_le_mul_of_nonneg_right hz (show 0 ≤ (t.choose k:ℤ) by positivity)
      omega
    have square : Z^2+4*N*Z < N^2 := by dsimp [Z,X,Y,N] at coeff ⊢; nlinarith only [coeff]
    refine ⟨Z,hZ,?_,hab,?_⟩
    · dsimp [Z,X,Y]; omega
    · simpa only [N,Nat.cast_succ] using square


  intro evenCase oddCase n hn u v d hu hv _
  apply normalize n (by omega) _ u v d hu hv
  intro a b t ha hb hau hbu ht
  by_cases zero : b=0
  · subst b
    unfold Unequal
    have hf : (entries n).filter (fun p => t < a*(p.1:ℤ)+0*p.2) =
        (entries n).filter (fun p => (-a)*(p.1:ℤ)+(-0:ℤ)*p.2 ≤ -t-1) := by
      apply filter_congr
      intro p _
      simp only [neg_mul,zero_mul,add_zero,neg_zero]
      omega
    rw [hf]
    exact (row_dominant n (by omega) a 0 t ha.le le_rfl (by simp; omega)).symm
  have bp : 0 < b := by omega
  by_cases finiteSize : n ≤ 300
  · by_cases col : a ≤ b
    · exact column_dominant n (by omega) a b t ha col
    · intro bal
      obtain ⟨z,_,_,hg,hq⟩ := balanced_parity_gap n (by omega) a b t ha bp bal
      have hz : 4*z < n := by
        by_contra! no
        have mu := mul_le_mul_of_nonneg_left no (show 0 ≤ (n:ℤ) by positivity)
        nlinarith only [mu,hq,sq_nonneg z]
      have hzb := mul_lt_mul_of_pos_right hz bp
      exact finite_slice n (by omega) finiteSize a b t (by omega) bp (by nlinarith only [hg,hzb]) bal
  by_cases ray : 2*a=3*b
  · exact cut_ratio_three_two n (by omega) a b t bp ray
  by_cases col : a ≤ b
  · exact column_dominant n (by omega) a b t ha col
  by_cases gap : ∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2
  · obtain ⟨z,hz,hpar,hg,hq⟩ := gap
    have sqgap := mul_pos (sub_pos.mpr hg) (show 0 < z*b+a by positivity)
    have npos : 0 < (n:ℤ) := by omega
    have lingap := mul_pos (show 0 < 4*(n:ℤ)*b by positivity) (sub_pos.mpr hg)
    have bound := mul_lt_mul_of_pos_right hq (sq_pos_of_pos bp)
    have quadratic : a^2 + 4*n*a*b < ((n:ℤ)*b)^2 := by
      nlinarith only [sqgap,lingap,bound]
    rcases (show n%2=0 ∨ n%2=1 by omega) with hp | hp
    · exact evenCase n (by omega) hp a b t ha bp hau hbu ht ray (by omega) quadratic ⟨z,hz,hpar,hg,hq⟩
    · exact oddCase n (by omega) hp a b t ha bp hau hbu ht ray (by omega) quadratic ⟨z,hz,hpar,hg,hq⟩
  · intro bal
    exact gap (balanced_parity_gap n (by omega) a b t ha bp bal)
end OMA.R_mse_4815847_R1_H2_R2
