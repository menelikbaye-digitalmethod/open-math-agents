import OMAStatements.S_oeis_a358359

/-!
# Every positive multiplicity in A358359

Write L_j for the Lucas numbers and q for the reciprocal of the golden ratio. For s = 4c and any even t at least 4s + 16, the interval [N q^m, (N+1) q^m) for N = L_t + L_s contains a positive integer exactly when m is one of 2, 4, ..., 2c. The Lucas formula locates the interval relative to an integer, and strict bounds on powers of q settle both endpoints. Projection onto m counts exactly c pairs. Taking arbitrarily large t gives infinitely many such N.

Source: https://oeis.org/A358359
-/

-- Credit: @KoaOkano

namespace A358359Proof
open OMA.S_oeis_a358359

noncomputable def q : ℝ := r-1

theorem r_sq : r^2 = r+1 := by
  unfold r
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem r_bounds : (8:ℝ)/5 < r ∧ r < 5/3 := by
  unfold r
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5), Real.sqrt_nonneg 5]

theorem rq : r*q=1 := by unfold q; nlinarith [r_sq]
theorem q_bounds : (3:ℝ)/5 < q ∧ q < 5/8 := by
  constructor
  · unfold q; linarith [r_bounds.1]
  · nlinarith [rq, r_bounds.1, show 0<q by unfold q; linarith [r_bounds.1],
      mul_pos (sub_pos.mpr r_bounds.1) (show 0<q by unfold q; linarith [r_bounds.1])]
theorem qpos : 0 < q := by linarith [q_bounds.1]
theorem qlt : q < 1 := by linarith [q_bounds.2]
theorem q_sq : q^2+q=1 := by unfold q; nlinarith [r_sq]

theorem rq_pow (n : ℕ) : r^n*q^n=1 := by rw [← mul_pow, rq, one_pow]

theorem qmono {i j : ℕ} (h : i ≤ j) : q^j ≤ q^i :=
  pow_le_pow_of_le_one (le_of_lt qpos) (le_of_lt qlt) h

theorem qb1 {n : ℕ} (h : 1≤n) : q^n < 5/8 :=
  (qmono h).trans_lt (by simpa using q_bounds.2)
theorem qb2 {n : ℕ} (h : 2≤n) : q^n < 2/5 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 2
  have := qmono h
  linarith
theorem qb3 {n : ℕ} (h : 3≤n) : q^n < 1/4 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 3
  have := qmono h
  linarith
theorem qb4 {n : ℕ} (h : 4≤n) : q^n < 4/25 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 4
  have := qmono h
  linarith
theorem qb9 {n : ℕ} (h : 9≤n) : q^n < 1/64 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 9
  have := qmono h
  linarith

/-- Lucas numbers, starting with 2 and 1. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => luc (n+1) + luc n

theorem luc_real : ∀ n : ℕ, (luc n : ℝ)=r^n+(-q)^n
  | 0 => by norm_num [luc]
  | 1 => by simp [luc,q]
  | n+2 => by
    rw [luc, Nat.cast_add, luc_real n, luc_real (n+1)]
    rw [pow_add r n 2, pow_add (-q) n 2, pow_succ r, pow_succ (-q), r_sq]
    linear_combination -(-q)^n * q_sq

theorem luc_even {n : ℕ} (h : Even n) : (luc n:ℝ)=r^n+q^n := by
  rw [luc_real, h.neg_pow q]

theorem luc_odd {n : ℕ} (h : Odd n) : (luc n:ℝ)=r^n-q^n := by
  rw [luc_real, h.neg_pow q]; ring

theorem scale_pow {u m : ℕ} (h : m ≤ u) : r^u*q^m=r^(u-m) := by
  calc
    _ = (r^(u-m)*r^m)*q^m := by rw [← pow_add, Nat.sub_add_cancel h]
    _ = _ := by rw [mul_assoc, rq_pow, mul_one]

theorem scaled_even {u m : ℕ} (hu : Even u) (hm : m≤u) (hp : Even m) :
    (luc u : ℝ)*q^m = luc (u-m) + q^(u+m) - q^(u-m) := by
  have hd : Even (u-m) := by obtain ⟨a,ha⟩ := hu; obtain ⟨b,hb⟩ := hp; exact ⟨a-b,by omega⟩
  rw [luc_even hu, luc_even hd, add_mul, scale_pow hm, pow_add]
  ring

theorem scaled_odd {u m : ℕ} (hu : Even u) (hm : m≤u) (hp : Odd m) :
    (luc u : ℝ)*q^m = luc (u-m) + q^(u+m) + q^(u-m) := by
  have hd : Odd (u-m) := by obtain ⟨a,ha⟩ := hu; obtain ⟨b,hb⟩ := hp; exact ⟨a-b-1,by omega⟩
  rw [luc_even hu, luc_odd hd, add_mul, scale_pow hm, pow_add]
  ring

/-- The scaled half-open interval for an exponent contains a positive integer. -/
def hit (n m : ℕ) : Prop := ∃ k : ℕ, 0<k ∧ (n:ℝ)*q^m ≤ k ∧ (k:ℝ)<((n:ℝ)+1)*q^m

theorem only_integer {v x : ℝ} {K k : ℕ} (a : (K:ℝ)-1<v)
    (b : v+x≤(K:ℝ)+1) (lo : v≤k) (hi : (k:ℝ)<v+x) : k=K := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (k:ℝ)+1≤K := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have h' : (K:ℝ)+1≤k := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

theorem qb5 {n : ℕ} (h : 5 ≤ n) : q^n < 1/10 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 5
  have := qmono h
  linarith

theorem qb7 {n : ℕ} (h : 7 ≤ n) : q^n < 1/25 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 7
  have := qmono h
  linarith

theorem qb11 {n : ℕ} (h : 11 ≤ n) : q^n < 1/128 := by
  have hu := pow_le_pow_left₀ qpos.le q_bounds.2.le 11
  have := qmono h
  linarith

theorem luc_pos : ∀ n : ℕ, 0 < luc n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by rw [luc]; exact Nat.add_pos_left (luc_pos (n+1)) _

theorem scale_back {s m : ℕ} (h : s ≤ m) : r^s*q^m=q^(m-s) := by
  calc
    _ = r^s*(q^s*q^(m-s)) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ = _ := by rw [← mul_assoc, rq_pow, one_mul]

theorem after_scale {s m : ℕ} (he : Even s) (h : s ≤ m) :
    (luc s : ℝ)*q^m = q^(m-s)+q^(s+m) := by
  rw [luc_even he, add_mul, scale_back h, pow_add]

theorem scaled_bounds {u m : ℕ} (hu : Even u) (hm : m ≤ u) :
    (luc (u-m) : ℝ)+q^(u+m)-q^(u-m) ≤ (luc u : ℝ)*q^m ∧
    (luc u : ℝ)*q^m ≤ luc (u-m)+q^(u+m)+q^(u-m) := by
  rcases Nat.even_or_odd m with e | e
  · rw [scaled_even hu hm e]
    constructor
    · rfl
    · linarith [pow_pos qpos (u-m)]
  · rw [scaled_odd hu hm e]
    constructor
    · linarith [pow_pos qpos (u-m)]
    · rfl

theorem gain {i j : ℕ} (h : i < j) : r*q^j ≤ q^i := by
  have hr : 0≤r := by linarith [r_bounds.1]
  calc
    _ ≤ r*q^(i+1) := mul_le_mul_of_nonneg_left (qmono (by omega)) hr
    _ = _ := by rw [pow_succ]; linear_combination q^i * rq

end A358359Proof

namespace A358359Proof
open OMA.S_oeis_a358359

theorem centered {n m K : ℕ} {e : ℝ} (hk : 0 < K)
    (he : (n:ℝ)*q^m = K+e) (hl : -1 < e) (hu : e+q^m ≤ 1) :
    hit n m ↔ e ≤ 0 ∧ 0 < e+q^m := by
  constructor
  · rintro ⟨k, _, h1, h2⟩
    rw [add_mul, one_mul] at h2
    have H := only_integer (k:=k) (K:=K) (x:=q^m) (v:=(n:ℝ)*q^m)
      (by linarith) (by linarith) h1 h2
    subst k
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    refine ⟨K,hk,by linarith,?_⟩
    rw [add_mul, one_mul]; linarith

theorem empty_gap {n m K : ℕ} (hl : (K:ℝ) < (n:ℝ)*q^m)
    (hu : ((n:ℝ)+1)*q^m ≤ (K:ℝ)+1) : ¬ hit n m := by
  rintro ⟨k,_,h1,h2⟩
  have h' : (K:ℝ) < k := hl.trans_le h1
  have h'' : K < k := by exact_mod_cast h'
  have he : (K:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h''
  linarith

theorem small_width {s t m : ℕ} (hs : 4 ≤ s) (ht : 4*s+16 ≤ t)
    (hm : 0 < m) (hms : m < s) :
    q^(s+m)+q^(t+m)+(q^(s-m)+q^(t-m))+q^m < 1 := by
  have h1 := qb5 (n:=s+m) (by omega)
  have h2 := qb11 (n:=t+m) (by omega)
  have h3 := qb11 (n:=t-m) (by omega)
  by_cases ha : m=1
  · have h4 := qb3 (n:=s-m) (by omega)
    have h5 := qb1 (n:=m) (by omega)
    linarith
  · by_cases hb : s-m=1
    · have h4 := qb1 (n:=s-m) (by omega)
      have h5 := qb3 (n:=m) (by omega)
      linarith
    · have h4 := qb2 (n:=s-m) (by omega)
      have h5 := qb2 (n:=m) (by omega)
      linarith

/-- Below the smaller Lucas index, only even exponents up to half that index contribute. -/
theorem low_hits {s t m : ℕ} (es : Even s) (et : Even t) (hs : 4 ≤ s)
    (ht : 4*s+16 ≤ t) (hm : 0 < m) (hms : m < s) :
    hit (luc t+luc s) m ↔ Even m ∧ 2*m ≤ s := by
  let K := luc (t-m)+luc (s-m)
  let U := q^(s+m)+q^(t+m)
  let V := q^(s-m)+q^(t-m)
  have hK : 0 < K := Nat.add_pos_left (luc_pos _) _
  have hU : 0 < U := add_pos (pow_pos qpos _) (pow_pos qpos _)
  have hV : 0 < V := add_pos (pow_pos qpos _) (pow_pos qpos _)
  have hq := pow_pos qpos m
  have hw : U+V+q^m < 1 := small_width hs ht hm hms
  rcases Nat.even_or_odd m with e | o
  · have val : ((luc t+luc s : ℕ):ℝ)*q^m = K+(U-V) := by
      dsimp [K,U,V]
      push_cast
      rw [add_mul, scaled_even et (by omega) e, scaled_even es (by omega) e]
      ring
    rw [centered hK val (by linarith) (by linarith)]
    have hUV : U ≤ V := add_le_add (qmono (by omega)) (qmono (by omega))
    constructor
    · rintro ⟨_, h⟩
      refine ⟨e, ?_⟩
      by_contra! hbig
      have hgain := gain (i:=s-m) (j:=m) (by omega)
      have hmul : (1+q^s+q^t)*q^m < r*q^m := by
        apply mul_lt_mul_of_pos_right _ hq
        linarith [qb4 (n:=s) hs, qb9 (n:=t) (by omega), r_bounds.1]
      dsimp [U,V] at h
      rw [pow_add, pow_add] at h
      linarith [pow_pos qpos (t-m), show (1+q^s+q^t)*q^m=q^m+q^s*q^m+q^t*q^m by ring]
    · rintro ⟨_, hx⟩
      refine ⟨by linarith, ?_⟩
      have a := qmono (show m ≤ s-m by omega)
      have b := qmono (show s+m ≤ t-m by omega)
      dsimp [U,V]
      linarith [pow_pos qpos (t+m)]
  · have val : ((luc t+luc s : ℕ):ℝ)*q^m = K+(U+V) := by
      dsimp [K,U,V]
      push_cast
      rw [add_mul, scaled_odd et (by omega) o, scaled_odd es (by omega) o]
      ring
    rw [centered hK val (by linarith) (by linarith)]
    have hn : ¬Even m := Nat.not_even_iff_odd.mpr o
    constructor
    · intro h; linarith [h.1]
    · intro h; exact (hn h.1).elim

end A358359Proof

namespace A358359Proof
open OMA.S_oeis_a358359

theorem middle_empty {s t m : ℕ} (es : Even s) (et : Even t) (hs : 4 ≤ s)
    (ht : 4*s+16 ≤ t) (hsm : s ≤ m) (hm : m < s+3) : ¬ hit (luc t+luc s) m := by
  let K := luc (t-m)
  have he := scaled_bounds et (show m ≤ t by omega)
  change (K:ℝ)+q^(t+m)-q^(t-m) ≤ _ ∧ _ ≤ (K:ℝ)+q^(t+m)+q^(t-m) at he
  have val : ((luc t+luc s:ℕ):ℝ)*q^m =
      (luc t:ℝ)*q^m + (q^(m-s)+q^(s+m)) := by
    push_cast
    rw [add_mul, after_scale es hsm]
  have ht1 := qb11 (n:=t+m) (by omega)
  have ht2 := qb11 (n:=t-m) (by omega)
  have h1 := qb5 (n:=s+m) (by omega)
  have h2 := qb4 (n:=m) (by omega)
  by_cases h : m=s
  · subst m
    simp only [Nat.sub_self, pow_zero] at val
    apply empty_gap (K:=K+1)
    · push_cast at val ⊢
      have hcmp := qmono (show s+s ≤ t-s by omega)
      linarith [he.1, pow_pos qpos (t+s)]
    · rw [add_mul, one_mul]
      push_cast at *
      linarith [he.2]
  · apply empty_gap (K:=K)
    · have hcmp := qmono (show m-s ≤ t-m by omega)
      linarith [he.1, pow_pos qpos (s+m), pow_pos qpos (t+m)]
    · rw [add_mul, one_mul]
      have h3 := qb1 (n:=m-s) (by omega)
      linarith [he.2]

/-- Beyond the three transition exponents, compare the two dominant inverse powers. -/
theorem far_empty {s t m : ℕ} (es : Even s) (et : Even t) (hs : 4 ≤ s)
    (ht : 4*s+16 ≤ t) (hsm : s+3 ≤ m) (hmt : m < t) : ¬ hit (luc t+luc s) m := by
  let K := luc (t-m)
  let U := q^(m-s)+q^(s+m)+q^(t+m)
  let V := q^(t-m)
  have hu : 0 < U := add_pos (add_pos (pow_pos qpos _) (pow_pos qpos _)) (pow_pos qpos _)
  have hv : 0 < V := pow_pos qpos _
  have hq := pow_pos qpos m
  have hw : U+V+q^m < 1 := by
    dsimp [U,V]
    linarith [qb3 (n:=m-s) (by omega),qb11 (n:=s+m) (by omega),
      qb11 (n:=t+m) (by omega),qb1 (n:=t-m) (by omega),qb7 (n:=m) (by omega)]
  have hscl := after_scale es (show s ≤ m by omega)
  by_cases hp : Even m
  · have val : ((luc t+luc s:ℕ):ℝ)*q^m=K+(U-V) := by
      dsimp [K,U,V]
      push_cast
      rw [add_mul, scaled_even et (by omega) hp, hscl]
      ring
    rw [centered (luc_pos _) val (by linarith) (by linarith)]
    rintro ⟨hl,hh⟩
    by_cases h : m-s ≤ t-m
    · have hcmp := qmono h
      dsimp [U,V] at hl
      linarith [pow_pos qpos (s+m),pow_pos qpos (t+m)]
    · have hcmp := gain (i:=t-m) (j:=m-s) (by omega)
      have hfac : (1+q^(s+s)+q^(t+s)+q^s)*q^(m-s) < r*q^(m-s) := by
        apply mul_lt_mul_of_pos_right _ (pow_pos qpos _)
        linarith [qb4 (n:=s+s) (by omega), qb9 (n:=t+s) (by omega), qb4 hs, r_bounds.1]
      have hex : (1+q^(s+s)+q^(t+s)+q^s)*q^(m-s) = U+q^m := by
        dsimp [U]
        rw [add_mul, add_mul, add_mul, one_mul, ← pow_add, ← pow_add, ← pow_add,
          show s+s+(m-s)=s+m by omega, show t+s+(m-s)=t+m by omega,
          show s+(m-s)=m by omega]
      change 0 < U-q^(t-m)+q^m at hh
      linarith
  · have ho := Nat.not_even_iff_odd.mp hp
    have val : ((luc t+luc s:ℕ):ℝ)*q^m=K+(U+V) := by
      dsimp [K,U,V]
      push_cast
      rw [add_mul, scaled_odd et (by omega) ho, hscl]
      ring
    rw [centered (luc_pos _) val (by linarith) (by linarith)]
    rintro ⟨hl,_⟩; linarith

theorem last_empty {s t m : ℕ} (es : Even s) (et : Even t) (hs : 4 ≤ s)
    (ht : 4*s+16 ≤ t) (hm : t ≤ m) : ¬ hit (luc t+luc s) m := by
  have val : ((luc t+luc s:ℕ):ℝ)*q^m =
      q^(m-t)+q^(t+m)+q^(m-s)+q^(s+m) := by
    push_cast
    rw [add_mul, after_scale et hm, after_scale es (by omega)]
    ring
  have h1 := qb11 (n:=t+m) (by omega)
  have h2 := qb11 (n:=m-s) (by omega)
  have h3 := qb11 (n:=s+m) (by omega)
  have h4 := qb11 (n:=m) (by omega)
  by_cases h : m=t
  · subst m
    simp only [Nat.sub_self,pow_zero] at val
    apply empty_gap (K:=1)
    · push_cast at val ⊢; linarith [pow_pos qpos (t+t),pow_pos qpos (t-s),pow_pos qpos (s+t)]
    · rw [add_mul, one_mul]; push_cast at val ⊢; linarith
  · have h5 := qb1 (n:=m-t) (by omega)
    rintro ⟨k,hk,_,hu⟩
    rw [add_mul, one_mul] at hu
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith

theorem hit_iff {s t m : ℕ} (es : Even s) (et : Even t) (hs : 4 ≤ s)
    (ht : 4*s+16 ≤ t) (hm : 0 < m) :
    hit (luc t+luc s) m ↔ Even m ∧ 2*m ≤ s := by
  by_cases h : m < s
  · exact low_hits es et hs ht hm h
  · have hh : ¬ hit (luc t+luc s) m := by
      by_cases h1 : m < s+3
      · exact middle_empty es et hs ht (by omega) h1
      · by_cases h2 : m < t
        · exact far_empty es et hs ht (by omega) h2
        · exact last_empty es et hs ht (by omega)
    exact iff_of_false hh (fun h' => by omega)

end A358359Proof

namespace A358359Proof
open OMA.S_oeis_a358359

theorem floor_interval (n m k : ℕ) :
    ⌊(k:ℝ)*r^m⌋₊=n ↔ (n:ℝ)*q^m ≤ k ∧ (k:ℝ) < ((n:ℝ)+1)*q^m := by
  have hr : 0 < r := by linarith [r_bounds.1]
  have hp := pow_pos hr m
  have hq := pow_pos qpos m
  have eq (x : ℝ) : (x*r^m)*q^m=x := by rw [mul_assoc,rq_pow,mul_one]
  have eq' (x : ℝ) : (x*q^m)*r^m=x := by rw [mul_assoc, mul_comm (q^m),rq_pow,mul_one]
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by simpa only [eq] using mul_le_mul_of_nonneg_right h1 hq.le,
      by simpa only [eq] using mul_lt_mul_of_pos_right h2 hq⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by simpa only [eq'] using mul_le_mul_of_nonneg_right h1 hp.le,
      by simpa only [eq'] using mul_lt_mul_of_pos_right h2 hp⟩

def indices (c : ℕ) : Finset ℕ := (Finset.range c).image (fun j => 2*(j+1))

theorem indices_iff {m c : ℕ} : m ∈ indices c ↔ 0 < m ∧ Even m ∧ 2*m ≤ 4*c := by
  simp only [indices, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by omega, ⟨j+1,by omega⟩, by omega⟩
  · rintro ⟨hm,⟨j,hj⟩,hx⟩
    exact ⟨j-1,by omega,by omega⟩

theorem unique_column {n m k l : ℕ} (hm : 0 < m)
    (hk : ⌊(k:ℝ)*r^m⌋₊=n) (hl : ⌊(l:ℝ)*r^m⌋₊=n) : k=l := by
  obtain ⟨ak,bk⟩ := (floor_interval n m k).1 hk
  obtain ⟨al,bl⟩ := (floor_interval n m l).1 hl
  rw [add_mul,one_mul] at bk bl
  have hq := qb1 (n:=m) hm
  by_contra h
  rcases lt_or_gt_of_ne h with e | e
  · have e' : (k:ℝ)+1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt e
    linarith
  · have e' : (l:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt e
    linarith

/-- Projection onto the exponent is a bijection to the first c positive even numbers. -/
theorem multiplicity {c t : ℕ} (hc : 0 < c) (et : Even t) (ht : 4*(4*c)+16 ≤ t) :
    a (luc t+luc (4*c)) = c := by
  let N := luc t+luc (4*c)
  let S := {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ⌊(p.2:ℝ)*r^p.1⌋₊=N}
  have es : Even (4*c) := ⟨2*c,by omega⟩
  have hh (m : ℕ) (hm : 0 < m) : hit N m ↔ Even m ∧ 2*m ≤ 4*c :=
    hit_iff es et (by omega) ht hm
  have hb : Set.BijOn Prod.fst S (indices c : Set ℕ) := by
    constructor
    · rintro ⟨m,k⟩ ⟨hm,hk,he⟩
      exact indices_iff.mpr ⟨hm,(hh m hm).mp ⟨k,hk,(floor_interval N m k).mp he⟩⟩
    constructor
    · rintro ⟨m,k⟩ ⟨hm,_,hk⟩ ⟨j,l⟩ ⟨_,_,hl⟩ h
      change m=j at h
      subst j
      exact Prod.ext rfl (unique_column hm hk hl)
    · intro m hm
      obtain ⟨hpos,hin⟩ := indices_iff.mp hm
      obtain ⟨k,hk,ha,hb⟩ := (hh m hpos).mpr hin
      exact ⟨(m,k),⟨hpos,hk,(floor_interval N m k).mpr ⟨ha,hb⟩⟩,rfl⟩
  change S.ncard = c
  rw [hb.ncard_eq, Set.ncard_coe_finset]
  unfold indices
  rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]

theorem luc_large : ∀ n : ℕ, n ≤ luc n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by rw [luc]; have := luc_large (n+1); have := luc_pos n; omega

end A358359Proof

open A358359Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a358359.main := by
  intro c hc
  apply Set.infinite_of_forall_exists_gt
  intro B
  let t := 4*(4*c+B+4)
  have ht : 4*(4*c)+16 ≤ t := by dsimp [t]; omega
  have et : Even t := ⟨2*(4*c+B+4),by dsimp [t]; omega⟩
  refine ⟨luc t+luc (4*c), ⟨Nat.add_pos_left (luc_pos _) _,multiplicity hc et ht⟩, ?_⟩
  have := luc_large t
  dsimp [t] at *
  omega
