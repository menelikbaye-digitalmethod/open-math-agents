import OMAStatements.S_oeis_a103671

/-! An elementary leading-digit argument for Greathouse’s factorial conjecture. -/

open OMA.S_oeis_a103671

private lemma dyadic_scale {d b : ℕ} (hd : 0<d) (hb : d≤b) :
    ∃ k : ℕ, b ≤ d*2^k ∧ d*2^k ≤ 2*b := by
  have ex : ∃ k : ℕ, b ≤ d*2^k := ⟨b, by nlinarith [b.lt_two_pow_self, Nat.mul_le_mul_right (2^b) hd]⟩
  use Nat.find ex
  refine ⟨Nat.find_spec ex, ?_⟩
  cases e : Nat.find ex with
  | zero => simp; omega
  | succ k =>
    have h := Nat.find_min ex (show k<Nat.find ex by omega)
    rw [pow_succ, ← Nat.mul_assoc]
    omega

private lemma crossing (f : ℕ → ℚ) {t j : ℕ} {z : ℚ}
    (ht : 0<t) (hz : f 0 ≤ z) (hend : z ≤ f j) (hp : 0<z)
    (hstep : ∀ i < j, f (i+1)*(t:ℚ) ≤ f i*(t+1)) :
    ∃ i≤j, z≤f i ∧ f i*(t:ℚ)<z*(t+1) := by
  have ex : ∃ i, z ≤ f i := ⟨j,hend⟩
  let i := Nat.find ex
  have hi : z≤f i := Nat.find_spec ex
  have hij : i≤j := Nat.find_min' ex hend
  refine ⟨i,hij,hi,?_⟩
  cases e : i with
  | zero => linarith [mul_le_mul_of_nonneg_right hz (show 0≤(t:ℚ) by positivity)]
  | succ k =>
    have hk : ¬ z≤f k := Nat.find_min ex (show k < i by omega)
    have hs := hstep k (by omega)
    exact hs.trans_lt (mul_lt_mul_of_pos_right (lt_of_not_ge hk) (by positivity))

private lemma fact_prefix (d : ℕ) (hd : 0<d) :
    ∃ n k : ℕ, d*2^k ≤ n.factorial ∧ n.factorial < (d+1)*2^k := by
  let t := 2^d
  let p := 4*t*t
  let b := p+2*t
  have ht : 0<t := by dsimp [t]; positivity
  have hdt : d≤t := d.lt_two_pow_self.le
  have hdb : d≤b.factorial := le_trans (by dsimp [b]; omega) (Nat.self_le_factorial b)
  obtain ⟨k, hk, hk'⟩ := dyadic_scale hd hdb
  let f (i : ℕ) : ℚ := ((b+i).factorial:ℚ) / (p:ℚ)^i
  have hp : 0<(p:ℚ) := by dsimp [p]; positivity
  have hp' : (p:ℚ)=4*(t:ℚ)*t := by simp [p]
  have hb' : (b:ℚ)=(p:ℚ)+2*t := by simp [b]
  have f0 : f 0=(b.factorial:ℚ) := by simp [f]
  have fp (i : ℕ) : 0<f i := by dsimp [f]; positivity
  have step_eq (i : ℕ) : f (i+1)*(p:ℚ)=f i*((b:ℚ)+i+1) := by
    simp only [f,← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  have inc (i : ℕ) : f i*(2*t:ℚ)+f i ≤ f (i+1)*(2*t:ℚ) := by
    have h := step_eq i
    rw [hp',hb',hp'] at h
    apply le_of_mul_le_mul_right (a:=2*(t:ℚ)) _ (by positivity)
    nlinarith [mul_nonneg (fp i).le (show 0≤(i:ℚ)+1 by positivity)]
  have grow (i : ℕ) : f 0*((2*t:ℚ)+i) ≤ f i*(2*t:ℚ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have base : f 0≤f i := by
        apply le_of_mul_le_mul_right (a:=2*(t:ℚ)) _ (by positivity)
        nlinarith [mul_nonneg (fp 0).le (show 0≤(i:ℚ) by positivity)]
      push_cast
      nlinarith [inc i]
  have endp : 2*f 0≤f (2*t) := by
    have h := grow (2*t)
    push_cast at h
    apply le_of_mul_le_mul_right (a:=2*(t:ℚ)) _ (by positivity)
    nlinarith only [h]
  have small (i : ℕ) (hi : i<2*t) : f (i+1)*(t:ℚ) ≤ f i*(t+1) := by
    have h := step_eq i
    rw [hp',hb',hp'] at h
    have hi' : (i:ℚ)+1≤2*t := by exact_mod_cast Nat.succ_le_of_lt hi
    apply le_of_mul_le_mul_right (a:=4*(t:ℚ)) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hi' (fp i).le]
  let z : ℚ := d*2^k
  have hz0 : f 0≤z := by dsimp [z]; rw [f0]; exact_mod_cast hk
  have hz1 : z≤2*f 0 := by dsimp [z]; rw [f0]; exact_mod_cast hk'
  obtain ⟨i,_,lo,hi⟩ := crossing f ht hz0 (hz1.trans endp) (show 0<z by dsimp [z]; positivity) small
  have hi' : f i < ((d:ℚ)+1)*2^k := by
    apply lt_of_mul_lt_mul_right (a:=(t:ℚ)) _ (by positivity)
    dsimp [z] at hi
    have hdt' : (d:ℚ) ≤ t := by exact_mod_cast hdt
    nlinarith [mul_le_mul_of_nonneg_right hdt' (show 0≤(2:ℚ)^k by positivity)]
  have hpow : p=2^(2*d+2) := by dsimp [p,t]; rw [pow_add,pow_mul']; ring
  have hp0 : (0:ℚ)<(p:ℚ)^i := by positivity
  have lo' := (le_div_iff₀ hp0).mp lo
  have hi'' := (div_lt_iff₀ hp0).mp hi'
  use b+i, k+(2*d+2)*i
  rw [pow_add,pow_mul,← hpow]
  constructor
  · dsimp [z] at lo'
    rw [←mul_assoc]
    exact_mod_cast lo'
  · rw [←mul_assoc]
    exact_mod_cast hi''

private lemma split_digits (v k : ℕ) (h : 0<v/2^k) :
    ∃ l, Nat.digits 2 v = l ++ Nat.digits 2 (v/2^k) := by
  induction k generalizing v with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h ⊢
    obtain ⟨l,hl⟩ := ih (v/2) h
    use (v%2)::l
    rw [Nat.digits_def' (by decide : 1<2) (by by_contra! hv; simp [show v=0 by omega] at h),hl]
    rfl

private lemma pattern (K : ℕ) : ∃ d : ℕ, 0<d ∧ ∀ m≤K,
    ∃ l r, Nat.digits 2 d = l ++ Nat.digits 2 m.factorial ++ r := by
  induction K with
  | zero => exact ⟨1,by decide,fun m hm => ⟨[],[],by simp [show m=0 by omega]⟩⟩
  | succ K ih =>
    obtain ⟨d,hd,h⟩ := ih
    let a := (K+1).factorial
    use d+2^(Nat.digits 2 d).length*a
    refine ⟨by positivity,?_⟩
    rw [←Nat.digits_append_digits (by decide : 0<2)]
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl|hlt
    · exact ⟨Nat.digits 2 d,[],by simp [a]⟩
    · obtain ⟨l,r,hr⟩ := h m (by omega)
      exact ⟨l,r++Nat.digits 2 a,by simp [hr,List.append_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a103671.main := by
  intro K
  obtain ⟨d,hd,h⟩ := pattern K
  obtain ⟨n,k,lo,hi⟩ := fact_prefix d hd
  have eq : n.factorial/2^k=d := Nat.div_eq_of_lt_le lo hi
  obtain ⟨u,hu⟩ := split_digits n.factorial k (eq ▸ hd)
  rw [eq] at hu
  refine ⟨n,fun m _ hm => ?_⟩
  obtain ⟨l,r,hr⟩ := h m hm
  exact ⟨u++l,r,by simp [binaryDigits,hu,hr,List.append_assoc]⟩
