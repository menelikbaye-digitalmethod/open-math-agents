import OMAStatements.S_oeis_a052210
namespace CubePrefixes
open OMA.S_oeis_a052210
private lemma division {a q r t : ℤ} (ha : 0 < a) (hr : 0 < r) (hle : r ≤ a) :
    (a*t ≤ a*q-r ↔ t < q) ∧ (a*q-r < a*t ↔ q ≤ t) := by
  have H : a*t ≤ a*q-r ↔ t < q := by
    constructor
    · intro h; by_contra! hn
      have := mul_le_mul_of_nonneg_left hn ha.le
      omega
    · intro h
      have := mul_le_mul_of_nonneg_left (by omega : t ≤ q-1) ha.le
      linarith
  exact ⟨H,by omega⟩

private lemma selfScale (s t : ℤ) (hs : 0 < s) :
    atScale (s^3) s t ↔ t ≤ s^2 ∧ s^2-s < t := by
  unfold atScale
  have H := (division (a:=s+1) (q:=s^2-s+1) (r:=1) (t:=t) (by omega) (by decide) (by omega)).2
  rw [show (s+1)*(s^2-s+1)-1=s^3 by ring] at H
  rw [H,show s^3=s*s^2 by ring,mul_le_mul_iff_right₀ hs]
  omega

private lemma generalScale (s m t : ℤ) (hs : 0 ≤ s) (hm : 0 < m)
    (hr : 8*m^3 ≤ s+3*m) (hr' : (2*m+1)^3 ≤ s+3*m+1) :
    atScale ((s+m)^3) (s+3*m) t ↔ s^2-s+3*m^2+3*m+1 ≤ t ∧ t < s^2+3*m^2 := by
  have h := (division (a:=s+3*m) (q:=s^2+3*m^2) (r:=8*m^3) (t:=t)
    (by omega) (by positivity) hr).1
  have h' := (division (a:=s+3*m+1) (q:=s^2-s+3*m^2+3*m+1) (r:=(2*m+1)^3) (t:=t)
    (by omega) (by positivity) hr').2
  rw [show (s+3*m)*(s^2+3*m^2)-8*m^3=(s+m)^3 by ring] at h
  rw [show (s+3*m+1)*(s^2-s+3*m^2+3*m+1)-(2*m+1)^3=(s+m)^3 by ring] at h'
  simp only [atScale,h,h',and_comm]

private theorem general (s m d : ℕ) (hm : 0 < m) (h : 8*m^3 ≤ s+3*m)
    (h' : (2*m+1)^3 ≤ s+3*m+1) :
    atScale (((s:ℤ)+m)^3) (s+3*(m:ℤ)) (10^d) ↔
    (s:ℤ)^2-s+3*(m:ℤ)^2+3*m+1 ≤ 10^d ∧ (10:ℤ)^d < s^2+3*(m:ℤ)^2 :=
  generalScale _ _ _ (by positivity) (by exact_mod_cast hm) (by exact_mod_cast h) (by exact_mod_cast h')

private lemma residues (s t : ℤ) (ht : (t:ZMod 100)=0) :
    ¬(s^2 < t ∧ t < s^2+3) ∧ ¬(s^2-s < t ∧ t < s^2-s+7) := by
  have Sq : ∀z : ZMod 100, ∀i : Fin 2, z^2+(i.val+1:ZMod 100) ≠ 0 := by decide +kernel
  have Pr : ∀z : ZMod 100, ∀i : Fin 6, z^2-z+(i.val+1:ZMod 100) ≠ 0 := by decide +kernel
  constructor
  · rintro ⟨h1,h2⟩
    let i : Fin 2 := ⟨(t-s^2-1).toNat,by omega⟩
    have E : s^2+(i.val:ℤ)+1=t := by dsimp [i]; omega
    have eq := congrArg (fun q : ℤ => (q:ZMod 100)) E
    push_cast at eq
    exact Sq s i (by rw [← add_assoc,eq,ht])
  · rintro ⟨h1,h2⟩
    let i : Fin 6 := ⟨(t-(s^2-s)-1).toNat,by omega⟩
    have E : s^2-s+(i.val:ℤ)+1=t := by dsimp [i]; omega
    have eq := congrArg (fun q : ℤ => (q:ZMod 100)) E
    push_cast at eq
    exact Pr s i (by rw [← add_assoc,eq,ht])

private lemma quotient (k c : ℤ) (h : 0 < k+c) : k^3/(k+c) = bound k c := by
  have E : k^3 = -c^3+(k+c)*(k^2-c*k+c^2) := by ring
  rw [E,Int.add_mul_ediv_left _ _ (by omega)]
  unfold bound
  ring

private theorem allOffsets (k m d : ℕ) (hk : 0 < k) :
    atScale ((k:ℤ)^3) (k+2*(m:ℤ)) (10^d) ↔
      bound k (2*m+1) < 10^d ∧ (10:ℤ)^d ≤ bound k (2*m) := by
  have h0 : (0:ℤ) < (k:ℤ)+2*m := by omega
  have h1 : (0:ℤ) < (k:ℤ)+(2*m+1) := by omega
  rw [← quotient _ _ h1,← quotient _ _ h0,Int.ediv_lt_iff_lt_mul h1,Int.le_ediv_iff_mul_le h0]
  unfold atScale
  rw [add_assoc]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

private theorem sameScale (s d : ℕ) :
    atScale (((s:ℤ)+1)^3) (s+3) (10^d) ↔
      (s=3 ∧ d=1) ∨ (2 ≤ s ∧ atScale ((s:ℤ)^3) s (10^d)) := by
  by_cases hsmall : s < 23
  · by_cases hd : d < 3
    · have ch : ∀u : Fin 23, ∀e : Fin 3,
          atScale (((u.val:ℤ)+1)^3) (u.val+3) (10^e.val) ↔
          (u.val=3 ∧ e.val=1) ∨ (2≤u.val ∧ atScale ((u.val:ℤ)^3) u.val (10^e.val)) := by
        unfold atScale; decide +kernel
      exact ch ⟨s,hsmall⟩ ⟨d,hd⟩
    · have H : (1000:ℤ) ≤ 10^d := by
        calc (1000:ℤ) = 10^3 := by norm_num
             _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
      interval_cases s <;> norm_num [atScale] <;> omega
  have hs : (23:ℤ) ≤ s := by exact_mod_cast (by omega : 23 ≤ s)
  have H := generalScale (s:ℤ) 1 ((10:ℤ)^d) (by omega) (by decide) (by norm_num; omega)
    (by norm_num; omega)
  norm_num at H
  rw [H,selfScale (s:ℤ) _ (by omega)]
  by_cases hd : d < 2
  · have HH : 10 ≤ (s:ℤ)^2-s := by nlinarith [sq_nonneg ((s:ℤ)-1)]
    interval_cases d <;> norm_num only [pow_zero,pow_one] <;> omega
  have e : d=(d-2)+2 := by omega
  have zero : (((10:ℤ)^d:ℤ):ZMod 100)=0 := by
    push_cast
    rw [e,pow_add]
    norm_num
    rw [show (100:ZMod 100)=0 by decide +kernel,mul_zero]
  have h := residues (s:ℤ) ((10:ℤ)^d) zero
  omega

private theorem shift (k : ℕ) : starts (k^3) (k+2) ↔
    k=4 ∨ ∃s:ℕ, 1 < s ∧ k=s+1 ∧ starts (s^3) s := by
  cases k with
  | zero =>
    simp only [starts]
    constructor
    · rintro ⟨_,d,hl,_⟩
      have hp : (0:ℤ)<10^d := by positivity
      norm_num at hl
      omega
    · rintro (h|⟨s,h,e,_⟩) <;> omega
  | succ s =>
    constructor
    · rintro ⟨_,d,h⟩
      push_cast at h
      change atScale (((s:ℤ)+1)^3) (s+3) (10^d) at h
      rcases (sameScale s d).1 h with ⟨rfl,_⟩|⟨hs,orig⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s,by omega,rfl,Or.inl (by omega),d,by push_cast; exact orig⟩
    · rintro (e|⟨u,hu,e,_,d,h⟩)
      · have he : s=3 := by omega
        subst s
        exact ⟨Or.inl (by decide),1,by unfold atScale; decide +kernel⟩
      · have he : u=s := by omega
        subst u
        refine ⟨Or.inl (by omega),d,?_⟩
        push_cast at h ⊢
        change atScale (((s:ℤ)+1)^3) (s+3) (10^d)
        exact (sameScale s d).2 (Or.inr ⟨by omega,h⟩)

private theorem powers (j : ℕ) : starts ((10^j)^3) (10^j) := by
  refine ⟨Or.inl (by positivity),2*j,?_⟩
  push_cast
  rw [selfScale _ _ (by positivity),show (2:ℕ)*j=j*2 by omega,pow_mul]
  have h : (0:ℤ) < 10^j := by positivity
  exact ⟨le_rfl,by linarith⟩

private lemma separated {d e : ℕ} (h : e < d) : 10*(10:ℤ)^e ≤ 10^d := by
  calc 10*(10:ℤ)^e = 10^(e+1) := by rw [pow_succ]; ring
       _ ≤ _ := pow_le_pow_right₀ (by decide) h

private lemma scale_unique {m t : ℤ} {d e : ℕ} (hm : 2 ≤ m)
    (ht : t=(10:ℤ)^d) (htl : (m-1)^2 < t) (htu : t ≤ m^2)
    (hlo : m^2-m < (10:ℤ)^e) (hup : (10:ℤ)^e ≤ m^2) : e=d := by
  rcases lt_trichotomy e d with h|h|h
  · have := separated h
    rw [← ht] at this
    nlinarith [sq_nonneg (m-2)]
  · exact h
  · have := separated h
    rw [← ht] at this
    nlinarith [sq_nonneg (m-2)]

private theorem digits (r : ℕ) : let x := oddRoot r; let m := ⌈x⌉₊
    (starts (m^3) m ↔ 5 ≤ firstDecimal x) ∧
    (starts (m^3) m ↔ (m:ℝ)-1/2 < x) := by
  let x := oddRoot r
  let m := ⌈x⌉₊
  let d := 2*r+1
  let t : ℤ := 10^d
  change (starts (m^3) m ↔ 5 ≤ firstDecimal x) ∧ (starts (m^3) m ↔ (m:ℝ)-1/2 < x)
  have irr : Irrational x := (by norm_num : Irrational (Real.sqrt 10)).mul_natCast (m:=10^r) (by positivity)
  have hx : 0 < x := by dsimp [x,oddRoot]; positivity
  have sqx : x^2=(t:ℝ) := by
    dsimp [x,oddRoot,t,d]
    push_cast
    rw [mul_pow,Real.sq_sqrt (by norm_num),show 2*r=r*2 by omega,pow_succ (10:ℝ) (r*2),pow_mul]
    ring
  have tlarge : 10 ≤ t := by
    change (10:ℤ) ≤ 10^(2*r+1)
    calc (10:ℤ) = 10^1 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have tc : (10:ℝ) ≤ t := by exact_mod_cast tlarge
  have xm : x ≤ (m:ℝ) := Nat.le_ceil _
  have bigm : (2:ℤ) ≤ m := by
    have h : (2:ℝ) ≤ m := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m-x) (by linarith : 0 ≤ (m:ℝ)+x)]
    exact_mod_cast h
  have eqfloor : (m:ℤ)=⌊x⌋+1 := by
    rw [show (m:ℤ)=⌈x⌉ by exact Int.natCast_ceil_eq_ceil hx.le]
    apply (Int.ceil_eq_floor_add_one_iff_notMem x).mpr
    rintro ⟨j,h⟩; exact irr.ne_int j h.symm
  have eqf : (m:ℝ)=(⌊x⌋:ℝ)+1 := by exact_mod_cast eqfloor
  have floor_lt : (m:ℝ)-1 < x := by
    have h := (Int.floor_le x).lt_of_ne (Ne.symm (irr.ne_int ⌊x⌋))
    linarith
  have lower : ((m:ℤ)-1)^2 < t := by
    have h : ((m:ℝ)-1)^2 < x^2 := (sq_lt_sq₀ (by exact_mod_cast (by omega : 0 ≤ (m:ℤ)-1)) hx.le).mpr floor_lt
    rw [sqx] at h
    exact_mod_cast h
  have upper : t ≤ (m:ℤ)^2 := by
    have h := pow_le_pow_left₀ hx.le xm 2
    rw [sqx] at h
    exact_mod_cast h
  have scale : starts (m^3) m ↔ (m:ℤ)^2-m < t := by
    constructor
    · rintro ⟨_,e,h⟩
      push_cast at h
      rw [selfScale _ _ (by omega)] at h
      have z := scale_unique bigm (d:=d) rfl lower upper h.2 h.1
      simpa [z,t] using h.2
    · intro h
      refine ⟨Or.inl (by omega),d,?_⟩
      push_cast
      exact (selfScale _ _ (by omega)).2 ⟨upper,h⟩
  have half : (m:ℤ)^2-m < t ↔ (m:ℝ)-1/2 < x := by
    have hm : (0:ℝ) ≤ (m:ℝ)-1/2 := by
      have h : (2:ℝ) ≤ m := by exact_mod_cast bigm
      linarith
    rw [← sq_lt_sq₀ hm hx.le,sqx]
    constructor
    · intro h
      have h' : (m:ℝ)^2-m+1 ≤ t := by exact_mod_cast (show (m:ℤ)^2-m+1 ≤ t by omega)
      linarith
    · intro h
      have h' : (m:ℝ)^2-m < t := by linarith
      exact_mod_cast h'
  have dec : 5 ≤ firstDecimal x ↔ (m:ℝ)-1/2 < x := by
    unfold firstDecimal
    rw [Int.le_floor]
    unfold Int.fract
    have ne : x ≠ (m:ℝ)-1/2 := by
      have h := irr.ne_rat ((m:ℚ)-1/2)
      push_cast at h
      exact h
    change ((5:ℝ) ≤ 10*(x-(⌊x⌋:ℝ))) ↔ _
    constructor
    · intro H; exact lt_of_le_of_ne (by linarith) ne.symm
    · intro H; linarith
  exact ⟨scale.trans (half.trans dec.symm),scale.trans half⟩

theorem current_offset_counterexample : starts (1^3) 1 ∧ ¬ starts (2^3) (2+2) := by
  refine ⟨by simpa using powers 0,?_⟩
  rw [shift]
  rintro (h|⟨k,h,e,_⟩) <;> omega

theorem result : Statement := ⟨shift,powers,digits,general,allOffsets⟩

end CubePrefixes

theorem OMA.solution : type_of% @OMA.S_oeis_a052210.main := CubePrefixes.result
