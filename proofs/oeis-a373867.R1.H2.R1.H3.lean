import OMAReductions.R_oeis_a373867_R1_H2_R1

/-!
# Gaps between common powers in a Leyland sum

The exact adjacent-power gap first bounds the larger input by four times
the smaller one. Raising the comparison to the common exponent then yields
an effective ratio approaching p/(p-1). The exceptional small rectangle is
checked exactly by a square-root bound or a prime occurring just once.
Credit @Oceanswave
-/
namespace PowerGap

private theorem gap (a k : ℕ) :
    a^(k+2)+(k+2)*a^(k+1)+1≤(a+1)^(k+2) := by
  induction k with
  | zero => simp only [Nat.zero_add,pow_one,pow_two];nlinarith
  | succ k h =>
    have e := Nat.mul_le_mul_right (a+1) h
    rw [show k+1+2=k+2+1 by omega,pow_succ (a+1) (k+2),pow_succ a (k+2)]
    have recur : a^(k+2)=a^(k+1)*a := pow_succ a _
    change _ ≤ (a+1)^(k+2)*(a+1)
    rw [show k+1+1=k+2 by omega]
    apply le_trans ?_ e
    rw [recur]
    nlinarith only [Nat.zero_le ((k+2)*a^(k+1)),Nat.zero_le a]

private theorem geom_small {o : ℕ} (ho : 2≤o) (j : ℕ) : 2*(j+6)≤o^(j+4) := by
  induction j with
  | zero => have := Nat.pow_le_pow_left ho 4; norm_num at *;omega
  | succ j h =>
    rw [pow_succ]
    nlinarith only [h, Nat.mul_le_mul h ho]

private theorem coarse_small {o d : ℕ} (ho : 2≤o) (hd : 5*o≤d) : (2*d+1)^o≤o^d := by
  have op : 0<o := by omega
  have min : 5≤d/o := (Nat.le_div_iff_mul_le op).2 hd
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' min
  have ceil := Nat.lt_mul_div_succ d op
  have geo := geom_small ho j
  have size : 2*d+1≤o^(d/o) := by
    rw [hj,show j+5=j+4+1 by omega,pow_succ]
    have h := Nat.mul_le_mul_right o geo
    rw [hj] at ceil
    nlinarith only [ceil,h]
  have h := Nat.pow_le_pow_left size o
  rw [←pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right op (Nat.div_mul_le_self d o))

private theorem small_gap : ∀ o : Fin 6, ∀ e : Fin 50, 2≤o.val → 4*o.val≤e.val →
    let r := if o.val=3 then 13 else if e.val=9 then 593 else if e.val=10 then 281
      else if e.val=11 then 241 else 5
    let s := e.val^o.val+o.val^e.val
    e.val^o.val≤2*(o.val^e.val).sqrt ∨ r.Prime ∧ r∣s ∧ ¬r^2∣s := by decide +kernel

private theorem gap_at {e o p a z : ℕ} (ep : 0<e) (hp : 2≤p) (base : o^e=a^p)
    (eq : e^o+o^e=z^p) : p*a^(p-1)<e^o := by
  rw [base] at eq
  have lt : a<z := by
    by_contra! no
    have bad := Nat.pow_le_pow_left no p
    have pos := pow_pos ep o
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hp
  have step := (gap a k).trans (Nat.pow_le_pow_left (show a+1≤z by omega) (k+2))
  rw [←eq] at step
  rw [show k+2-1=k+1 by omega]
  omega

/-- Two powers with the same exponent p≥2 cannot be o^e and o^e+e^o
once e is at least four times o. Both bases are at least two. -/
theorem common_bound {e o p a z : ℕ} (ho : 2≤o) (ep : 0<e) (hp : 2≤p)
    (base : o^e=a^p) (eq : e^o+o^e=z^p) : e<4*o := by
  by_contra! large
  have ap : 0<a := by
    by_contra! no
    have zero : a=0 := by omega
    rw [zero,zero_pow (by omega)] at base
    have := pow_pos (by omega : 0<o) e
    omega
  have delta := gap_at ep hp base eq
  have big : o^e ≤ (a^(p-1))^2 := by
    rw [base,←pow_mul]
    exact Nat.pow_le_pow_right ap (by omega)
  have half : o^(e/2)≤a^(p-1) := by
    by_contra! bad
    have gr := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [←pow_mul o (e/2) 2] at gr
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0<o) (by omega : e/2*2≤e)).trans big)) gr
  have twice : 2*a^(p-1)≤p*a^(p-1) := Nat.mul_le_mul_right _ hp
  have excl (h : (2*(e/2)+1)^o≤o^(e/2)) : False := by
    have b := (Nat.pow_le_pow_left (show e≤2*(e/2)+1 by omega) o).trans (h.trans half)
    omega
  by_cases high : 6≤o
  · exact excl (LeylandUnitary.coarse high (by omega))
  by_cases far : 10*o≤e
  · exact excl (coarse_small ho (by omega))
  have cert := small_gap ⟨o,by omega⟩ ⟨e,by omega⟩ ho large
  rcases cert with h | ⟨prime,div,absent⟩
  · have hbase := Nat.sqrt_le_sqrt big
    rw [Nat.sqrt_eq'] at hbase
    change e^o ≤ 2*(o^e).sqrt at h
    omega
  · rw [eq] at div absent
    exact absent ((pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow div) 2).trans (pow_dvd_pow z hp))

/-- An explicit exclusion region approaching e/o = p/(p-1). It applies to
each common exponent of o^e and o^e+e^o, including exponents not dividing e. -/
theorem common_narrow {e o p a z h : ℕ} (ho : 2≤o) (ep : 0<e) (hp : 2≤p)
    (hpos : 0<h) (threshold : 4^h≤o) (base : o^e=a^p) (eq : e^o+o^e=z^p) :
    h*(p-1)*e < (h+1)*p*o := by
  have upper := common_bound ho ep hp base eq
  have sep := gap_at ep hp base eq
  let b := (p-1)*e
  let t := p*o
  have tpos : 0<t := Nat.mul_pos (by omega) (by omega)
  by_contra! high
  have hm : (h+1)*t≤h*b := by simpa [b,t,Nat.mul_assoc] using high
  have tb : t≤b := by
    by_contra! small
    have v := Nat.mul_le_mul_left h small.le
    nlinarith only [hm,v,tpos]
  let d := b-t
  have plus : d+t=b := Nat.sub_add_cancel tb
  have grow : t≤h*d := by
    have ex := congrArg (h*·) plus
    nlinarith only [ex,hm]
  have small : 4^t≤o^d := by
    calc 4^t ≤ 4^(h*d) := Nat.pow_le_pow_right (by decide) grow
         _ = (4^h)^d := pow_mul ..
         _ ≤ _ := Nat.pow_le_pow_left threshold d
  have cap := Nat.pow_le_pow_left upper.le t
  rw [mul_pow] at cap
  have cmp := Nat.mul_le_mul_right (o^t) small
  rw [←pow_add,plus] at cmp
  have total := cap.trans cmp
  have raised : (e^o)^p ≤ (a^(p-1))^p := by
    rw [←pow_mul,Nat.mul_comm o p]
    change e^t≤_
    apply total.trans_eq
    change o^((p-1)*e)=(a^(p-1))^p
    rw [Nat.mul_comm (p-1) e,pow_mul,base,←pow_mul,←pow_mul,Nat.mul_comm p]
  have factor := Nat.mul_le_mul_right (a^(p-1)) (show 1≤p by omega)
  exact (not_lt_of_ge raised) (Nat.pow_lt_pow_left (by omega : a^(p-1)<e^o) (by omega))
  
end PowerGap

theorem PowerGap.ratio_bounds : OMA.R_oeis_a373867_R1_H2_R1.H3 := by
  intro e o p a z he ho hp base eq
  exact ⟨PowerGap.common_bound ho (by omega) hp base eq,
    fun h hpos threshold => PowerGap.common_narrow ho (by omega) hp hpos threshold base eq⟩

theorem OMA.solution : OMA.R_oeis_a373867_R1_H2_R1.H3 := PowerGap.ratio_bounds
