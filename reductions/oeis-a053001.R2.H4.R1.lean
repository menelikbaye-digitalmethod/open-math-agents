import OMAReductions.R_oeis_a053001_R2

-- Credit: @anuragbhatnagar
namespace OMA.R_oeis_a053001_R2_H4_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-! H1 is a finite bit-length certificate. H2 bounds the smaller factors and H3 asks for two published one-variable Möbius estimates of Ramaré (Theorem 1.2 and Corollary 1.6). H4 bounds the log-weighted negative Möbius sums on the cofactor intervals of each individual square. The theorem localized_pairs_suffice derives H4 from signed two-point correlations on the actual large divisors. Theorems global_tails_suffice and four_shifts_suffice retain the global one-sided and four-point alternatives. -/

def H1 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N → N+1 < 2^22400 →
    let K : ℕ := (N.log2+2)^2
    let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
    let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
    7*(∑ k ∈ C, ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
      (liouville a.2*(j a:ℤ)+max (liouville a.2) 0)) ≤ 20*(N:ℤ)*K

def H2 : Prop :=
  ∀ N : ℕ, 2^22400 ≤ N+1 →
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.1:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ 21*(N:ℝ)/8

def H3 : Prop :=
  ∀ z : ℝ, 687 ≤ z →
    (-(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d)*Real.log z) ∧
    (1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log z-Real.log d))

def H4 : Prop :=
  ∀ n : ℕ, 2^22400 ≤ n →
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let l (m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))
    let r (m : ℕ) := (n^2-1)/m
    let V (m : ℕ) : ℤ := ∑ d ∈ Ioc (l m) (r m), moebius d
    (∑ m ∈ M.filter (fun m => V m < 0), (-(V m:ℝ))*Real.log m) ≤ 7*(n:ℝ)/40

theorem band_majorant (j : ℕ) (hj : 17 ≤ j) : 128*(j+1) ≤ 2^(j-5) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-5=(j-5)+1 by omega, pow_succ]
    omega

theorem K_bound {s : ℕ} (hs : 2240 ≤ s) : s+1 ≤ 2^(s/128-5) :=
  (show s+1 ≤ 128*(s/128+1) by omega).trans (band_majorant _ (by omega))

theorem one_window (u a : ℝ) (ha : 0 ≤ a) :
    a^3*max (u-2*a) 0 ≤ (max (u-a) 0)^4 := by
  by_cases hu : u ≤ 2*a
  · rw [max_eq_right (by linarith : u-2*a ≤ 0),mul_zero]
    positivity
  · have ha' : 0 ≤ u-a := by linarith
    rw [max_eq_left (by linarith : 0 ≤ u-2*a),max_eq_left ha',pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ ha (by linarith) 3) (by linarith)
      (by linarith) (pow_nonneg ha' 3)

theorem clipped_moment (I : Finset ℕ) (u : ℕ → ℝ) {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c) :
    (∑ i ∈ I, max (u i-2*(T/c)) 0)*T^3 ≤ c^3*∑ i ∈ I,(max (u i-T/c) 0)^4 := by
  have h := sum_le_sum (s := I) (fun i _ => one_window (u i) (T/c) (div_pos hT hc).le)
  rw [← mul_sum] at h
  have x := mul_le_mul_of_nonneg_left h (pow_nonneg hc.le 3)
  rwa [← mul_assoc,← mul_pow, show c*(T/c)=T by field_simp,mul_comm (T^3)] at x

theorem transfer {K c T C X D M : ℝ} (hk : 0 ≤ K) (ht : 0 < T) (hc : 0 ≤ c)
    (smoothing : D*T^3 ≤ c^3*M)
    (moment : M ≤ C*T^2)
    (scale : 1024*K*c^3*C ≤ X*T^2) :
    1024*K*D ≤ X*T := by
  have b := mul_le_mul_of_nonneg_left moment (pow_nonneg hc 3)
  have m := mul_le_mul_of_nonneg_left (smoothing.trans b) (show 0 ≤ 1024*K by positivity)
  have s := mul_le_mul_of_nonneg_right scale (pow_nonneg ht.le 2)
  apply le_of_mul_le_mul_right (a := T^3) _ (pow_pos ht 3)
  nlinarith only [m,s]

theorem translate_one (f : ℕ → ℤ) (X N : ℕ) :
    (∑ j ∈ range N, f (X+j+1))-(∑ j ∈ range N, f (X+j)) = f (X+N)-f X := by
  rw [← sum_sub_distrib]
  simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun j => f (X+j)) N

theorem translate_bound (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (X N u : ℕ) :
    |(∑ j ∈ range N, f (X+j+u))-(∑ j ∈ range N, f (X+j))| ≤ 2*(u:ℤ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have step : (∑ j ∈ range N, f (X+j+(u+1)))-(∑ j ∈ range N, f (X+j+u)) =
        f (X+u+N)-f (X+u) := by
      simpa only [show ∀ j, X+j+(u+1)=X+u+j+1 by intro j; omega,
        show ∀ j, X+j+u=X+u+j by intro j; omega] using translate_one f (X+u) N
    have one : |f (X+u+N)-f (X+u)| ≤ 2 := (abs_sub _ _).trans (by linarith only [hf (X+u+N),hf (X+u)])
    calc
      _ ≤ |(∑ j ∈ range N, f (X+j+(u+1)))-(∑ j ∈ range N, f (X+j+u))|+
          |(∑ j ∈ range N, f (X+j+u))-(∑ j ∈ range N, f (X+j))| := abs_sub_le _ _ _
      _ ≤ _ := by rw [step]; push_cast; linarith only [ih,one]

theorem weighted_shifts (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (X N h : ℕ) :
    |(∑ u ∈ range h, ∑ j ∈ range N, f (X+j+u))-(h:ℤ)*(∑ j ∈ range N, f (X+j))| ≤
      2*(h:ℤ)^2 := by
  rw [show (h:ℤ)*(∑ j ∈ range N, f (X+j)) = ∑ _u ∈ range h, ∑ j ∈ range N, f (X+j) by simp]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ range h, 2*(h:ℤ) := by
      apply sum_le_sum
      intro u hu
      exact (translate_bound f hf X N u).trans (by
        have b : (u:ℤ) ≤ h := by exact_mod_cast (mem_range.mp hu).le
        linarith)
    _ = _ := by simp; ring

theorem right_le_left {x h u v : ℕ} (hu : 0 < u) (uv : u < v) (width : h*u ≤ x) :
    (x+h)/v ≤ x/u := by
  have hv : 0 < v := by omega
  have wide := (Nat.le_div_iff_mul_le hu).mpr width
  have low := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (x/u))
  change x < (x/u+1)*u at low
  by_contra! bad
  have high := (Nat.le_div_iff_mul_le hv).mp (show x/u+1 ≤ (x+h)/v by omega)
  have step := Nat.mul_le_mul_left (x/u+1) (show u+1 ≤ v by omega)
  rw [Nat.mul_succ] at step
  omega

theorem abs_mobius (n : ℕ) : |moebius (n+1)| ≤ 1 := by
  rcases moebius_eq_or (n+1) with h|h|h <;> simp [h]

theorem length_budget (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    m* (Ioc ((n-1)^2/m) (n^2/m)).card ≤ 3*n := by
  rw [Nat.card_Ioc,Nat.mul_sub]
  have lower := Nat.mod_add_div ((n-1)^2) m
  have upper := Nat.mod_add_div (n^2) m
  have rem := Nat.mod_lt ((n-1)^2) hm
  have eq : n-1+1=n := by omega
  have e := congrArg (fun j : ℕ => j^2) eq
  have geom : (n-1)^2+2*n=n^2+1 := by nlinarith only [eq,e]
  omega

theorem explicit_scale (n : ℕ) (hn : 2^22400 ≤ n) :
    let s := n.log2/10
    2240 ≤ s ∧ 2^(10*s) ≤ n ∧ n < 2^(10*(s+1)) := by
  let s := n.log2/10
  have pn : 0 < n := (show 0 < 2^22400 from pow_pos (by decide) _).trans_le hn
  have lb := Nat.log2_self_le pn.ne'
  have ub := Nat.lt_log2_self (n:=n)
  have sz := (Nat.le_log2 pn.ne').mpr hn
  exact ⟨by omega,
    (Nat.pow_le_pow_right (by decide) (show 10*s ≤ n.log2 by dsimp [s]; omega)).trans lb,
    ub.trans_le (Nat.pow_le_pow_right (by decide) (show n.log2+1 ≤ 10*(s+1) by dsimp [s]; omega))⟩

theorem four_group_charge {K T Q D d n τ : ℝ} (hk : 0 ≤ K) (ht : 0 < T) (hn : 0 ≤ n)
    (edge : 100000*K*Q*T ≤ n) (normal : 8192*K^2*τ ≤ T) (tail : 1024*K*D ≤ n*T)
    (raw : T*d ≤ 2*Q*T^2+40*n*K*τ+D) : 160*K*d ≤ n := by
  apply le_of_mul_le_mul_right (a := T) _ ht
  have b := mul_le_mul_of_nonneg_left raw (show 0 ≤ 160*K by positivity)
  have e := mul_le_mul_of_nonneg_right edge ht.le
  have c := mul_le_mul_of_nonneg_left normal hn
  nlinarith only [b,e,c,tail,mul_nonneg hn ht.le]

theorem log_sandwich {b d : ℕ} (hd : 0 < d) (hdb : d ≤ b) (K : ℕ) (c : ℝ) :
    (K:ℝ)*(c*(Real.log b-Real.log d)) ≤
      Real.log 2*(c*(Nat.log 2 (b^K/d^K):ℕ) + max c 0) := by
  let j := Nat.log 2 (b^K/d^K)
  have hp := pow_pos hd K
  have hpos := Nat.div_pos (Nat.pow_le_pow_left hdb K) hp
  have lo : 2^j*d^K ≤ b^K :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hi : b^K < 2^(j+1)*d^K :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have dlo : (2:ℝ)^j*(d:ℝ)^K ≤ (b:ℝ)^K := by exact_mod_cast lo
  have dhi : (b:ℝ)^K ≤ (2:ℝ)^(j+1)*(d:ℝ)^K := by exact_mod_cast hi.le
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hdb
  have L := Real.log_le_log (by positivity) dlo
  have H := Real.log_le_log (by positivity) dhi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at L
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_add,Nat.cast_one] at H
  change _ ≤ Real.log 2*(c*(j:ℝ)+max c 0)
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc]
    nlinarith only [mul_le_mul_of_nonneg_left H hc]
  · rw [max_eq_right hc]
    nlinarith only [mul_le_mul_of_nonpos_left L hc]

theorem upper_finite (N : ℕ) (hN : 10^12 ≤ N)
    (test : let K : ℕ := (N.log2+2)^2
            let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
            let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
            7*(∑ k ∈ C, ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
                (liouville a.2*(j a:ℤ)+max (liouville a.2) 0)) ≤ 20*(N:ℤ)*K) :
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.2:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ N := by
  let K : ℕ := (N.log2+2)^2
  let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
  let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
  let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
  let w (a : ℕ × ℕ) := (liouville a.2:ℝ)*((Real.log a.2-Real.log a.1)/2)
  let z (a : ℕ × ℕ) : ℤ := liouville a.2*(j a:ℤ)+max (liouville a.2) 0
  have each (k) (hk : k ∈ C) (a) (ha : a ∈ P k) : 2*(K:ℝ)*w a ≤ Real.log 2*(z a:ℝ) := by
    obtain ⟨hp,lt⟩ := mem_filter.mp ha
    obtain ⟨prod,kn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd : 0 < a.1 := by
      by_contra! hz
      change a.1*a.2=k at prod
      rw [show a.1=0 by omega,zero_mul] at prod
      omega
    have h := log_sandwich hd lt.le K (liouville a.2:ℝ)
    dsimp [w,z,j]
    push_cast
    linarith only [h]
  have h := sum_le_sum (s:=C) (fun k hk => sum_le_sum (each k hk))
  simp only [←mul_sum] at h
  have test' : 7*(∑ k ∈ C, ∑ a ∈ P k, (z a:ℝ)) ≤ 20*(N:ℝ)*K := by
    exact_mod_cast test
  have logpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have r := mul_le_mul_of_nonneg_left test' logpos
  have b := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ 20*(N:ℝ)*K by positivity)
  have pos : 0 < (K:ℝ) := by dsimp [K]; positivity
  change (∑ k ∈ C, ∑ a ∈ P k, w a) ≤ N
  apply le_of_mul_le_mul_left (a := (K:ℝ)) _ pos
  nlinarith only [h,r,b]

theorem same_power_base {N p e f : ℕ} (hN : 3 ≤ N) (hp : 2 ≤ p)
    (a : p^e ∈ Ioo (N^2) ((N+1)^2)) (b : p^f ∈ Ioo (N^2) ((N+1)^2)) : p^e=p^f := by
  have cell : (N+1)^2 ≤ 2*N^2 := by nlinarith only [hN,Nat.mul_le_mul_left N hN]
  have impossible {r s : ℕ} (rs : r<s) (hr : N^2<p^r) (hs : p^s<(N+1)^2) : False := by
    have d := Nat.pow_le_pow_right (show 0<p by omega) (show r+1 ≤ s by omega)
    rw [pow_succ] at d
    have c := Nat.mul_le_mul_left (p^r) hp
    omega
  obtain ⟨al,au⟩ := mem_Ioo.mp a
  obtain ⟨bl,bu⟩ := mem_Ioo.mp b
  rcases lt_trichotomy e f with lt|eq|gt
  · exact (impossible lt al bu).elim
  · rw [eq]
  · exact (impossible gt bl au).elim

theorem omitted_mass (N : ℕ) (hN : 3 ≤ N) :
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => ¬k.Coprime 30), Λ k) ≤ 930 := by
  classical
  let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => ¬k.Coprime 30)
  let P := C.filter (fun k => Λ k ≠ 0)
  have repre (k : {k // k ∈ P}) : ∃ p e : ℕ, p.Prime ∧ e ≠ 0 ∧ p^e=k.val ∧ p≤30 := by
    obtain ⟨hc,nz⟩ := mem_filter.mp k.property
    obtain ⟨_,bad⟩ := mem_filter.mp hc
    obtain ⟨p,e,pp,pe,eq⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp nz)
    have non : ¬p.Coprime 30 := by intro cp; apply bad; rw [← eq]; exact cp.pow_left e
    have div : p ∣ 30 := by simpa only [pp.coprime_iff_not_dvd,not_not] using non
    exact ⟨p,e,pp,by omega,eq,Nat.le_of_dvd (by decide) div⟩
  choose p e pp pe repr upper using repre
  have count : P.card ≤ 31 := by
    rw [← card_attach (s:=P),← card_range 31]
    apply card_le_card_of_injOn p (fun k _ => mem_range.mpr (by have := upper k; omega))
    intro k _ l _ eq
    have a := (mem_filter.mp (mem_filter.mp k.property).1).1
    have b := (mem_filter.mp (mem_filter.mp l.property).1).1
    have ea : p k^e k=k.val := repr k
    have eb : p k^e l=l.val := by rw [eq,repr l]
    have z := same_power_base hN (pp k).two_le (by rwa [ea]) (by rwa [eb])
    exact Subtype.ext (ea.symm.trans (z.trans eb))
  have each (k) (hk : k ∈ P) : Λ k ≤ 30 := by
    let z : {k // k ∈ P} := ⟨k,hk⟩
    have h : Λ k=Real.log (p z:ℝ) := by
      rw [← show p z^e z=k from repr z,vonMangoldt_apply_pow (pe z),vonMangoldt_apply_prime (pp z)]
    have b : (p z:ℝ) ≤ 30 := by exact_mod_cast upper z
    exact h.le.trans ((Real.log_le_sub_one_of_pos (show 0<(p z:ℝ) by exact_mod_cast (pp z).pos)).trans (by linarith))
  have eq : (∑ k ∈ P, Λ k)=∑ k ∈ C, Λ k :=
    sum_filter_of_ne (fun _ _ h => h)
  change (∑ k ∈ C, Λ k) ≤ _
  rw [← eq]
  have u := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at u
  have cnt : (P.card:ℝ) ≤ 31 := by exact_mod_cast count
  linarith

theorem mass_le_difference (N : ℕ) (hN : 3 ≤ N) :
    let I := Ioo (N^2) ((N+1)^2)
    let C := I.filter (fun k => k.Coprime 30)
    let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
    let w (a : ℕ × ℕ) := (Real.log a.2-Real.log a.1)/2
    (∑ k ∈ I, Λ k)-930 ≤
      (∑ k ∈ C, ∑ a ∈ P k, (liouville a.1:ℝ)*w a)-
      (∑ k ∈ C, ∑ a ∈ P k, (liouville a.2:ℝ)*w a) := by
  classical
  dsimp only
  let I := Ioo (N^2) ((N+1)^2)
  let C := I.filter (fun k => k.Coprime 30)
  let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
  let w (a : ℕ × ℕ) := (Real.log a.2-Real.log a.1)/2
  have each (k) (hk : k ∈ C) : Λ k ≤ ∑ a ∈ P k, ((liouville a.1:ℝ)-liouville a.2)*w a := by
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hk).1
    have ns : ¬IsSquare k := by
      rintro ⟨t,rfl⟩
      rcases le_or_gt t N with ht|ht
      · exact (not_le_of_gt hl) (by simpa [pow_two] using Nat.mul_le_mul ht ht)
      · exact (not_le_of_gt hu) (by simpa [pow_two] using Nat.mul_le_mul ht ht)
    rw [show (∑ a ∈ P k, ((liouville a.1:ℝ)-liouville a.2)*w a) = _ from
      OMA.R_oeis_a053001_R2.nonsquare_weight ns]
    have one : (1,k) ∈ k.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,by omega⟩
    have z := single_le_sum (s:=k.divisorsAntidiagonal)
      (f:=fun a : ℕ × ℕ => if IsSquare a.1 then Λ a.2 else 0)
      (fun a _ => by split <;> simp [vonMangoldt_nonneg]) one
    simpa using z
  have kept := sum_le_sum each
  simp only [sub_mul,sum_sub_distrib] at kept
  have miss := omitted_mass N hN
  have total := sum_filter_add_sum_filter_not I (fun k => k.Coprime 30) (fun k => Λ k)
  change (∑ k ∈ C, Λ k)+_=_ at total
  change (∑ k ∈ I, Λ k)-930 ≤ _
  linarith only [total,miss,kept]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem four_shifts_give_global_tails (correlations : ∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let values (b : ℕ) := (((range t).sort (· ≤ ·)).map (fun j => b+j+1)).map moebius
      64*(∑ b ∈ range (2^i), (((values b).sublistsLen 4).map List.prod).sum) ≤
        ((2^(40+i/100)*2^i*t^2:ℕ):ℤ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)) : (∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let W (b : ℕ) : ℤ := ∑ j ∈ range t, moebius (b+j+1)
      1024*(K:ℝ)*(∑ b ∈ Ico (2^(11*s)) (2^i),
        max (-(W b:ℝ)-2*((t:ℝ)/(256*(i:ℝ)^2))) 0) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)) := by
  let cut1 (s : ℕ) := (19*(s+1)+3)/4

  let cut2 (s : ℕ) := (43*(s+1)+5)/6

  let cut3 (s : ℕ) := (42*(s+1)+4)/5

  let exponent (s j : ℕ) := 10*s-j-s/20

  let T (s j : ℕ) := 2^(exponent s j)

  let admissible (s i j : ℕ) : Prop :=
    11*(s+1) ≤ i ∧ i ≤ 20*(s+1) ∧
    17+(s/128-5)+j+exponent s j ≤ 10*s ∧
    10+17*3+40+i/100+i+(s/128-5)*7 ≤ 10*s+2*exponent s j

  have bands {s : ℕ} (hs : 2240 ≤ s) :
      let E := 20*(s+1)
      admissible s E (cut1 s) ∧ admissible s (E-cut1 s) (cut2 s) ∧
      admissible s (E-cut2 s) (cut3 s) ∧ admissible s (E-cut3 s) (9*(s+1)) := by
    dsimp [admissible,cut1,cut2,cut3,exponent]
    refine ⟨?_,?_,?_,?_⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

  have scale {s i j : ℕ} (hs : 2240 ≤ s) (h : admissible s i j) :
      1024*(s+1)*(256*i^2)^3*(2^(40+i/100)*2^i) ≤ 2^(10*s)*(T s j)^2 := by
    have hk := K_bound hs
    have comp := Nat.pow_le_pow_left h.2.1 2
    have c : 256*i^2 ≤ 2^17*(s+1)^2 := by nlinarith only [comp,Nat.zero_le ((s+1)^2)]
    calc
      _ ≤ 1024*(s+1)*(2^17*(s+1)^2)^3*(2^(40+i/100)*2^i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 3))
      _ = 2^(10+17*3+40+i/100+i)*(s+1)^7 := by
        simp only [pow_add,Nat.mul_pow]
        ring
      _ ≤ 2^(10+17*3+40+i/100+i)*(2^(s/128-5))^7 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 7)
      _ = 2^(10+17*3+40+i/100+i+(s/128-5)*7) := by rw [← pow_mul,← pow_add]
      _ ≤ 2^(10*s+2*exponent s j) := Nat.pow_le_pow_right (by decide) h.2.2.2
      _ = _ := by dsimp [T]; rw [← pow_mul,← pow_add,Nat.mul_comm 2 (exponent s j)]

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  let es (k : ℕ) (l : List ℤ) : ℤ := ((l.sublistsLen k).map List.prod).sum

  let sqMass (l : List ℤ) : ℤ := (l.map (fun a => a^2)).sum

  have es_cons (k : ℕ) (a : ℤ) (l : List ℤ) :
      es (k+1) (a::l) = es (k+1) l + a*es k l := by
    have mult (t : List (List ℤ)) :
        (t.map (fun r => a*r.prod)).sum = a*(t.map List.prod).sum := by
      induction t with
      | nil => simp
      | cons r rs ih => simp [ih,mul_add]
    simp only [es,List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map]
    exact congrArg (_+·) (mult _)

  have first_es (l : List ℤ) : es 1 l=l.sum := by
    simp [es,List.sublistsLen_one,List.map_map,Function.comp_def]

  have identities (l : List ℤ) (ternary : ∀ a ∈ l, a=-1 ∨ a=0 ∨ a=1) :
      2*es 2 l = l.sum^2-sqMass l ∧
      6*es 3 l = l.sum^3-3*l.sum*sqMass l+2*l.sum ∧
      24*es 4 l = l.sum^4-6*l.sum^2*sqMass l+3*(sqMass l)^2+8*l.sum^2-6*sqMass l := by
    induction l with
    | nil => norm_num [es,sqMass]
    | cons a l ih =>
      obtain ⟨h2,h3,h4⟩ := ih (fun b hb => ternary b (List.mem_cons_of_mem a hb))
      have hq : sqMass (a::l)=a^2+sqMass l := rfl
      rw [es_cons 1,es_cons 2,es_cons 3,first_es,hq,List.sum_cons]
      rcases ternary a (List.mem_cons_self ..) with rfl|rfl|rfl <;>
        refine ⟨?_,?_,?_⟩ <;> norm_num1 <;> linarith only [h2,h3,h4]

  have distinct_fourth (l : List ℤ) (ternary : ∀ a ∈ l, a=-1 ∨ a=0 ∨ a=1) :
      l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l := by
    have h := (identities l ternary).2.2
    nlinarith only [h,sq_nonneg (l.sum^2-6*sqMass l),sq_nonneg l.sum]

  have mobius_fourth (indices : List ℕ) :
      let l := indices.map (fun i => moebius i)
      l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l := by
    apply distinct_fourth
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rcases moebius_eq_or i with h|h|h <;> simp [h]

  have sqmass_card (ids : List ℕ) :
      sqMass (ids.map moebius) ≤ (ids.length:ℤ) := by
    induction ids with
    | nil => simp [sqMass]
    | cons i l ih =>
      change moebius i^2+sqMass (l.map moebius) ≤ ↑(l.length+1)
      push_cast
      rcases moebius_eq_or i with h|h|h <;> rw [h] <;> linarith only [ih]

  have sqmass_nonneg (l : List ℤ) : 0 ≤ sqMass l := by
    induction l with
    | nil => simp [sqMass]
    | cons a l ih => exact add_nonneg (sq_nonneg a) ih

  let bandExcess (s i T : ℕ) (τ : ℝ) : ℝ :=
    ∑ b ∈ Ico (2^(11*s)) (2^i), max (-(mobiusWindow T b:ℝ)-τ) 0

  let fourthThreshold (i t : ℕ) : ℝ := (t:ℝ)/(256*(i:ℝ)^2)

  let fourthMoment (i t : ℕ) : ℝ :=
    ∑ b ∈ range (2^i), (max (-(mobiusWindow t b:ℝ)-fourthThreshold i t) 0)^4

  let fourthBound (i t : ℕ) : Prop :=
    fourthMoment i t ≤ ((2^(40+i/100)*2^i:ℕ):ℝ)*(t:ℝ)^2

  let tailBound (s i t : ℕ) : Prop :=
    1024*((s+1:ℕ):ℝ)*bandExcess s i t (2*fourthThreshold i t) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)

  have moment_tail {s i j : ℕ} (hs : 2240 ≤ s) (band : admissible s i j)
      (moment : fourthBound i (T s j)) : tailBound s i (T s j) := by
    have il := band.1
    let K := s+1
    let a := fourthThreshold i (T s j)
    let D := bandExcess s i (T s j) (2*a)
    let c := 256*(i:ℝ)^2
    let U := Ico (2^(11*s)) (2^i)
    let u := fun b => -(mobiusWindow (T s j) b:ℝ)
    have iPos : 0 < i := by omega
    have hc : 0 < c := by dsimp [c]; positivity
    have ht : 0 < (T s j:ℝ) := by dsimp [T]; positivity
    have hk : 0 ≤ (K:ℝ) := by positivity
    have apos : 0 ≤ a := (div_pos ht hc).le
    have partialBound : (∑ b ∈ U, (max (u b-a) 0)^4) ≤ fourthMoment i (T s j) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        exact mem_range.mpr (mem_Ico.mp hb).2
      · intro b _ _
        positivity
    have smoothing : D*(T s j:ℝ)^3 ≤ c^3*fourthMoment i (T s j) :=
      (clipped_moment U u ht hc).trans
        (mul_le_mul_of_nonneg_left partialBound (pow_nonneg hc.le 3))
    have scale : 1024*(K:ℝ)*c^3*((2^(40+i/100)*2^i:ℕ):ℝ) ≤
        ((2^(10*s):ℕ):ℝ)*(T s j:ℝ)^2 := by
      dsimp [c]
      exact_mod_cast scale hs band
    exact transfer hk ht hc.le smoothing moment scale

  let fourBounds (s : ℕ) : Prop :=
    let E := 20*(s+1)
    fourthBound E (T s (cut1 s)) ∧ fourthBound (E-cut1 s) (T s (cut2 s)) ∧
      fourthBound (E-cut2 s) (T s (cut3 s)) ∧ fourthBound (E-cut3 s) (T s (9*(s+1)))

  let allTails (s : ℕ) : Prop :=
    let E := 20*(s+1)
    tailBound s E (T s (cut1 s)) ∧ tailBound s (E-cut1 s) (T s (cut2 s)) ∧
      tailBound s (E-cut2 s) (T s (cut3 s)) ∧ tailBound s (E-cut3 s) (T s (9*(s+1)))

  let shifts (b t : ℕ) := ((range t).sort (· ≤ ·)).map (fun j => b+j+1)

  let fourCorrelation (i t : ℕ) : ℤ :=
    ∑ b ∈ range (2^i), es 4 ((shifts b t).map moebius)

  let correlationBound (i t : ℕ) : Prop :=
    64*fourCorrelation i t ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ)

  have window_le_corr (b t : ℕ) (ht : 1 ≤ t) :
      (mobiusWindow t b)^4 ≤ 48*es 4 ((shifts b t).map moebius)+42*(t:ℤ)^2 := by
    let l := (shifts b t).map moebius
    have eq : mobiusWindow t b = l.sum := by
      have h := List.sum_toFinset (fun j => moebius (b+j+1)) ((range t).sort_nodup (· ≤ ·))
      have r : (List.range t).toFinset = range t := by ext k; simp
      simpa [r,l,shifts,mobiusWindow,window,List.map_map,Function.comp_def] using h
    have m := mobius_fourth (shifts b t)
    change l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l at m
    have lb := sqmass_nonneg l
    have ub : sqMass l ≤ t := by simpa [l,shifts] using sqmass_card (shifts b t)
    have sq := pow_le_pow_left₀ lb ub 2
    have ti : 1 ≤ (t:ℤ) := by exact_mod_cast ht
    have t2 : (t:ℤ) ≤ (t:ℤ)^2 := by nlinarith only [mul_nonneg (show 0 ≤ (t:ℤ)-1 by omega) (show 0 ≤ (t:ℤ) by omega)]
    rw [eq]
    nlinarith only [m,sq,ub,t2]

  have fourth_of_correlation (i t : ℕ) (ht : 1 ≤ t) (corr : correlationBound i t) :
      fourthBound i t := by
    classical
    have base := sum_le_sum (s := range (2^i)) (fun b _ => window_le_corr b t ht)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at base
    change (∑ b ∈ range (2^i), (mobiusWindow t b)^4) ≤
      48*fourCorrelation i t+42*(((2^i:ℕ):ℤ)*(t:ℤ)^2) at base
    have big : (168:ℕ) ≤ 2^(40+i/100) :=
      (by decide : 168 ≤ 2^40).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have diag : 168*(2^i:ℕ)*t^2 ≤ 2^(40+i/100)*2^i*t^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)
    have diag' : (168:ℤ)*((2^i:ℕ):ℤ)*(t:ℤ)^2 ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) := by exact_mod_cast diag
    change 64*fourCorrelation i t ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) at corr
    have full : (∑ b ∈ range (2^i), (mobiusWindow t b)^4) ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) := by
      linarith only [base,diag',corr]
    have fullR : (∑ b ∈ range (2^i), (mobiusWindow t b:ℝ)^4) ≤
        ((2^(40+i/100)*2^i:ℕ):ℝ)*(t:ℝ)^2 := by exact_mod_cast full
    apply le_trans _ fullR
    apply sum_le_sum
    intro b _
    have hz : 0 ≤ fourthThreshold i t := by dsimp only [fourthThreshold]; positivity
    have le : max (-(mobiusWindow t b:ℝ)-fourthThreshold i t) 0 ≤ |(mobiusWindow t b:ℝ)| := by
      apply max_le _ (abs_nonneg _)
      linarith only [neg_le_abs (mobiusWindow t b:ℝ),hz]
    simpa only [(by decide : Even 4).pow_abs] using pow_le_pow_left₀ (le_max_right ..) le 4

  let fourCorrelationBounds (s : ℕ) : Prop :=
    let E := 20*(s+1)
    correlationBound E (T s (cut1 s)) ∧ correlationBound (E-cut1 s) (T s (cut2 s)) ∧
      correlationBound (E-cut2 s) (T s (cut3 s)) ∧ correlationBound (E-cut3 s) (T s (9*(s+1)))

  have four_moments_of_correlations {s : ℕ} (h : fourCorrelationBounds s) : fourBounds s := by
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) a, fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) b,
      fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) c, fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) d⟩

  intro s hs
  obtain ⟨ba,bb,bc,bd⟩ := bands hs
  have m : fourCorrelationBounds s := correlations s hs
  obtain ⟨ma,mb,mc,md⟩ := four_moments_of_correlations m
  show allTails s
  exact ⟨moment_tail hs ba ma,moment_tail hs bb mb,moment_tail hs bc mc,moment_tail hs bd md⟩

theorem unweighted_deficit_suffices (estimate : ∀ n : ℕ, 2^22400 ≤ n →
    let K := n.log2/10+1
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let l (m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))
    let r (m : ℕ) := (n^2-1)/m
    let V (m : ℕ) : ℤ := ∑ d ∈ Ioc (l m) (r m), moebius d
    40*(K:ℝ)*((∑ m ∈ M.filter (fun m => V m < 0), -V m : ℤ):ℝ) ≤ n) : H4 := by
  intro n large
  let s := n.log2/10
  let K := s+1
  let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
  let V := fun m : ℕ => ∑ d ∈ Ioc (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m), moebius d
  let I := M.filter (fun m => V m < 0)
  obtain ⟨_,_,upper⟩ := explicit_scale n large
  have h := estimate n large
  change 40*(K:ℝ)*((∑ m ∈ I, -V m:ℤ):ℝ) ≤ n at h
  push_cast at h
  have bound (m : ℕ) (hm : m ∈ I) :
      (-(V m:ℝ))*Real.log m ≤ 7*(K:ℝ)*(-(V m:ℝ)) := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hm
    obtain ⟨pos,le⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have z : (m:ℝ) ≤ (2:ℝ)^(10*K) := by exact_mod_cast le.trans upper.le
    have q := Real.log_le_log (show 0 < (m:ℝ) by exact_mod_cast pos) z
    rw [Real.log_pow] at q
    push_cast at q
    have t := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ 10*(K:ℝ) by positivity)
    have vv : (V m:ℝ) ≤ 0 := by exact_mod_cast hv.le
    rw [mul_comm (7*(K:ℝ))]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [q,t]) (by linarith)
  have b := sum_le_sum bound
  rw [←mul_sum] at b
  change (∑ m ∈ I, (-(V m:ℝ))*Real.log m) ≤ 7*(n:ℝ)/40
  linarith only [h,b]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem global_tails_suffice (all : ∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let W (b : ℕ) : ℤ := ∑ j ∈ range t, moebius (b+j+1)
      1024*(K:ℝ)*(∑ b ∈ Ico (2^(11*s)) (2^i),
        max (-(W b:ℝ)-2*((t:ℝ)/(256*(i:ℝ)^2))) 0) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)) : H4 := by
  apply unweighted_deficit_suffices
  let cut1 (s : ℕ) := (19*(s+1)+3)/4

  let cut2 (s : ℕ) := (43*(s+1)+5)/6

  let cut3 (s : ℕ) := (42*(s+1)+4)/5

  let exponent (s j : ℕ) := 10*s-j-s/20

  let T (s j : ℕ) := 2^(exponent s j)

  let admissible (s i j : ℕ) : Prop :=
    11*(s+1) ≤ i ∧ i ≤ 20*(s+1) ∧
    17+(s/128-5)+j+exponent s j ≤ 10*s ∧
    10+17*3+40+i/100+i+(s/128-5)*7 ≤ 10*s+2*exponent s j

  have bands {s : ℕ} (hs : 2240 ≤ s) :
      let E := 20*(s+1)
      admissible s E (cut1 s) ∧ admissible s (E-cut1 s) (cut2 s) ∧
      admissible s (E-cut2 s) (cut3 s) ∧ admissible s (E-cut3 s) (9*(s+1)) := by
    dsimp [admissible,cut1,cut2,cut3,exponent]
    refine ⟨?_,?_,?_,?_⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

  have edge {s i j : ℕ} (hs : 2240 ≤ s) (h : admissible s i j) :
      100000*(s+1)*2^j*T s j ≤ 2^(10*s) := by
    have hk := K_bound hs
    calc
      _ ≤ 2^17*2^(s/128-5)*2^j*2^(exponent s j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hk))
      _ = 2^(17+(s/128-5)+j+exponent s j) := by rw [← pow_add,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h.2.2.1

  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  have smooth (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (l r T : ℕ) :
      |(∑ b ∈ Ico l r, window f T b) - (T:ℤ)*window f (r-l) l| ≤ 2*(T:ℤ)^2 := by
    rw [sum_Ico_eq_sum_range]
    dsimp only [window]
    rw [sum_comm]
    exact weighted_shifts f hf l (r-l) T

  have signed_family (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun q => Ico (l q) (r q)))
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (T : ℕ) :
      (T:ℤ)*(∑ q ∈ I, -window f (r q-l q) (l q)) ≤
        2*(I.card:ℤ)*(T:ℤ)^2 +
          ∑ b ∈ I.biUnion (fun q => Ico (l q) (r q)), -window f T b := by
    rw [sum_biUnion disj, mul_sum]
    have each (q : ℕ) : (T:ℤ)*(-window f (r q-l q) (l q)) ≤
        2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b := by
      rw [sum_neg_distrib, mul_neg]
      have s := (le_abs_self _).trans (smooth f hf (l q) (r q) T)
      linarith
    have all := sum_le_sum (s := I) (fun q _ => each q)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using
      (show (∑ q ∈ I, (T:ℤ)*(-window f (r q-l q) (l q))) ≤
        ∑ q ∈ I, (2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b) from all) |>.trans_eq (by
          simp [sum_add_distrib]; ring)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  have as_window (n m : ℕ) : middleValue n m =
      mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m) := by
    let l := leftEnd n m
    let r := rightEnd n m
    change (∑ d ∈ Ioc l r, moebius d) = ∑ j ∈ range (r-l), moebius (l+j+1)
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have m_bounds {n s m : ℕ} (hn : 0 < n) (upper : n < 2^(10*(s+1)))
      (hm : m ∈ cofactors n) :
      m ≤ 2^(9*(s+1)) ∧ rightEnd n m ≤ 2^(20*(s+1)) := by
    obtain ⟨⟨mp,mn⟩,small⟩ := (show (1 ≤ m ∧ m ≤ n) ∧ m^10 ≤ n^9 by
      simpa [cofactors] using hm)
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
      apply small.trans
      apply (Nat.pow_le_pow_left upper.le 9).trans_eq
      simp only [← pow_mul]
      congr 1
      omega
    · calc
        rightEnd n m ≤ n^2 := (Nat.div_le_self ..).trans (Nat.sub_le ..)
        _ ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left upper.le 2
        _ = _ := by rw [← pow_mul]; congr 1; omega

  have separated {n s : ℕ} (large : 96 ≤ s) (low : 2^(10*s) ≤ n)
      (upper : n < 2^(10*(s+1))) {u v : ℕ} (hu : u ∈ cofactors n) (uv : u < v) :
      rightEnd n v ≤ leftEnd n u := by
    have n4 : 4 ≤ n := (show 2^2 ≤ 2^(10*s) from Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have up := (m_bounds (by omega) upper hu).1
    have order : 4*u ≤ n := by
      calc
        _ ≤ 2^2*2^(9*(s+1)) := Nat.mul_le_mul_left 4 up
        _ = 2^(2+9*(s+1)) := (pow_add ..).symm
        _ ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have un := (mem_Icc.mp (mem_filter.mp hu).1).1
    have e : n-1+1=n := by omega
    have sq := congrArg (fun a : ℕ => a^2) e
    have x := Nat.mul_le_mul_right n order
    have width : (2*n)*u ≤ (n-1)^2 := by nlinarith only [x,sq,n4,e,sq_nonneg (n-1:ℤ)]
    dsimp only [rightEnd, leftEnd]
    apply le_trans _ (le_max_left _ _)
    apply (Nat.div_le_div_right _).trans (right_le_left un uv width)
    nlinarith only [sq,e, Nat.sub_le (n^2) 1]

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  let bandExcess (s i T : ℕ) (τ : ℝ) : ℝ :=
    ∑ b ∈ Ico (2^(11*s)) (2^i), max (-(mobiusWindow T b:ℝ)-τ) 0

  have group_raw (I : Finset ℕ) {s n i T : ℕ} (τ : ℝ) (hz : 0 ≤ τ)
      (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n) (hi : n < 2^(10*(s+1)))
      (sub : I ⊆ cofactors n) (endBound : ∀ m ∈ I, rightEnd n m ≤ 2^i) :
      (T:ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤
        2*(I.card:ℝ)*(T:ℝ)^2+40*(n:ℝ)*((s+1:ℕ):ℝ)*τ+bandExcess s i T τ := by
    classical
    let K := s+1
    let U := I.biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
    let W := fun b => (mobiusWindow T b:ℝ)
    let D := bandExcess s i T τ
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (leftEnd n m) (rightEnd n m)) := by
      intro u hu v hv ne
      apply disjoint_left.mpr
      intro b bu bv
      have l := mem_Ico.mp bu
      have r := mem_Ico.mp bv
      rcases lt_or_gt_of_ne ne with h|h
      · have := separated hs lo hi (sub hu) h
        omega
      · have := separated hs lo hi (sub hv) h
        omega
    have low : 2^(11*s) ≤ Nat.nthRoot 10 (n^11) := by
      apply (Nat.le_nthRoot_iff (by decide : 10≠0)).mpr
      calc
        _ = (2^(10*s))^11 := by simp only [← pow_mul]; congr 1; omega
        _ ≤ n^11 := Nat.pow_le_pow_left lo 11
    have inc : U ⊆ Ico (2^(11*s)) (2^i) := by
      intro b hb
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hb
      obtain ⟨l,r⟩ := mem_Ico.mp hb
      exact mem_Ico.mpr ⟨low.trans ((le_max_right ..).trans l),r.trans_le (endBound m hm)⟩
    have card : (U.card:ℝ) ≤ 40*(n:ℝ)*K := by
      dsimp [U]
      rw [card_biUnion disj]
      simp_rw [Nat.card_Ico]
      simpa [K] using length_sum hn hi sub
    have signed := signed_family I (leftEnd n) (rightEnd n) disj
      _ abs_mobius T
    change (T:ℤ)*(∑ m ∈ I, -mobiusWindow
      (rightEnd n m-leftEnd n m) (leftEnd n m)) ≤
      2*(I.card:ℤ)*(T:ℤ)^2+∑ b ∈ U, -mobiusWindow T b at signed
    simp_rw [← as_window] at signed
    have sig : (T:ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤
      2*(I.card:ℝ)*(T:ℝ)^2+∑ b ∈ U, -W b := by dsimp [W]; exact_mod_cast signed
    have each (b : ℕ) : -W b ≤ τ+max (-W b-τ) 0 := by linarith [le_max_left (-W b-τ) 0]
    have upper := sum_le_sum (s := U) (fun b _ => each b)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at upper
    have extend : (∑ b ∈ U, max (-W b-τ) 0) ≤ D :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_right ..)
    have c := mul_le_mul_of_nonneg_right card hz
    change _ ≤ 2*(I.card:ℝ)*(T:ℝ)^2+40*(n:ℝ)*(K:ℝ)*τ+D
    linarith only [sig,upper,extend,c]

  have end_from_cofactor {s n m j : ℕ} (hi : n < 2^(10*(s+1)))
      (hj : j ≤ 20*(s+1)) (hm : 2^j ≤ m) : rightEnd n m ≤ 2^(20*(s+1)-j) := by
    have hm' : 0 < m := (show 0 < 2^j by positivity).trans_le hm
    have sq : n^2 ≤ 2^(20*(s+1)) := calc
      n^2 ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left hi.le 2
      _ = _ := by rw [← pow_mul]; congr 1; omega
    have l : rightEnd n m*2^j ≤ n^2 := (Nat.mul_le_mul_left _ hm).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le ..))
    have total := l.trans sq
    have eq : 2^(20*(s+1)-j)*2^j = 2^(20*(s+1)) := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [← eq] at total
    exact Nat.le_of_mul_le_mul_right total (by positivity)

  have card_of_cofactor_cap {n A : ℕ} (I : Finset ℕ) (sub : I ⊆ cofactors n)
      (bounds : ∀ m ∈ I, m ≤ A) : I.card ≤ A := by
    have inc : I ⊆ Icc 1 A := fun m hm =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (sub hm)).1).1,bounds m hm⟩
    simpa [Nat.card_Icc] using card_le_card inc

  let fourthThreshold (i t : ℕ) : ℝ := (t:ℝ)/(256*(i:ℝ)^2)

  let tailBound (s i t : ℕ) : Prop :=
    1024*((s+1:ℕ):ℝ)*bandExcess s i t (2*fourthThreshold i t) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)

  have tail_group {s n i j : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) (band : admissible s i j)
      (I : Finset ℕ) (sub : I ⊆ cofactors n)
      (ends : ∀ m ∈ I, rightEnd n m ≤ 2^i)
      (card : I.card ≤ 2^j) (rawTail : tailBound s i (T s j)) :
      160*((s+1:ℕ):ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤ n := by
    have il := band.1
    have edge := (Nat.mul_le_mul_right (T s j) (Nat.mul_le_mul_left (100000*(s+1)) card)).trans
      (edge hs band)
    let K := s+1
    let a := fourthThreshold i (T s j)
    let D := bandExcess s i (T s j) (2*a)
    let c := 256*(i:ℝ)^2
    have iPos : 0 < i := by omega
    have hc : 0 < c := by dsimp [c]; positivity
    have ht : 0 < (T s j:ℝ) := by dsimp [T]; positivity
    have hk : 0 ≤ (K:ℝ) := by positivity
    have apos : 0 ≤ a := (div_pos ht hc).le
    have rare : 1024*(K:ℝ)*D ≤ ((2^(10*s):ℕ):ℝ)*(T s j:ℝ) := rawTail
    have normal : 8192*(K:ℝ)^2*(2*a) ≤ T s j := by
      have il' : 11*(K:ℝ) ≤ i := by exact_mod_cast il
      have comp := pow_le_pow_left₀ (show 0 ≤ 11*(K:ℝ) by positivity) il' 2
      have cc : 16384*(K:ℝ)^2 ≤ c := by dsimp [c]; nlinarith only [comp,sq_nonneg (K:ℝ)]
      have id : c*a = T s j := by dsimp [c,a,fourthThreshold]; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right cc apos,id]
    apply four_group_charge (T := (T s j:ℝ)) (Q := (I.card:ℝ)) (D := D) (τ := 2*a) hk ht
    · positivity
    · exact_mod_cast edge.trans lo
    · exact normal
    · exact rare.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo) ht.le)
    · exact group_raw I (2*a) (by positivity) (by omega) lo hi sub ends

  let allTails (s : ℕ) : Prop :=
    let E := 20*(s+1)
    tailBound s E (T s (cut1 s)) ∧ tailBound s (E-cut1 s) (T s (cut2 s)) ∧
      tailBound s (E-cut2 s) (T s (cut3 s)) ∧ tailBound s (E-cut3 s) (T s (9*(s+1)))

  have strong_deficit {n s : ℕ} (hs : 2240 ≤ s)
      (lo : 2^(10*s) ≤ n) (hi : n < 2^(10*(s+1)))
      (moment : allTails s) : 40*((s+1:ℕ):ℝ)*((∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), -middleValue n m : ℤ):ℝ) ≤ n := by
    classical
    let K := s+1
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let A := I.filter (fun m => m ≤ 2^(cut1 s))
    let J := I.filter (fun m => ¬m ≤ 2^(cut1 s))
    let B := J.filter (fun m => m ≤ 2^(cut2 s))
    let L := J.filter (fun m => ¬m ≤ 2^(cut2 s))
    let C := L.filter (fun m => m ≤ 2^(cut3 s))
    let D := L.filter (fun m => ¬m ≤ 2^(cut3 s))
    have si : I ⊆ cofactors n := filter_subset ..
    have sa : A ⊆ cofactors n := (filter_subset ..).trans si
    have sj : J ⊆ cofactors n := (filter_subset ..).trans si
    have sb : B ⊆ cofactors n := (filter_subset ..).trans sj
    have sl : L ⊆ cofactors n := (filter_subset ..).trans sj
    have sc : C ⊆ cofactors n := (filter_subset ..).trans sl
    have sd : D ⊆ cofactors n := (filter_subset ..).trans sl
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have ca : A.card ≤ 2^(cut1 s) := card_of_cofactor_cap A sa (fun m hm => (mem_filter.mp hm).2)
    have cb : B.card ≤ 2^(cut2 s) := card_of_cofactor_cap B sb (fun m hm => (mem_filter.mp hm).2)
    have cc : C.card ≤ 2^(cut3 s) := card_of_cofactor_cap C sc (fun m hm => (mem_filter.mp hm).2)
    have cd : D.card ≤ 2^(9*K) := card_of_cofactor_cap D sd (fun m hm => (m_bounds hn hi (sd hm)).1)
    obtain ⟨ga,gb,gc,gd⟩ := bands hs
    obtain ⟨ma,mb,mc,md⟩ := moment
    have pa := tail_group hs lo hi ga A sa (fun m hm => (m_bounds hn hi (sa hm)).2) ca ma
    have pb := tail_group hs lo hi gb B sb (fun m hm => end_from_cofactor hi
      (by dsimp [cut1]; omega) ((lt_of_not_ge ((mem_filter.mp (mem_filter.mp hm).1).2)).le)) cb mb
    have pc := tail_group hs lo hi gc C sc (fun m hm => end_from_cofactor hi
      (by dsimp [cut2]; omega) ((lt_of_not_ge ((mem_filter.mp (mem_filter.mp hm).1).2)).le)) cc mc
    have pd := tail_group hs lo hi gd D sd (fun m hm => end_from_cofactor hi
      (by dsimp [cut3]; omega) ((lt_of_not_ge ((mem_filter.mp hm).2)).le)) cd md
    let f := fun m => -middleValue n m
    have s1 : (∑ m ∈ A, f m)+(∑ m ∈ J, f m)=∑ m ∈ I, f m := sum_filter_add_sum_filter_not I _ f
    have s2 : (∑ m ∈ B, f m)+(∑ m ∈ L, f m)=∑ m ∈ J, f m := sum_filter_add_sum_filter_not J _ f
    have s3 : (∑ m ∈ C, f m)+(∑ m ∈ D, f m)=∑ m ∈ L, f m := sum_filter_add_sum_filter_not L _ f
    have eq : ((∑ m ∈ I, f m:ℤ):ℝ) =
        ((∑ m ∈ A, f m:ℤ):ℝ)+((∑ m ∈ B, f m:ℤ):ℝ)+
        ((∑ m ∈ C, f m:ℤ):ℝ)+((∑ m ∈ D, f m:ℤ):ℝ) := by
      exact_mod_cast (by omega : (∑ m ∈ I, f m)=(∑ m ∈ A, f m)+(∑ m ∈ B, f m)+
        (∑ m ∈ C, f m)+(∑ m ∈ D, f m))
    have charge : 40*(K:ℝ)*((∑ m ∈ I, f m:ℤ):ℝ) ≤ n := by
      rw [eq]
      dsimp only [f]
      nlinarith only [pa,pb,pc,pd]
    exact charge

  intro n large
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  exact strong_deficit hs lo hi (all _ hs)

theorem four_shifts_suffice (correlations : ∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let values (b : ℕ) := (((range t).sort (· ≤ ·)).map (fun j => b+j+1)).map moebius
      64*(∑ b ∈ range (2^i), (((values b).sublistsLen 4).map List.prod).sum) ≤
        ((2^(40+i/100)*2^i*t^2:ℕ):ℤ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)) : H4 := global_tails_suffice (four_shifts_give_global_tails correlations)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem localized_pairs_suffice (pairs : ∀ n : ℕ, 2^22400 ≤ n →
    let K := n.log2/10+1
    let t := K^10
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    let A (h : ℕ) : ℤ := ∑ b ∈ U, moebius (b+1)*moebius (b+h+1)
    let C : ℤ := ∑ j ∈ range t, ((t-1-j:ℕ):ℤ)*A (j+1)
    4194304*(K:ℝ)^3*(C:ℝ) ≤ (n:ℝ)*(t:ℝ)^2) : H4 := by
  apply unweighted_deficit_suffices
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  have smooth (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (l r T : ℕ) :
      |(∑ b ∈ Ico l r, window f T b) - (T:ℤ)*window f (r-l) l| ≤ 2*(T:ℤ)^2 := by
    rw [sum_Ico_eq_sum_range]
    dsimp only [window]
    rw [sum_comm]
    exact weighted_shifts f hf l (r-l) T

  have signed_family (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun q => Ico (l q) (r q)))
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (T : ℕ) :
      (T:ℤ)*(∑ q ∈ I, -window f (r q-l q) (l q)) ≤
        2*(I.card:ℤ)*(T:ℤ)^2 +
          ∑ b ∈ I.biUnion (fun q => Ico (l q) (r q)), -window f T b := by
    rw [sum_biUnion disj, mul_sum]
    have each (q : ℕ) : (T:ℤ)*(-window f (r q-l q) (l q)) ≤
        2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b := by
      rw [sum_neg_distrib, mul_neg]
      have s := (le_abs_self _).trans (smooth f hf (l q) (r q) T)
      linarith
    have all := sum_le_sum (s := I) (fun q _ => each q)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using
      (show (∑ q ∈ I, (T:ℤ)*(-window f (r q-l q) (l q))) ≤
        ∑ q ∈ I, (2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b) from all) |>.trans_eq (by
          simp [sum_add_distrib]; ring)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  have as_window (n m : ℕ) : middleValue n m =
      mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m) := by
    let l := leftEnd n m
    let r := rightEnd n m
    change (∑ d ∈ Ioc l r, moebius d) = ∑ j ∈ range (r-l), moebius (l+j+1)
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have m_bounds {n s m : ℕ} (hn : 0 < n) (upper : n < 2^(10*(s+1)))
      (hm : m ∈ cofactors n) :
      m ≤ 2^(9*(s+1)) ∧ rightEnd n m ≤ 2^(20*(s+1)) := by
    obtain ⟨⟨mp,mn⟩,small⟩ := (show (1 ≤ m ∧ m ≤ n) ∧ m^10 ≤ n^9 by
      simpa [cofactors] using hm)
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
      apply small.trans
      apply (Nat.pow_le_pow_left upper.le 9).trans_eq
      simp only [← pow_mul]
      congr 1
      omega
    · calc
        rightEnd n m ≤ n^2 := (Nat.div_le_self ..).trans (Nat.sub_le ..)
        _ ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left upper.le 2
        _ = _ := by rw [← pow_mul]; congr 1; omega

  have separated {n s : ℕ} (large : 96 ≤ s) (low : 2^(10*s) ≤ n)
      (upper : n < 2^(10*(s+1))) {u v : ℕ} (hu : u ∈ cofactors n) (uv : u < v) :
      rightEnd n v ≤ leftEnd n u := by
    have n4 : 4 ≤ n := (show 2^2 ≤ 2^(10*s) from Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have up := (m_bounds (by omega) upper hu).1
    have order : 4*u ≤ n := by
      calc
        _ ≤ 2^2*2^(9*(s+1)) := Nat.mul_le_mul_left 4 up
        _ = 2^(2+9*(s+1)) := (pow_add ..).symm
        _ ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have un := (mem_Icc.mp (mem_filter.mp hu).1).1
    have e : n-1+1=n := by omega
    have sq := congrArg (fun a : ℕ => a^2) e
    have x := Nat.mul_le_mul_right n order
    have width : (2*n)*u ≤ (n-1)^2 := by nlinarith only [x,sq,n4,e,sq_nonneg (n-1:ℤ)]
    dsimp only [rightEnd, leftEnd]
    apply le_trans _ (le_max_left _ _)
    apply (Nat.div_le_div_right _).trans (right_le_left un uv width)
    nlinarith only [sq,e, Nat.sub_le (n^2) 1]

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  have neg_card_bound {n s : ℕ} (hn : 1 ≤ n) (hi : n < 2^(10*(s+1)))
      {I : Finset ℕ} (sub : I ⊆ cofactors n) : I.card ≤ 512*2^(9*s) := by
    let K := s+1
    let P := 2^(9*s)
    have eqQ : 2^(9*K) = 512*P := by
      dsimp [K,P]
      rw [Nat.mul_add,pow_add]
      ring
    change I.card ≤ 512*P
    rw [← eqQ]
    have inc : I ⊆ Icc 1 (2^(9*K)) := by
        intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (sub hm)).1).1,(m_bounds hn hi (sub hm)).1⟩
    simpa [Nat.card_Icc] using card_le_card inc

  let corr (U : Finset ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ := ∑ b ∈ U, f b * f (b+h)

  let fejer (U : Finset ℕ) (f : ℕ → ℤ) (T : ℕ) : ℤ :=
    ∑ j ∈ range T, ((T-1-j:ℕ):ℤ)*corr U f (j+1)

  have fejer_succ (U : Finset ℕ) (f : ℕ → ℤ) (t : ℕ) :
      fejer U f (t+1) = fejer U f t + ∑ j ∈ range t, corr U f (j+1) := by
    dsimp only [fejer]
    rw [sum_range_succ, ←sum_add_distrib]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro j hj
    have h : t-j = (t-1-j)+1 := by have := mem_range.mp hj; omega
    rw [h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

  have expandPair (U : Finset ℕ) (f : ℕ → ℤ) (t : ℕ) :
      (∑ b ∈ U, (window f (t+1) b)^2) =
      (∑ b ∈ U, (window f t b)^2) + 2*(∑ u ∈ range t, ∑ b ∈ U, f (b+u)*f (b+t)) +
      ∑ b ∈ U, (f (b+t))^2 := by
    have e (b : ℕ) : (window f (t+1) b)^2 =
        (window f t b)^2+2*(∑ u ∈ range t, f (b+u)*f (b+t))+(f (b+t))^2 := by
      simp only [window,sum_range_succ,←sum_mul]; ring
    simp_rw [e]
    simp only [sum_add_distrib,←mul_sum]
    rw [sum_comm (s := U) (t := range t)]

  have translate (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (l m) (r m)))
      (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (u h : ℕ) :
      let U := I.biUnion (fun m => Ico (l m) (r m))
      (∑ b ∈ U, f (b+u)*f (b+u+h)) ≤ corr U f h + 2*(I.card:ℤ)*u := by
    let g := fun x => f x*f (x+h)
    have hg (b : ℕ) : |g b| ≤ 1 := by
      dsimp [g]
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hf b) (hf (b+h)) (abs_nonneg _) zero_le_one
    have one (m : ℕ) : (∑ b ∈ Ico (l m) (r m), g (b+u)) ≤
        (∑ b ∈ Ico (l m) (r m), g b)+2*u := by
      rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
      have b := translate_bound g hg (l m) (r m-l m) u
      linarith only [(le_abs_self _).trans b]
    have all := sum_le_sum (s := I) (fun m _ => one m)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at all
    dsimp only [corr]
    rw [sum_biUnion disj,sum_biUnion disj]
    simpa [g,mul_left_comm,mul_comm,mul_assoc] using all

  have upper (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (l m) (r m)))
      (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (T : ℕ) :
      let U := I.biUnion (fun m => Ico (l m) (r m))
      (∑ b ∈ U, (window f T b)^2) ≤ (U.card:ℤ)*T + 2*fejer U f T + 4*(I.card:ℤ)*(T:ℤ)^3 := by
    let U := I.biUnion (fun m => Ico (l m) (r m))
    change (∑ b ∈ U, (window f T b)^2) ≤ (U.card:ℤ)*T + 2*fejer U f T + 4*(I.card:ℤ)*(T:ℤ)^3
    induction T with
    | zero => simp [window,fejer]
    | succ t ih =>
      have diag := sum_le_sum (s := U) (fun b _ =>
        (show (f (b+t))^2 ≤ 1 by
          have lo := (abs_le.mp (hf (b+t))).1
          have hi := (abs_le.mp (hf (b+t))).2
          nlinarith only [mul_nonneg (by linarith : 0 ≤ 1+f (b+t)) (by linarith : 0 ≤ 1-f (b+t))]))
      simp only [sum_const,nsmul_eq_mul,mul_one] at diag
      have pair (u : ℕ) (hu : u ∈ range t) : (∑ b ∈ U, f (b+u)*f (b+t)) ≤
          corr U f ((t-1-u)+1) + 2*(I.card:ℤ)*t := by
        have ut := mem_range.mp hu
        have x := translate I l r disj f hf u ((t-1-u)+1)
        have eq (b : ℕ) : b+u+((t-1-u)+1)=b+t := by omega
        simp only [eq] at x
        exact x.trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (show (u:ℤ) ≤ t by exact_mod_cast ut.le) (show (0:ℤ) ≤ 2*(I.card:ℤ) by positivity)) _)
      have p := sum_le_sum pair
      rw [sum_add_distrib, sum_range_reflect (fun j => corr U f (j+1)) t] at p
      simp only [sum_const,card_range,nsmul_eq_mul] at p
      rw [expandPair,fejer_succ]
      push_cast
      nlinarith only [ih,p,diag,Nat.cast_nonneg (α := ℤ) I.card,
        mul_nonneg (Nat.cast_nonneg (α := ℤ) I.card) (Nat.cast_nonneg (α := ℤ) t),
        mul_nonneg (Nat.cast_nonneg (α := ℤ) I.card) (sq_nonneg (t:ℤ))]

  let sites (n : ℕ) := (cofactors n).biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
  let energy (n T : ℕ) : ℝ := ∑ b ∈ sites n, (mobiusWindow T b:ℝ)^2

  have disjoint_sites {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) {I : Finset ℕ} (sub : I ⊆ cofactors n) :
      (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (leftEnd n m) (rightEnd n m)) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro b bu bv
    obtain ⟨lu,ru⟩ := mem_Ico.mp bu
    obtain ⟨lv,rv⟩ := mem_Ico.mp bv
    rcases lt_or_gt_of_ne ne with h|h
    · have := separated hs lo hi (sub hu) h
      omega
    · have := separated hs lo hi (sub hv) h
      omega

  have sites_card {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) : ((sites n).card:ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    dsimp only [sites]
    rw [card_biUnion (disjoint_sites hs lo hi Subset.rfl)]
    simp_rw [Nat.card_Ico]
    exact length_sum hn hi Subset.rfl

  have edge {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) : 2^31*(cofactors n).card*(s+1)^13 ≤ n := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have cap := neg_card_bound hn hi (I := cofactors n) Subset.rfl
    have hk := Nat.pow_le_pow_left (K_bound hs) 13
    calc
      _ ≤ 2^31*(512*2^(9*s))*(2^(s/128-5))^13 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) hk
      _ = 2^(40+9*s+(s/128-5)*13) := by
        rw [← pow_mul, show 2^31*(512*2^(9*s)) = 2^(40+9*s) by rw [pow_add]; ring,← pow_add]
      _ ≤ 2^(10*s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := lo

  have energy_charge {n K T Q D E V : ℝ} (hn : 0 ≤ n) (hk : 0 < K) (ht : 0 < T)
      (raw : T*D ≤ 2*Q*T^2 + V)
      (edgeCost : 1024*Q*K*T ≤ n)
      (normal : 1048576*K^3*E ≤ n*T^2)
      (young : 8192*K^2*T*V ≤ 40*n*K*T^2+16777216*K^4*E) :
      40*K*D ≤ n := by
    have a := mul_le_mul_of_nonneg_left raw (show 0 ≤ 8192*K^2*T by positivity)
    have b := mul_le_mul_of_nonneg_right edgeCost (show 0 ≤ K*T^2 by positivity)
    have c := mul_le_mul_of_nonneg_right normal hk.le
    have nn : 0 ≤ n*K*T^2 := by positivity
    apply le_of_mul_le_mul_right (a := K*T^2) _ (by positivity)
    nlinarith only [a,b,c,young,nn]

  have deficit_of_energy {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (normal : 1048576*((s+1:ℕ):ℝ)^3*energy n ((s+1)^10) ≤ (n:ℝ)*(((s+1)^10:ℕ):ℝ)^2) :
      40*((s+1:ℕ):ℝ)*((∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), -middleValue n m : ℤ):ℝ) ≤ n := by
    classical
    let K := s+1
    let T := K^10
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let U := I.biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
    let W := fun b => (mobiusWindow T b:ℝ)
    have sub : I ⊆ cofactors n := filter_subset ..
    have inc : U ⊆ sites n := by
      intro b hb
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨m,sub hm,hb⟩
    have uc : (U.card:ℝ) ≤ 40*(n:ℝ)*K :=
      (show (U.card:ℝ) ≤ (sites n).card by exact_mod_cast card_le_card inc).trans
        (by simpa [K] using sites_card (by omega) lo hi)
    have qe : 1024*I.card*K*T ≤ n := by
      have a : 1024 ≤ 2^31 := by decide
      calc
        _ ≤ 2^31*(cofactors n).card*K^11 := by
          dsimp [T]
          have h := Nat.mul_le_mul_right (K^11) (Nat.mul_le_mul a (card_le_card sub))
          nlinarith only [h]
        _ ≤ 2^31*(cofactors n).card*K^13 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp [K]; omega) (by decide))
        _ ≤ n := edge hs lo hi
    have sg := signed_family I (leftEnd n) (rightEnd n)
      (disjoint_sites (by omega) lo hi sub) _ abs_mobius T
    change (T:ℤ)*(∑ m ∈ I, -mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m)) ≤
      2*(I.card:ℤ)*(T:ℤ)^2+∑ b ∈ U, -mobiusWindow T b at sg
    simp_rw [← as_window] at sg
    have point (b : ℕ) : 8192*(K:ℝ)^2*T*(-W b) ≤ (T:ℝ)^2+16777216*(K:ℝ)^4*(W b)^2 := by
      nlinarith only [sq_nonneg ((T:ℝ)+4096*(K:ℝ)^2*W b)]
    have y := sum_le_sum (s := U) (fun b _ => point b)
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at y
    have e : ∑ b ∈ U, (W b)^2 ≤ energy n T :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _)
    refine energy_charge (n := (n:ℝ)) (K := (K:ℝ)) (Q := (I.card:ℝ)) (T := (T:ℝ)) (E := energy n T) (V := ∑ b ∈ U, -W b) (by positivity) (by dsimp [K]; positivity) (by dsimp [T,K]; positivity) ?_ ?_ normal ?_
    · dsimp [W]; exact_mod_cast sg
    · exact_mod_cast qe
    · have h := mul_le_mul_of_nonneg_right uc (sq_nonneg (T:ℝ))
      have j := mul_le_mul_of_nonneg_left e (show 0 ≤ 16777216*(K:ℝ)^4 by positivity)
      linarith only [y,h,j]

  let signedPairs (n T : ℕ) : ℤ :=
    fejer (sites n) (fun b => moebius (b+1)) T

  have energy_of_pairs {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (pairs : 4194304*((s+1:ℕ):ℝ)^3*(signedPairs n ((s+1)^10):ℝ) ≤ (n:ℝ)*(((s+1)^10:ℕ):ℝ)^2) :
      1048576*((s+1:ℕ):ℝ)^3*energy n ((s+1)^10) ≤ (n:ℝ)*(((s+1)^10:ℕ):ℝ)^2 := by
    let K := s+1
    let T := K^10
    let U := sites n
    let Q := (cofactors n).card
    have b := upper (cofactors n) (leftEnd n) (rightEnd n)
      (disjoint_sites (by omega) lo hi Subset.rfl) _ abs_mobius T
    have e : energy n T ≤ (U.card:ℝ)*T+2*(signedPairs n T:ℝ)+4*(Q:ℝ)*(T:ℝ)^3 := by
      change (∑ b ∈ U,(mobiusWindow T b:ℝ)^2) ≤ _
      change (∑ b ∈ U,(mobiusWindow T b)^2) ≤ (U.card:ℤ)*T+2*signedPairs n T+4*(Q:ℤ)*(T:ℤ)^3 at b
      exact_mod_cast b
    have qn : 2147483648*Q*K^3*T ≤ n := by
      convert edge hs lo hi using 1; dsimp [Q,T,K]; ring
    have d : 268435456*K^4 ≤ T := by
      have q : 32 ≤ K := by dsimp [K]; omega
      have r := Nat.mul_le_mul_right (K^4) (Nat.pow_le_pow_left q 6)
      dsimp [T]
      nlinarith only [r,Nat.zero_le (K^4)]
    have q : 2147483648*(Q:ℝ)*(K:ℝ)^3*T ≤ n := by exact_mod_cast qn
    have dg : 268435456*(K:ℝ)^4 ≤ T := by exact_mod_cast d
    have c : (U.card:ℝ) ≤ 40*(n:ℝ)*K := by simpa [U,K] using sites_card (by omega) lo hi
    change 4194304*(K:ℝ)^3*(signedPairs n T:ℝ) ≤ (n:ℝ)*(T:ℝ)^2 at pairs
    change 1048576*(K:ℝ)^3*energy n T ≤ (n:ℝ)*(T:ℝ)^2
    have v := mul_le_mul_of_nonneg_left e (show 0 ≤ 1048576*(K:ℝ)^3 by positivity)
    have w := mul_le_mul_of_nonneg_right c (show 0 ≤ (K:ℝ)^3*T by positivity)
    have z := mul_le_mul_of_nonneg_right dg (show 0 ≤ (n:ℝ)*T by positivity)
    have a := mul_le_mul_of_nonneg_right q (sq_nonneg (T:ℝ))
    nlinarith only [v,w,z,a,pairs,show 0 ≤ (n:ℝ)*(T:ℝ)^2 by positivity]

  intro n large
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  exact deficit_of_energy hs lo hi (energy_of_pairs hs lo hi (pairs n large))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem few_bad_lags_suffice (few : ∀ n : ℕ, 2^22400 ≤ n →
    let K := n.log2/10+1
    let t := K^10
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    let A (h : ℕ) : ℤ := ∑ b ∈ U, moebius (b+1)*moebius (b+h+1)
    let G := (range t).filter (fun j => j+1 < t ∧ n < 8388608*(K:ℤ)^3*A (j+1))
    536870912*K^4*G.card ≤ t) : H4 := by
  apply localized_pairs_suffice
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  let sites (n : ℕ) := (cofactors n).biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))

  have sites_card {n s : ℕ} (upper : n < 2^(10*(s+1))) (hn : 1 ≤ n) :
      ((sites n).card:ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have h : (sites n).card ≤ ∑ m ∈ cofactors n, (Ico (leftEnd n m) (rightEnd n m)).card := card_biUnion_le
    simp_rw [Nat.card_Ico] at h
    exact (show ((sites n).card:ℝ) ≤ ((∑ m ∈ cofactors n, (rightEnd n m-leftEnd n m):ℕ):ℝ) by exact_mod_cast h).trans
      (length_sum hn upper Subset.rfl)
  let corr (U : Finset ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ := ∑ b ∈ U, f b * f (b+h)

  let fejer (U : Finset ℕ) (f : ℕ → ℤ) (T : ℕ) : ℤ :=
    ∑ j ∈ range T, ((T-1-j:ℕ):ℤ)*corr U f (j+1)

  let signedPairs (n T : ℕ) : ℤ :=
    fejer (sites n) (fun b => moebius (b+1)) T

  let pairAt (n h : ℕ) : ℤ := corr (sites n) (fun b => moebius (b+1)) h

  let badLags (n K T : ℕ) : Finset ℕ :=
    (range T).filter (fun j => j+1 < T ∧ n < 8388608*(K:ℤ)^3*pairAt n (j+1))

  have corr_cap (n h : ℕ) : (pairAt n h:ℝ) ≤ (sites n).card := by
    have row (b : ℕ) : moebius (b+1)*moebius (b+h+1) ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_mobius b)
        (abs_mobius (b+h)) (abs_nonneg _) zero_le_one
    have a := sum_le_sum (s := sites n) (fun b _ => row b)
    simp only [sum_const,nsmul_eq_mul,mul_one] at a
    dsimp only [pairAt,corr]
    exact_mod_cast a

  have pairs_of_few {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) (T : ℕ)
      (few : 536870912*(s+1)^4*(badLags n (s+1) T).card ≤ T) :
      4194304*((s+1:ℕ):ℝ)^3*(signedPairs n T:ℝ) ≤ (n:ℝ)*(T:ℝ)^2 := by
    let K := s+1
    let G := badLags n K T
    let B := (n:ℝ)/(8388608*(K:ℝ)^3)
    let V := fun j => ((T-1-j:ℕ):ℝ)*(pairAt n (j+1):ℝ)
    have pos : 0 < 8388608*(K:ℝ)^3 := by dsimp [K]; positivity
    have bn : 0 ≤ B := div_nonneg (by positivity) pos.le
    have hB : 8388608*(K:ℝ)^3*B = n := by exact mul_div_cancel₀ _ pos.ne'
    have cap : ((sites n).card:ℝ) ≤ 40*(n:ℝ)*K := by simpa [K] using sites_card hi ((show 0 < 2^(10*s) by positivity).trans_le lo)
    have row (j : ℕ) (hj : j ∈ range T) : V j ≤ (T:ℝ)*B+
        (if j ∈ G then (T:ℝ)*(40*(n:ℝ)*K) else 0) := by
      have wt : ((T-1-j:ℕ):ℝ) ≤ T := by exact_mod_cast (show T-1-j ≤ T by omega)
      by_cases h : j ∈ G
      · rw [if_pos h]
        have m := (mul_le_mul_of_nonneg_left ((corr_cap n (j+1)).trans cap) (show (0:ℝ) ≤ ((T-1-j:ℕ):ℝ) by positivity)).trans (mul_le_mul_of_nonneg_right wt (show (0:ℝ) ≤ 40*(n:ℝ)*K by positivity))
        dsimp [V]
        nlinarith only [m,mul_nonneg (Nat.cast_nonneg (α := ℝ) T) bn]
      · rw [if_neg h,add_zero]
        by_cases ht : j+1 < T
        case neg =>
          have zero : T-1-j = 0 := by omega
          simpa [V,zero] using mul_nonneg (Nat.cast_nonneg (α := ℝ) T) bn
        have v : 8388608*(K:ℤ)^3*pairAt n (j+1) ≤ n :=
          le_of_not_gt (fun e => h (mem_filter.mpr ⟨hj,ht,e⟩))
        have v' : (pairAt n (j+1):ℝ) ≤ B := by
          apply (le_div_iff₀ pos).mpr
          rw [mul_comm]
          exact_mod_cast v
        exact mul_le_mul_of_nonneg_right wt bn |>.trans' (mul_le_mul_of_nonneg_left v' (by positivity))
    have z := sum_le_sum row
    have inc : G ⊆ range T := filter_subset ..
    have fix : (range T).filter (fun j => j ∈ G) = G := by ext j; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨inc h,h⟩⟩
    simp only [sum_add_distrib,←sum_filter,sum_const,card_range,nsmul_eq_mul,fix] at z
    have weights : (signedPairs n T:ℝ) = ∑ j ∈ range T, V j := by
      simp only [signedPairs,fejer,V,pairAt,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    rw [←weights] at z
    have f : 536870912*(K:ℝ)^4*(G.card:ℝ) ≤ T := by exact_mod_cast few
    have a := mul_le_mul_of_nonneg_right f (show 0 ≤ (n:ℝ)*T by positivity)
    have b := mul_le_mul_of_nonneg_right (le_of_eq hB) (sq_nonneg (T:ℝ))
    have c := mul_le_mul_of_nonneg_left z (show 0 ≤ 4194304*(K:ℝ)^3 by positivity)
    change 4194304*(K:ℝ)^3*(signedPairs n T:ℝ) ≤ (n:ℝ)*(T:ℝ)^2
    nlinarith only [a,b,c,show 0 ≤ (n:ℝ)*(T:ℝ)^2 by positivity]

  intro n large
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  exact pairs_of_few hs lo hi _ (few n large)

theorem site_test (n d : ℕ) (hn : 2 ≤ n) (hd : 0 < d) :
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    d-1 ∈ U ↔ n^11 < d^10 ∧ (n^2-1)%d < 2*n-2 := by
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  let sites (n : ℕ) := (cofactors n).biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))

  have mem_iff_multiple (n d : ℕ) (hn : 1 ≤ n) (hd : 0 < d) :
      d-1 ∈ sites n ↔ n^11 < d^10 ∧ ∃ m : ℕ, (n-1)^2 < d*m ∧ d*m < n^2 := by
    constructor
    · intro hx
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hx
      have mp := (mem_Icc.mp (mem_filter.mp hm).1).1
      obtain ⟨l,r⟩ := mem_Ico.mp hb
      have ll : (n-1)^2/m < d := lt_of_le_of_lt ((le_max_left ..).trans l) (by omega)
      have large : Nat.nthRoot 10 (n^11) < d := lt_of_le_of_lt ((le_max_right ..).trans l) (by omega)
      have ub : d ≤ (n^2-1)/m := by change d-1 < (n^2-1)/m at r; omega
      have h := (Nat.le_div_iff_mul_le mp).mp ub
      exact ⟨(Nat.nthRoot_lt_iff (by decide)).mp large,m,(Nat.div_lt_iff_lt_mul mp).mp ll,
        by
          have : 0<n^2 := by positivity
          omega⟩
    · rintro ⟨large,m,l,r⟩
      have mp : 0 < m := by by_contra! z; simp [show m=0 by omega] at l
      have cap : m^10 ≤ n^9 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < n^11 by positivity)
        calc
          n^11*m^10 ≤ d^10*m^10 := Nat.mul_le_mul_right _ large.le
          _ = (d*m)^10 := (Nat.mul_pow ..).symm
          _ ≤ (n^2)^10 := Nat.pow_le_pow_left r.le 10
          _ = n^11*n^9 := by ring
      have mn : m ≤ n := by
        by_contra! h
        have := Nat.pow_lt_pow_left h (by decide : 10≠0)
        have := Nat.pow_le_pow_right (n := n) hn (by decide : 9≤10)
        omega
      have a := (Nat.div_lt_iff_lt_mul mp).mpr l
      have b := (Nat.nthRoot_lt_iff (by decide : 10≠0)).mpr large
      have c := (Nat.le_div_iff_mul_le mp).mpr (show d*m ≤ n^2-1 by omega)
      exact mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,mn⟩,cap⟩,
        mem_Ico.mpr ⟨max_le (by omega) (by omega),by change d-1 < (n^2-1)/m; omega⟩⟩

  have mem_iff_remainder (n d : ℕ) (hn : 2 ≤ n) (hd : 0 < d) :
      d-1 ∈ sites n ↔ n^11 < d^10 ∧ (n^2-1)%d < 2*n-2 := by
    rw [mem_iff_multiple n d (by omega) hd]
    apply and_congr_right
    intro _
    have sum := Nat.mod_add_div (n^2-1) d
    have width : (n-1)^2 + (2*n-2) = n^2-1 := by
      have pred := Nat.sub_add_cancel (by omega : 1≤n)
      have sq := congrArg (fun x : ℕ => x^2) pred
      ring_nf at sq
      omega
    constructor
    · rintro ⟨m,l,r⟩
      have b := (Nat.le_div_iff_mul_le hd).mpr (show m*d ≤ n^2-1 by rw [Nat.mul_comm]; omega)
      have c := Nat.mul_le_mul_left d b
      omega
    · intro h
      have hn2 : 0<n^2 := by positivity
      exact ⟨(n^2-1)/d,by omega,by omega⟩

  exact mem_iff_remainder n d hn hd

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem larger_factor_of_small_divisors : H1 → H2 → (∀ n : ℕ, 2^22400 ≤ n →
    11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2),
      ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
        (moebius p.1:ℝ)*Real.log p.2) → H4 → OMA.R_oeis_a053001_R2.H4 := by
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have whole_large_sum (n : ℕ) (hn : 1≤n) :
      (∑ k ∈ Ioo ((n-1)^2) (n^2),
        ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => n^11 < p.1^10), (moebius p.1 : ℝ)*Real.log p.2) =
      ∑ m ∈ cofactors n, (middleValue n m:ℝ)*Real.log m := by
    classical
    let pairs (k : ℕ) := k.divisorsAntidiagonal.filter (fun p => n^11<p.1^10)
    let w (p : ℕ × ℕ) : ℝ := (moebius p.1 : ℝ)*Real.log p.2
    change (∑ k ∈ Ioo ((n-1)^2) (n^2), ∑ p ∈ pairs k, w p) = _
    dsimp only [middleValue]
    push_cast
    simp_rw [sum_mul]
    change _ = ∑ m ∈ cofactors n, ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), w (d,m)
    rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun a _ => ⟨a.2.2,a.2.1⟩) (fun b _ => ⟨b.2*b.1,(b.2,b.1)⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k,d,m⟩ h
      simp only [mem_sigma,mem_Ioo,pairs,mem_filter,Nat.mem_divisorsAntidiagonal] at h
      obtain ⟨⟨lo,hi⟩,⟨eq,kn⟩,big⟩ := h
      subst k
      have mp : 0 < m := by by_contra! hz; simp [show m=0 by omega] at kn
      have mb : m^10 ≤ n^9 := by
        have pos : 0<n^11 := by positivity
        apply (Nat.le_of_mul_le_mul_left _ pos)
        calc
          n^11*m^10 ≤ d^10*m^10 := Nat.mul_le_mul_right _ big.le
          _ = (d*m)^10 := (Nat.mul_pow ..).symm
          _ ≤ (n^2)^10 := Nat.pow_le_pow_left hi.le 10
          _ = n^11*n^9 := by ring
      have mn : m ≤ n := by
        by_contra! no
        have a := Nat.pow_lt_pow_left no (by decide : 10≠0)
        have b : n^9 ≤ n^10 := Nat.pow_le_pow_right hn (by decide)
        omega
      simp only [mem_sigma,cofactors,mem_filter,mem_Icc,mem_Ioc,leftEnd,max_lt_iff,rightEnd]
      exact ⟨⟨⟨mp,mn⟩,mb⟩,⟨(Nat.div_lt_iff_lt_mul mp).mpr lo,
        (Nat.nthRoot_lt_iff (by decide)).mpr big⟩,(Nat.le_div_iff_mul_le mp).mpr (by omega)⟩
    · rintro ⟨m,d⟩ h
      simp only [mem_sigma,cofactors,mem_filter,mem_Icc,mem_Ioc,leftEnd,max_lt_iff,rightEnd] at h
      obtain ⟨⟨⟨mp,_⟩,_⟩,⟨l,big⟩,r⟩ := h
      have lo := (Nat.div_lt_iff_lt_mul mp).mp l
      have high := (Nat.le_div_iff_mul_le mp).mp r
      have np : 0<n^2 := by positivity
      simp only [mem_sigma,mem_Ioo,pairs,mem_filter,Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨lo,by omega⟩,⟨trivial,by omega⟩,(Nat.nthRoot_lt_iff (by decide)).mp big⟩
    · rintro ⟨k,d,m⟩ h
      simp only [mem_sigma,pairs,mem_filter,Nat.mem_divisorsAntidiagonal] at h
      obtain ⟨_,⟨eq,_⟩,_⟩ := h
      subst k
      rfl
    · intros; rfl
    · intros; rfl

  have weighted_of_loss (n : ℕ) (charge : (∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), (-(middleValue n m:ℝ))*Real.log m) ≤ 7*(n:ℝ)/40) :
      -7*(n:ℝ)/40 ≤ ∑ m ∈ cofactors n, (middleValue n m:ℝ)*Real.log m := by
    have each (m : ℕ) (hm : m ∈ cofactors n) :
        (-(middleValue n m:ℝ))*Real.log m ≤
          if middleValue n m < 0 then (-(middleValue n m:ℝ))*Real.log m else 0 := by
      split_ifs with neg
      · rfl
      · have pos := (mem_Icc.mp (mem_filter.mp hm).1).1
        have vm : (0:ℝ) ≤ middleValue n m := by exact_mod_cast le_of_not_gt neg
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr vm)
          (Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast pos))
    have cmp := sum_le_sum each
    rw [←sum_filter] at cmp
    simp only [neg_mul,sum_neg_distrib] at cmp charge
    linarith only [cmp,charge]

  have mass_of_deficit {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (small : 11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2),
        ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
          (moebius p.1:ℝ)*Real.log p.2) (charge : (∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), (-(middleValue n m:ℝ))*Real.log m) ≤ 7*(n:ℝ)/40) :
      199*(n:ℝ)/120 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2), Λ k := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have large := weighted_of_loss n charge
    rw [← whole_large_sum n (by omega)] at large
    have joined := add_le_add small large
    rw [← sum_add_distrib] at joined
    have eq (k : ℕ) :
        (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11), (moebius p.1:ℝ)*Real.log p.2) +
         (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => n^11 < p.1^10), (moebius p.1:ℝ)*Real.log p.2) = Λ k := by
      rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
      have spl := sum_filter_add_sum_filter_not k.divisorsAntidiagonal
        (fun p => p.1^10 ≤ n^11) (fun p : ℕ × ℕ => (moebius p.1:ℝ)*Real.log p.2)
      simp only [not_le] at spl
      exact spl
    simp_rw [eq] at joined
    linarith only [joined]

  intro finite baseline small moment N hN
  by_cases h : N+1 < 2^22400
  · exact upper_finite N hN (finite N hN h)
  let n := N+1
  have big : 2^22400 ≤ n := le_of_not_gt h
  obtain ⟨hs,lo,hi⟩ := explicit_scale n big
  have mass := mass_of_deficit hs lo hi (small n big) (moment n big)
  have detect := mass_le_difference N (by omega)
  have upper := baseline N big
  dsimp only at detect
  dsimp only [n,Nat.add_sub_cancel] at mass
  push_cast at mass
  have size : (1000000:ℝ) ≤ N := by exact_mod_cast (show 1000000 ≤ N by omega)
  linarith only [mass,detect,upper,size]

/-! The endpoint estimate is uniform in both the upper divisor cutoff and the square endpoint. Its proof combines a truncated Möbius convolution, reciprocal exponential sums and a dyadic Fejér majorant for the sawtooth. -/
namespace EndpointEstimates

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction ArithmeticFunction.zeta

theorem power_pair {z : ℂ} (hz : ‖z‖ = 1) {k j : ℕ} (h : j ≤ k) :
    z^k * conj (z^j) = z^(k-j) := by
  have unit : z^j*conj (z^j)=1 := by rw [mul_conj,normSq_eq_norm_sq,norm_pow,hz]; simp
  conv_lhs => lhs; rw [←Nat.sub_add_cancel h,pow_add]
  rw [mul_assoc,unit,mul_one]

theorem abel_identity (z w : ℕ → ℂ) (l h : ℕ) :
    (∑ k ∈ range h, (z (l+k+1)-z (l+k))*w (l+k)) =
      z (l+h)*w (l+h) - z l*w l -
      ∑ k ∈ range h, z (l+k+1)*(w (l+k+1)-w (l+k)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, sum_range_succ (f := fun k => z (l+k+1)*(w (l+k+1)-w (l+k))), ih]
    simp only [←Nat.add_assoc]
    ring

theorem cancellation (z w : ℕ → ℂ) (l h : ℕ)
    (unit : ∀ k, ‖z k‖=1)
    (increment : ∀ k ∈ range h, z (l+k)=(z (l+k+1)-z (l+k))*w (l+k)) :
    ‖∑ k ∈ range h, z (l+k)‖ ≤ ‖w (l+h)‖+‖w l‖+
        ∑ k ∈ range h, ‖w (l+k+1)-w (l+k)‖ := by
  rw [sum_congr rfl increment,abel_identity]
  have a := norm_sub_le (z (l+h)*w (l+h)) (z l*w l)
  have b := norm_sub_le (z (l+h)*w (l+h)-z l*w l)
    (∑ k ∈ range h, z (l+k+1)*(w (l+k+1)-w (l+k)))
  have c := norm_sum_le (range h) (fun k => z (l+k+1)*(w (l+k+1)-w (l+k)))
  simp only [norm_mul,unit,one_mul] at a c
  linarith only [a,b,c]

theorem monotone_imag (w : ℕ → ℂ) (l h : ℕ)
    (real_constant : ∀ k ∈ range h, (w (l+k+1)).re=(w (l+k)).re)
    (mono : ∀ k ∈ range h, (w (l+k)).im ≤ (w (l+k+1)).im) :
    (∑ k ∈ range h, ‖w (l+k+1)-w (l+k)‖) = (w (l+h)).im-(w l).im := by
  have each (k : ℕ) (hk : k∈range h) :
       ‖w (l+k+1)-w (l+k)‖ = (w (l+k+1)).im-(w (l+k)).im := by
    have eq : w (l+k+1)-w (l+k) = ((w (l+k+1)).im-(w (l+k)).im:ℝ)*Complex.I := by
      apply Complex.ext <;> simp [real_constant k hk]
    rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (mono k hk))]
  rw [sum_congr rfl each]
  simpa only [←Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun k => (w (l+k)).im) h

theorem reciprocal_real (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ((z-1)⁻¹).re = -1/2 := by
  have pos : 0 < normSq (z-1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hz' : normSq z=1 := by rw [normSq_eq_norm_sq,hz,one_pow]
  rw [inv_re,div_eq_iff pos.ne']
  simp [normSq_sub,hz']
  <;> ring

theorem bound_from_turns (z w : ℕ → ℂ) (l h : ℕ) (C : ℝ)
    (unit : ∀ k, ‖z k‖=1)
    (increment : ∀ k ∈ range h, z (l+k)=(z (l+k+1)-z (l+k))*w (l+k))
    (same : ∀ k ∈ range h, (w (l+k+1)).re=(w (l+k)).re)
    (mono : ∀ k ∈ range h, (w (l+k)).im ≤ (w (l+k+1)).im)
    (left : ‖w l‖≤C) (right : ‖w (l+h)‖≤C) :
    ‖∑ k ∈ range h, z (l+k)‖ ≤ 4*C := by
  have b := cancellation z w l h unit increment
  rw [monotone_imag w l h same mono] at b
  have hi := (abs_le.mp (Complex.abs_im_le_norm (w (l+h)))).2
  have lo := (abs_le.mp (Complex.abs_im_le_norm (w l))).1
  linarith

theorem cotangent_order {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    -(Real.cos a)/(2*Real.sin a) ≤ -(Real.cos b)/(2*Real.sin b) := by
  have sa := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have sb := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  have pos := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab) (by linarith : b-a ≤ Real.pi)
  rw [Real.sin_sub] at pos
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem sine_floor {x δ : ℝ} (hδ : 0 ≤ δ) (lo : Real.pi*δ ≤ x)
    (hi : x ≤ Real.pi*(1-δ)) : 2*δ ≤ Real.sin x := by
  have p := Real.pi_pos
  by_cases middle : x ≤ Real.pi/2
  · have bound := Real.mul_le_sin (show 0 ≤ x by nlinarith only [lo,mul_nonneg p.le hδ]) middle
    have base : 2*δ ≤ (2/Real.pi)*x := by
      have h := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2/Real.pi by positivity)
      rwa [show 2/Real.pi*(Real.pi*δ)=2*δ by field_simp] at h
    exact base.trans bound
  · have non : 0 ≤ Real.pi-x := by nlinarith only [hi,mul_nonneg p.le hδ]
    have b := Real.mul_le_sin non (by linarith : Real.pi-x ≤ Real.pi/2)
    rw [Real.sin_pi_sub] at b
    have l : Real.pi*δ ≤ Real.pi-x := by linarith
    have h := mul_le_mul_of_nonneg_left l (show 0 ≤ 2/Real.pi by positivity)
    have base : 2*δ ≤ (2/Real.pi)*(Real.pi-x) 
      := by
      rwa [show 2/Real.pi*(Real.pi*δ)=2*δ by field_simp] at h
    exact base.trans b

theorem power_square {z : ℂ} (unit : ‖z‖ = 1) (J : ℕ) :
    ‖∑ k ∈ range J, z^k‖^2 =
      J + 2*(∑ h ∈ range J, ((J:ℝ)-(h+1))*(z^(h+1)).re) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have step : ‖(∑ k ∈ range J, z^k)+z^J‖^2 =
        ‖∑ k ∈ range J, z^k‖^2+1+2*(∑ k ∈ range J, (z^J*conj (z^k)).re) := by
      rw [←normSq_eq_norm_sq,Complex.normSq_add]
      rw [normSq_eq_norm_sq,normSq_eq_norm_sq,norm_pow,unit,one_pow,one_pow]
      rw [←Complex.re_sum,←mul_sum,←map_sum]
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    have cross : (∑ k ∈ range J,(z^J*conj (z^k)).re) = ∑ k ∈ range J, (z^(k+1)).re := by
      rw [←sum_range_reflect (fun k => (z^(k+1)).re) J]
      apply sum_congr rfl
      intro k hk
      have hk := mem_range.mp hk
      rw [power_pair unit hk.le]
      congr 2
      omega
    have next : (∑ h ∈ range J, (((J:ℝ)+1)-(h+1))*(z^(h+1)).re) =
      (∑ h ∈ range J, ((J:ℝ)-(h+1))*(z^(h+1)).re)+(∑ h ∈ range J, (z^(h+1)).re) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun h _ => by ring
    rw [sum_range_succ,step,cross,ih,sum_range_succ,Nat.cast_succ,next]
    ring

theorem shift_range {A : Type*} [AddCommMonoid A] (J : ℕ) (f : ℕ → A) :
    (∑ h ∈ range J, f (h+1)) = ∑ h ∈ Icc 1 J, f h := by
  have eqs : Icc 1 J = Ico 1 (J+1) := (Ico_add_one_right_eq_Icc _ _).symm
  rw [eqs,sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

theorem polynomial_bound {α : Type*} (D : Finset α) (F : Finset ℕ) (w : α → ℝ)
    (z : ℕ → α → ℂ) (c : ℕ → ℂ) (B : ℝ)
    (freq : ∀ h ∈ F, ‖∑ i ∈ D, (w i:ℂ)*z h i‖ ≤ B) :
    |∑ i ∈ D, w i*(∑ h ∈ F, c h*z h i).re| ≤ (∑ h ∈ F, ‖c h‖)*B := by
  have id (i : α) : w i*(∑ h ∈ F, c h*z h i).re =
      (∑ h ∈ F, c h*((w i:ℂ)*z h i)).re := by
    rw [←Complex.re_ofReal_mul,mul_sum]
    apply congrArg Complex.re
    exact sum_congr rfl (fun h _ => by ring)
  simp_rw [id]
  rw [←Complex.re_sum,sum_comm]
  simp_rw [←mul_sum]
  apply (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans _)
  rw [sum_mul]
  exact sum_le_sum (fun h hh => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (freq h hh) (norm_nonneg _)))

theorem transfer {α : Type*} (D : Finset α) (F : Finset ℕ) (w s : α → ℝ)
    (z : ℕ → α → ℂ) (c b : ℕ → ℂ) (B E : ℝ) (unit : ∀ i ∈ D, |w i| ≤ 1)
    (weighted : ∀ h ∈ F, ‖∑ i ∈ D, (w i:ℂ)*z h i‖ ≤ B)
    (plain : ∀ h ∈ F, ‖∑ i ∈ D, z h i‖ ≤ B)
    (major : ∀ i ∈ D, |s i-(∑ h ∈ F, c h*z h i).re| ≤ E+(∑ h ∈ F, b h*z h i).re) :
    |∑ i ∈ D, w i*s i| ≤ (D.card:ℝ)*E+((∑ h ∈ F, ‖c h‖)+(∑ h ∈ F, ‖b h‖))*B := by
  let p := fun i => (∑ h ∈ F, c h*z h i).re
  have term (i : α) (hi : i ∈ D) :
      |w i*(s i-p i)| ≤ E+(∑ h ∈ F, b h*z h i).re := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit i hi)).trans (major i hi)
  have rem := (Finset.abs_sum_le_sum_abs (fun i => w i*(s i-p i)) D).trans (sum_le_sum term)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at rem
  have a := polynomial_bound D F w z c B weighted
  have g := polynomial_bound D F (fun _ => 1) z b B (fun h hh => by simpa using plain h hh)
  simp only [one_mul] at g
  have eqs : (∑ i ∈ D, w i*s i) = (∑ i ∈ D, w i*(s i-p i))+(∑ i ∈ D,w i*p i) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eqs]
  apply (abs_add_le ..).trans
  change |∑ i ∈ D, w i*p i| ≤ _ at a
  linarith only [rem,a,(le_abs_self _).trans g]

theorem coefficient_norm (f g : ArithmeticFunction ℤ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (n : ℕ) :
    |(f*g) n| ≤ (n.divisors.card:ℤ) := by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => f x*g y)]
  apply (abs_sum_le_sum_abs _ _).trans
  have c (d : ℕ) : |f d * g (n/d)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hf d) (hg (n/d)) (abs_nonneg _) zero_le_one
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := n.divisors) (fun d _ => c d)

theorem local_count (p e k : ℕ) (hp : p.Prime) :
    (zeta^(k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply,hp.ne_zero]
  | succ k ih =>
    rw [pow_succ,mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa only [Nat.add_assoc] using Nat.sum_range_add_choose e k

theorem square_le_local (e : ℕ) : (e+1)^2 ≤ (e+3).choose 3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have b : 2*e+3 ≤ (e+3).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
      rw [show e+3-1=e+2 by omega]
      nlinarith only [Nat.zero_le (e^2),Nat.zero_le e]
    have h := Nat.choose_succ_succ (e+3) 2
    change (e+1+1)^2 ≤ (e+3+1).choose 3
    rw [h]
    nlinarith only [ih,b]

theorem divisor_square_le (n : ℕ) : n.divisors.card^2 ≤ (zeta^4) n := by
  by_cases hn : n=0
  · simp [hn]
  have mult : (zeta^4).IsMultiplicative := by arith_mult
  rw [Nat.card_divisors hn,←prod_pow,mult.multiplicative_factorization _ hn,Finsupp.prod,Nat.support_factorization]
  apply prod_le_prod' fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [local_count p _ 3 pp]
  exact square_le_local _

theorem mean_convolution (X : ℕ) (k : ℕ) (y : ℕ) (hy : y ≤ X) :
    let H := ∑ d ∈ Ioc 0 X, (d:ℝ)⁻¹
    ((∑ n ∈ Ioc 0 y, (zeta^(k+1)) n:ℕ):ℝ) ≤ (y:ℝ)*H^k := by
  let H := ∑ d ∈ Ioc 0 X, (d:ℝ)⁻¹
  change _ ≤ (y:ℝ)*H^k
  have Hn : 0 ≤ H := by dsimp [H]; positivity
  induction k generalizing y with
  | zero => simp only [zero_add,pow_one,sum_Ioc_zeta,pow_zero,mul_one,le_refl]
  | succ k ih =>
    rw [pow_succ',sum_Ioc_mul_eq_sum_sum]
    push_cast
    have each (d : ℕ) (hd : d ∈ Ioc 0 y) :
        (zeta d:ℝ) * (∑ m ∈ Ioc 0 (y/d), ((zeta^(k+1)) m:ℝ)) ≤
        (y:ℝ)*H^k*(d:ℝ)⁻¹ := by
      have dp := (mem_Ioc.mp hd).1
      have dr : (0:ℝ) < d := by exact_mod_cast dp
      have i := ih (y/d) ((Nat.div_le_self ..).trans hy)
      push_cast at i
      rw [zeta_apply_ne dp.ne',Nat.cast_one,one_mul]
      have a : ((y/d:ℕ):ℝ) ≤ (y:ℝ)/d := (le_div_iff₀ dr).mpr (by exact_mod_cast Nat.div_mul_le_self y d)
      exact i.trans ((mul_le_mul_of_nonneg_right a (pow_nonneg Hn k)).trans_eq (by ring))
    have b := sum_le_sum each
    rw [←mul_sum] at b
    have inc : Ioc 0 y ⊆ Ioc 0 X := Ioc_subset_Ioc_right hy
    have h : (∑ d ∈ Ioc 0 y, (d:ℝ)⁻¹) ≤ H :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
    exact b.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (y:ℝ)*H^k)).trans_eq (by ring))

theorem mean_square (X : ℕ) :
    ((∑ n ∈ Ioc 0 X, n.divisors.card^2:ℕ):ℝ) ≤ X*(1+Real.log X)^3 := by
  have h := mean_convolution X 3 X le_rfl
  have a := sum_le_sum (s := Ioc 0 X) (fun n _ => divisor_square_le n)
  have eq : Ioc 0 X = Icc 1 X := by ext n; simp; omega
  have b := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at b
  push_cast at b
  rw [eq] at h
  exact (show (((∑ n ∈ Ioc 0 X, n.divisors.card^2:ℕ):ℝ)) ≤ ((∑ n ∈ Icc 1 X,(zeta^4) n:ℕ):ℝ) by rw [←eq]; exact_mod_cast a).trans
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3) (by positivity)))

theorem cauchy_complex (s : Finset ℕ) (f g : ℕ → ℂ) :
    ‖∑ i ∈ s, f i*g i‖^2 ≤
      (∑ i ∈ s, ‖f i‖^2)*(∑ i ∈ s, ‖g i‖^2) := by
  have tri := norm_sum_le s (fun i => f i*g i)
  simp only [norm_mul] at tri
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖))

theorem block_energy (M U : Finset ℕ) (b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :
    (∑ m ∈ M, ‖∑ u ∈ U, b u*K m u‖^2) ≤
      ∑ u ∈ U, ∑ v ∈ U, ‖b u‖*‖b v‖*‖∑ m ∈ M, K m u*conj (K m v)‖ := by
  let T (m u v : ℕ) := (b u*conj (b v))*(K m u*conj (K m v))
  have expand (m : ℕ) : ‖∑ u ∈ U, b u*K m u‖^2 =
      ∑ u ∈ U, ∑ v ∈ U, (T m u v).re := by
    rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
    simp only [map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm (s:=U) (t:=U)]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    dsimp [T]
    ring_nf
  simp_rw [expand]
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [← Complex.re_sum]
  dsimp only [T]
  rw [← mul_sum]
  exact (Complex.re_le_norm _).trans_eq (by simp)

theorem block_dispersion (M U C : Finset ℕ) (grp : ℕ → ℕ)
    (groups : ∀ u ∈ U, grp u ∈ C) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :
    ‖∑ m ∈ M, a m*(∑ u ∈ U, b u*K m u)‖^2 ≤
      (∑ m ∈ M, ‖a m‖^2)*C.card*
      ∑ c ∈ C, ∑ u ∈ U.filter (fun u => grp u=c),
        ∑ v ∈ U.filter (fun v => grp v=c),
          ‖b u‖*‖b v‖*‖∑ m ∈ M, K m u*conj (K m v)‖ := by
  let W (c : ℕ) := U.filter (fun u => grp u=c)
  let X (m c : ℕ) := ∑ u ∈ W c, b u*K m u
  have eqX (m : ℕ) : (∑ u ∈ U, b u*K m u) = ∑ c ∈ C, X m c :=
    (sum_fiberwise_of_maps_to groups _).symm
  have row (m : ℕ) : ‖∑ c ∈ C, X m c‖^2 ≤ C.card*∑ c ∈ C, ‖X m c‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le C _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=C) (f:=fun c => ‖X m c‖))
  simp_rw [eqX]
  apply (cauchy_complex M a (fun m => ∑ c ∈ C, X m c)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ m ∈ M, (C.card:ℝ)*∑ c ∈ C, ‖X m c‖^2 := sum_le_sum fun m _ => row m
    _ = (C.card:ℝ)*∑ c ∈ C, ∑ m ∈ M, ‖X m c‖^2 := by rw [← mul_sum,sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => block_energy M (W c) b K)
      (by positivity)

theorem symmetric_weight (U : Finset ℕ) (b : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (L : ℝ)
    (hpos : ∀ u ∈ U, ∀ v ∈ U, 0 ≤ G u v)
    (hsym : ∀ u ∈ U, ∀ v ∈ U, G u v=G v u)
    (hrow : ∀ u ∈ U, ∑ v ∈ U, G u v ≤ L) :
    (∑ u ∈ U, ∑ v ∈ U, b u*b v*G u v) ≤ L*∑ u ∈ U, (b u)^2 := by
  have row : (∑ u ∈ U, ∑ v ∈ U, b u^2*G u v) ≤ L*∑ u ∈ U, (b u)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [← mul_sum,mul_comm L]
    exact mul_le_mul_of_nonneg_left (hrow u hu) (sq_nonneg _)
  have col : (∑ u ∈ U, ∑ v ∈ U, b v^2*G u v) = ∑ u ∈ U, ∑ v ∈ U, b u^2*G u v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [hsym v hv u hu]
  have twice : (∑ u ∈ U, ∑ v ∈ U, 2*(b u*b v*G u v)) ≤
      ∑ u ∈ U, ∑ v ∈ U, (b u^2*G u v+b v^2*G u v) := by
    apply sum_le_sum
    intro u hu
    apply sum_le_sum
    intro v hv
    nlinarith only [mul_nonneg (sq_nonneg (b u-b v)) (hpos u hu v hv)]
  simp_rw [← mul_sum,sum_add_distrib] at twice
  rw [col] at twice
  linarith only [row,twice]

theorem kernel_symmetry (M : Finset ℕ) (K : ℕ → ℕ → ℂ) (u v : ℕ) :
    ‖∑ m ∈ M, K m u*conj (K m v)‖ = ‖∑ m ∈ M, K m v*conj (K m u)‖ := by
  rw [← Complex.norm_conj (∑ m ∈ M, K m u*conj (K m v))]
  simp only [map_sum,map_mul,Complex.conj_conj]
  simp_rw [mul_comm (conj (K _ _))]

theorem dispersion_row_bound (M U C : Finset ℕ) (grp : ℕ → ℕ)
    (groups : ∀ u ∈ U, grp u ∈ C) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (L : ℝ)
    (hrow : ∀ u ∈ U, ∑ v ∈ U.filter (fun v => grp v=grp u),
      ‖∑ m ∈ M, K m u*conj (K m v)‖ ≤ L) :
    ‖∑ m ∈ M, a m*(∑ u ∈ U, b u*K m u)‖^2 ≤
      (∑ m ∈ M, ‖a m‖^2)*C.card*(L*∑ u ∈ U, ‖b u‖^2) := by
  apply (block_dispersion M U C grp groups a b K).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_fiberwise_of_maps_to groups (fun u => ‖b u‖^2),mul_sum]
  apply sum_le_sum
  intro c _
  apply symmetric_weight
  · intros
    positivity
  · intro u _ v _
    exact kernel_symmetry M K u v
  · intro u hu
    obtain ⟨hum,hgroup⟩ := mem_filter.mp hu
    rw [← hgroup]
    exact hrow u hum

theorem common_row_interval (M lo hi u v : ℕ) :
    Set.OrdConnected (↑((Ico M (2*M)).filter
      (fun m => (lo ≤ m*u ∧ m*u ≤ hi) ∧ (lo ≤ m*v ∧ m*v ≤ hi))) : Set ℕ) := by
  rw [Set.ordConnected_def]
  intro a ha b hb m hm
  obtain ⟨ham,⟨hau,_⟩,⟨hav,_⟩⟩ := mem_filter.mp ha
  obtain ⟨hbm,⟨_,hbu⟩,⟨_,hbv⟩⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp ham).1.trans hm.1,
    hm.2.trans_lt (mem_Ico.mp hbm).2⟩,
    ⟨hau.trans (Nat.mul_le_mul_right _ hm.1),(Nat.mul_le_mul_right _ hm.2).trans hbu⟩,
    ⟨hav.trans (Nat.mul_le_mul_right _ hm.1),(Nat.mul_le_mul_right _ hm.2).trans hbv⟩⟩

theorem sum_inv_sqrt (Q : ℕ) :
    (∑ q ∈ Ico 1 Q, 1/Real.sqrt (q:ℝ)) ≤ 2*Real.sqrt (Q:ℝ) := by
  have step (k : ℕ) : 1/Real.sqrt ((k:ℝ)+1) ≤
      2*(Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ)) := by
    have s := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
    have t := Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
    have diff := sq_nonneg (Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ))
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos (by positivity))).mpr
    nlinarith only [s,t,diff]
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (Q-1), 2*(Real.sqrt ((k+1:ℕ):ℝ)-Real.sqrt (k:ℝ)) := by
      apply sum_le_sum
      intro k _
      simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] using step k
    _ = 2*Real.sqrt ((Q-1:ℕ):ℝ) := by rw [← mul_sum,sum_range_sub (fun i : ℕ => Real.sqrt (i:ℝ))]; simp
    _ ≤ _ := by gcongr; exact Nat.sub_le _ _

theorem sum_sqrt (Q : ℕ) :
    (∑ q ∈ Ico 1 Q, Real.sqrt (q:ℝ)) ≤ (Q:ℝ)*Real.sqrt (Q:ℝ) := by
  calc
    _ ≤ ∑ _q ∈ Ico 1 Q, Real.sqrt (Q:ℝ) := by
      apply sum_le_sum
      intro q hq
      apply Real.sqrt_le_sqrt
      exact_mod_cast (mem_Ico.mp hq).2.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact_mod_cast Nat.sub_le Q 1

theorem sum_lag_majorant (T S : ℝ) (ht : 0 ≤ T) (hs : 0 ≤ S) (Q : ℕ) :
    (∑ q ∈ Ico 1 Q, 128*(T*Real.sqrt (q:ℝ)+S*(1/Real.sqrt (q:ℝ)))) ≤
      128*(T*((Q:ℝ)*Real.sqrt (Q:ℝ))+S*(2*Real.sqrt (Q:ℝ))) := by
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  gcongr
  · exact sum_sqrt Q
  · exact sum_inv_sqrt Q

theorem sqrt_band {a q t m : ℝ} (ha : 0<a) (hq : 0<q) (hm : 0 ≤ m)
    (lo : a*q/4 ≤ t) (hi : t ≤ a*q) :
    64*(Real.sqrt t+m/Real.sqrt t) ≤
      128*(Real.sqrt a*Real.sqrt q+(m/Real.sqrt a)*(1/Real.sqrt q)) := by
  have ht : 0 < t := (div_pos (mul_pos ha hq) (by norm_num : (0:ℝ)<4)).trans_le lo
  have aq := Real.sqrt_mul ha.le q
  have hroot := Real.sqrt_le_sqrt hi
  rw [aq] at hroot
  have hlow := Real.sqrt_le_sqrt (show a*q ≤ 4*t by linarith only [lo])
  rw [aq,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hlow
  norm_num at hlow
  have large : m/Real.sqrt t ≤ 2*((m/Real.sqrt a)*(1/Real.sqrt q)) := by
    have sa := Real.sqrt_pos_of_pos ha
    have sq := Real.sqrt_pos_of_pos hq
    have st := Real.sqrt_pos_of_pos ht
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hlow hm]
  nlinarith only [hroot,large,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg q)]

theorem dyadic_norm {M : ℕ} (hm : 0 < M) (a : ℕ → ℂ)
    (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) :
    (∑ m ∈ Ico M (2*M), ‖a m‖^2) ≤ (2*M:ℝ)*(1+Real.log (2*M:ℝ))^3 := by
  have one (m : ℕ) : ‖a m‖^2 ≤ (m.divisors.card:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (ha m) _
  have sub : Ico M (2*M) ⊆ Ioc 0 (2*M) := by
    intro m h
    obtain ⟨l,r⟩ := mem_Ico.mp h
    exact mem_Ioc.mpr ⟨hm.trans_le l,r.le⟩
  have d := mean_square (2*M)
  push_cast at d
  exact (sum_le_sum (s := Ico M (2*M)) (fun m _ => one m)).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans d)

theorem saving_algebra (q m n a b d v : ℝ)
    (hq : 0 < q) (hm : 0 < m) (hn : 0 ≤ n) (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hv : 0 ≤ v)
    (diagonal : d^2 ≤ q) (upper : a*q*d^4 ≤ m^2) (lower : d^4 ≤ a*q)
    (dispersion : q*v^2 ≤ 2*n*(b*m)*(b*n)*(m+256*(Real.sqrt a*(q*Real.sqrt q)+
      (m/Real.sqrt a)*(2*Real.sqrt q)))) : d*v ≤ 40*b*m*n := by
  let u := Real.sqrt a
  let w := Real.sqrt q
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hw : 0 < w := Real.sqrt_pos.mpr hq
  have su : u^2 = a := Real.sq_sqrt ha.le
  have sw : w^2 = q := Real.sq_sqrt hq.le
  have hi : u*w*d^2 ≤ m := by
    have z : (u*w*d^2)^2 ≤ m^2 := by
      calc
        _ = u^2*w^2*d^4 := by ring
        _ ≤ m^2 := by rw [su,sw]; exact upper
    nlinarith only [z,hm.le,sq_nonneg d,mul_nonneg hu.le hw.le,show 0 ≤ u*w*d^2 by positivity]
  have lo : d^2 ≤ u*w := by
    have z : (d^2)^2 ≤ (u*w)^2 := by simpa only [mul_pow,su,sw,←pow_mul] using lower
    nlinarith only [z,sq_nonneg d,mul_nonneg hu.le hw.le]
  have t1 : d^2*m ≤ q*m := mul_le_mul_of_nonneg_right diagonal hm.le
  have t2 : d^2*(u*(q*w)) ≤ q*m := by nlinarith only [mul_le_mul_of_nonneg_left hi hq.le]
  have t3 : d^2*((m/u)*w) ≤ q*m := by
    apply (le_of_mul_le_mul_right (a := u) _ hu)
    have h := mul_le_mul_of_nonneg_right lo (show 0 ≤ m*w by positivity)
    calc
      _ = d^2*(m*w) := by field_simp
      _ ≤ (u*w)*(m*w) := h
      _ = q*m*u := by rw [←sw]; ring
  have bracket : d^2*(m+256*(u*(q*w)+(m/u)*(2*w))) ≤ 769*q*m := by
    linarith only [show d^2*(m+256*(u*(q*w)+(m/u)*(2*w))) =
      d^2*m+256*(d^2*(u*(q*w))+2*(d^2*((m/u)*w))) by ring,t1,t2,t3]
  change q*v^2 ≤ 2*n*(b*m)*(b*n)*(m+256*(u*(q*w)+(m/u)*(2*w))) at dispersion
  have r := mul_le_mul_of_nonneg_left dispersion (sq_nonneg d)
  have f := mul_le_mul_of_nonneg_left bracket (show 0 ≤ 2*n*(b*m)*(b*n) by positivity)
  have sq : (d*v)^2 ≤ (40*b*m*n)^2 := by
    apply le_of_mul_le_mul_left (a := q) _ hq
    nlinarith only [r,f,show 0 ≤ q*b^2*m^2*n^2 by positivity]
  nlinarith only [sq,show 0 ≤ d*v by positivity,show 0 ≤ 40*b*m*n by positivity]

theorem binary_savings {j u v : ℕ} (hj : 120 ≤ j) (order : v ≤ u)
    (lower : 49*j ≤ 50*(u+v+2)) (upper : 10*(u+v) ≤ 11*j+22) :
    let q := 3*j/14
    let e := (139*j+139)/140+5
    let d := u+v-e
    let y0 := 2*j-1
    let y1 := 2*j+4+(3*(j+1)+27)/28
    2*d ≤ q ∧ y1+q+4*d ≤ 3*u+2*v ∧ u+2*v+4*d ≤ y0+q ∧ u+v ≤ e+d := by
  dsimp only
  omega

theorem split {A : Type*} [AddCommMonoid A] (F : ℕ → A) (L : ℕ) :
    (∑ m ∈ Ico 1 (2^L), F m) = ∑ u ∈ range L, ∑ m ∈ Ico (2^u) (2*2^u), F m := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,←ih,pow_succ,mul_comm (2^L) 2]
    exact (sum_Ico_consecutive F (Nat.one_le_two_pow) (by omega)).symm

theorem geom {j r u v m k : ℕ} (hj : 120 ≤ j) (s : 49*j ≤ 50*r) (l : 10*r ≤ 11*j+11)
    (hm : m ∈ Ico (2^u) (2*2^u)) (hk : k ∈ Ico (2^v) (2*2^v))
    (lo : 2^r ≤ m*k) (hi : m*k ≤ 2*2^r) (bal : 2^r ≤ k^3) :
    49*j ≤ 50*(u+v+2) ∧ 10*(u+v) ≤ 11*j+22 ∧ 3*j/14 ≤ v := by
  obtain ⟨ml,mu⟩ := mem_Ico.mp hm
  obtain ⟨kl,ku⟩ := mem_Ico.mp hk
  have ex {x y : ℕ} (h : 2^x ≤ 2^y) : x ≤ y := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have a := lo.trans (Nat.mul_le_mul mu.le ku.le)
  have b := (Nat.mul_le_mul ml kl).trans hi
  have c := bal.trans (Nat.pow_le_pow_left ku.le 3)
  have e1 : r ≤ u+v+2 := ex (by simpa only [pow_add,pow_two] using (show 2^r ≤ 2^u*2^v*(2*2) by nlinarith only [a]))
  have e2 : u+v ≤ r+1 := ex (by simpa only [pow_add,pow_one,mul_comm (2^r) 2] using b)
  have e3 : r ≤ (v+1)*3 := ex (by simpa only [pow_mul,pow_add,pow_one,mul_comm (2^v) 2] using c)
  omega

theorem divisor_first_moment (U : ℕ) :
    ((∑ m ∈ Ioc 0 U, m.divisors.card : ℕ):ℝ) ≤ U*(1+Real.log U) := by
  have id (m : ℕ) : (zeta^2) m = m.divisors.card := by
    rw [pow_two,mul_zeta_apply]
    have one (x : ℕ) (hx : x ∈ m.divisors) : zeta x = 1 :=
      zeta_apply_ne (Nat.pos_of_mem_divisors hx).ne'
    simpa only [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have h := mean_convolution U 1 U le_rfl
  simp only [one_add_one_eq_two,pow_one,id] at h
  have b := harmonic_le_one_add_log U
  rw [harmonic_eq_sum_Icc] at b
  push_cast at b
  have eq : Ioc 0 U = Icc 1 U := by ext; simp; omega
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa [eq] using b) (by positivity))

theorem typeI_scale {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) :
    let f := (3*(j+1)+27)/28
    let p := (r+2)/3
    let v := (2*j+4+f+1-r)/2
    let w := (2*j-1-r)/2
    let e := (139*j+139)/140+5
    r ≤ 2*j-1 ∧ 2*j+4+f ≤ 2*v+r ∧ 2*w+r ≤ 2*j-1 ∧
      r ≤ 3*p ∧ p ≤ j ∧ p+v ≤ e ∧ r ≤ e+w := by
  dsimp only
  omega

theorem complex_coeff {z : ℤ} {m : ℕ} (h : |z| ≤ (m.divisors.card:ℤ)) :
    ‖(z:ℂ)‖ ≤ (m.divisors.card:ℝ) := by
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast h

theorem free_factor {R U m k : ℕ} (hu : U = Nat.nthRoot 3 R)
    (cap : m ≤ U^2) (p : R ≤ m*k) : R ≤ k^3 := by
  subst U
  let u := Nat.nthRoot 3 R
  have c : u^3 ≤ R := (Nat.le_nthRoot_iff (by decide : 3≠0)).mp le_rfl
  have short (h : k < u) : m*k < R := calc
    _ ≤ u^2*k := Nat.mul_le_mul_right _ cap
    _ < u^2*u := Nat.mul_lt_mul_of_pos_left h (by have : 0<u := Nat.zero_lt_of_lt h; positivity)
    _ = u^3 := by ring
    _ ≤ R := c
  rcases lt_trichotomy k u with h|h|h
  · exact False.elim ((not_lt_of_ge p) (short h))
  · calc
      _ ≤ m*k := p
      _ ≤ u^2*k := Nat.mul_le_mul_right _ cap
      _ = k^3 := by rw [h]; ring
  · exact ((Nat.nthRoot_lt_iff (by decide : 3≠0)).mp h).le

theorem clipped_block (F : ℕ → ℂ) (r t : ℕ) :
    (∑ d ∈ Ico (2^r) (2*2^r), if d ≤ t then F d else 0) =
      ∑ d ∈ Icc (2^r) (min t (2^(r+1)-1)), F d := by
  rw [←sum_filter]
  congr 1
  ext d
  have hp : 0 < 2^r := by positivity
  simp only [mem_filter,mem_Ico,mem_Icc,le_min_iff,pow_succ]
  omega

theorem prefix_of_layer {j : ℕ} (hj : 120 ≤ j) {t : ℕ} (cap : t^10 ≤ 2^(11*(j+1)))
    :
    ∀ F : ℕ → ℂ, (∀ d, ‖F d‖ ≤ 1) →
    (∀ r : ℕ, 49*j ≤ 50*r → 10*r ≤ 11*j+11 → ∀ v : ℕ, v < 2^(r+1) →
      ‖∑ d ∈ Icc (2^r) v, F d‖ ≤ 1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5)) →
    ‖∑ d ∈ Icc 1 t, F d‖ ≤
      2048*(1+(j:ℝ))^6*(2:ℝ)^((139*j+139)/140+5) := by
  intro F unit layer
  let L := 1+(j:ℝ)
  let P := (2:ℝ)^((139*j+139)/140+5)
  let b := 2*(j+1)
  have tc : t < 2^b := by
    by_contra! bad
    have q := (Nat.pow_le_pow_left bad 10).trans cap
    rw [←pow_mul] at q
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp q
    dsimp [b] at this
    omega
  have eqs : (∑ d ∈ Icc 1 t, F d) = ∑ d ∈ Ico 1 (2^b), if d ≤ t then F d else 0 := by
    rw [←sum_filter]
    congr 1
    ext d
    simp only [mem_Icc,mem_filter,mem_Ico]
    omega
  have p1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have l1 : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have coef : 1 ≤ 1024*L^5 := by nlinarith only [one_le_pow₀ l1 (n:=5)]
  have bound (r : ℕ) : ‖∑ d ∈ Ico (2^r) (2*2^r), if d ≤ t then F d else 0‖ ≤ 1024*L^5*P := by
    rw [clipped_block]
    by_cases live : 2^r ≤ t
    · have hi : min t (2^(r+1)-1) < 2^(r+1) := by
        have : 0 < 2^(r+1) := by positivity
        omega
      by_cases active : 49*j ≤ 50*r
      · have z := (Nat.pow_le_pow_left live 10).trans cap
        rw [←pow_mul] at z
        have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
        exact layer r active (by omega) _ hi
      · have card : (Icc (2^r) (min t (2^(r+1)-1))).card ≤ 2^r := by
          rw [Nat.card_Icc,pow_succ] at *
          omega
        have top : r ≤ (139*j+139)/140+5 := by omega
        have two : (2:ℝ)^r ≤ P := pow_le_pow_right₀ (by norm_num) top
        have zz := sum_le_sum (s := Icc (2^r) (min t (2^(r+1)-1))) (fun d _ => unit d)
        have zd := (norm_sum_le _ _).trans zz
        simp only [sum_const,nsmul_eq_mul,mul_one] at zd
        exact zd.trans ((show ((Icc (2^r) (min t (2^(r+1)-1))).card:ℝ) ≤ (2:ℝ)^r by exact_mod_cast card).trans
          (two.trans (le_mul_of_one_le_left (by linarith only [p1]) coef)))
    · have emp : Icc (2^r) (min t (2^(r+1)-1)) = ∅ := Icc_eq_empty_of_lt (by omega)
      rw [emp,sum_empty,norm_zero]
      positivity
  change ‖∑ d ∈ Icc 1 t, F d‖ ≤ 2048*L^6*P
  rw [eqs,split]
  have bd := (norm_sum_le _ _).trans (sum_le_sum (s := range b) fun r _ => bound r)
  simp only [sum_const,card_range,nsmul_eq_mul] at bd
  have bval : (b:ℝ) = 2*L := by dsimp [b,L]; push_cast; ring
  rw [bval] at bd
  calc
    _ ≤ _ := bd
    _ = _ := by ring

theorem square_scale {n t h x : ℕ} (hn : 2^120 ≤ n)
    (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h)
    (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2) :
    ∀ F : ℕ → ℂ, (∀ d, ‖F d‖ ≤ 1) →
    (∀ (j r v : ℕ), 120 ≤ j → 49*j ≤ 50*r → 10*r ≤ 11*j+11 → v < 2^(r+1) →
      (2:ℝ)^(2*j-1) ≤ (h*x:ℕ) → ((h*x:ℕ):ℝ) ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28) →
      ‖∑ d ∈ Icc (2^r) v, F d‖ ≤ 1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5)) →
    ‖∑ d ∈ Icc 1 t, F d‖ ≤
      131072*(1+(n.log2:ℝ))^6*(n:ℝ)^((139:ℝ)/140) := by
  intro F unit layers
  let j := n.log2
  let f := (3*(j+1)+27)/28
  have pos : 0<n := (show 0 < 2^120 by positivity).trans_le hn
  have hj : 120 ≤ j := (Nat.le_log2 pos.ne').mpr hn
  have dl : 2^j ≤ n := Nat.log2_self_le pos.ne'
  have du : n ≤ 2^(j+1) := Nat.le_of_lt (Nat.lt_log2_self (n:=n))
  have smallF : h ≤ 2^f := by
    have a := freq.trans (Nat.pow_le_pow_left du 3)
    have w : (j+1)*3 ≤ f*28 := by dsimp [f]; omega
    have t := Nat.pow_le_pow_right (by decide : 0<2) w
    rw [←pow_mul] at a
    by_contra! bad
    have s := Nat.pow_lt_pow_left bad (by decide : 28 ≠ 0)
    rw [←pow_mul] at s
    exact (not_lt_of_ge (a.trans t)) s
  have lY : 2^(2*j-1) ≤ h*x := by
    have w := (Nat.pow_le_pow_left dl 2).trans lowX
    rw [←pow_mul,show j*2=(2*j-1)+1 by omega,pow_succ] at w
    calc
      _ ≤ x := by omega
      _ ≤ h*x := Nat.le_mul_of_pos_left _ hp
  have uY : h*x ≤ 2^(2*j+4+f) := by
    have b := Nat.mul_le_mul smallF (highX.trans (Nat.pow_le_pow_left du 2))
    rw [←pow_mul,←pow_add] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cap := cutoff.trans (Nat.pow_le_pow_left du 11)
  rw [←pow_mul,Nat.mul_comm (j+1) 11] at cap
  have z := prefix_of_layer hj cap F unit (fun r small large v vmax =>
    layers j r v hj small large vmax (by exact_mod_cast lY) (by exact_mod_cast uY))
  let e := (139*j+139)/140+5
  have w : e*140 ≤ 6*140+j*139 := by dsimp [e]; omega
  have scale : ((2:ℝ)^e)^140 ≤ (64:ℝ)^140*(n:ℝ)^139 := by
    have t := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) w
    rw [pow_add,pow_mul 2 6 140,pow_mul 2 j 139] at t
    rw [←pow_mul]
    rw [show (2:ℝ)^6=64 by norm_num] at t
    exact t.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^j ≤ n by exact_mod_cast dl) 139) (show 0 ≤ (64:ℝ)^140 by positivity))
  have hscale : (2:ℝ)^e ≤ 64*(n:ℝ)^((139:ℝ)/140) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 140≠0)).mp
    rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^((139:ℝ)/140)) 140,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num at *
    exact scale
  exact z.trans (calc
    _ ≤ (2048*(1+(j:ℝ))^6)*(64*(n:ℝ)^((139:ℝ)/140)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by dsimp [j]; ring)

theorem cutoff_error {t n : ℕ} (cap : t^10 ≤ n^11) :
    (t:ℝ)/((Nat.nthRoot 28 (n^3):ℝ)+1) ≤ (n:ℝ)^((139:ℝ)/140) := by
  let H := Nat.nthRoot 28 (n^3)
  have next : n^3 ≤ (H+1)^28 := ((Nat.nthRoot_lt_iff (by decide : 28≠0)).mp (Nat.lt_succ_self H)).le
  have tc := Nat.pow_le_pow_left cap 14
  have hc := Nat.pow_le_pow_left next 5
  simp only [←pow_mul] at tc hc
  norm_num at tc hc
  have nc : t^140 ≤ (H+1)^140*n^139 := calc
    _ ≤ n^154 := tc
    _ = n^15*n^139 := by rw [←pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ hc
  change (t:ℝ)/((H:ℝ)+1) ≤ _
  have hh : 0 < (H:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg H) zero_lt_one
  rw [div_le_iff₀ hh]
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg t) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hh.le) (by decide : 140≠0)).mp
  rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^((139:ℝ)/140)) 140,←Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
  rw [mul_comm]
  exact_mod_cast nc

theorem log_levels {n : ℕ} (hn : 2^120 ≤ n) :
    let H := Nat.nthRoot 28 (n^3)
    0 < H ∧ Real.log H ≤ (n.log2:ℝ) ∧ (n.log2:ℝ) ≤ Real.logb 2 n := by
  let H := Nat.nthRoot 28 (n^3)
  have np : 0<n := (show 0<2^120 by positivity).trans_le hn
  have hp : 0<H := (Nat.le_nthRoot_iff (by decide : 28≠0)).mpr (by simpa using (Nat.one_le_pow 3 n np))
  have j120 : 120 ≤ n.log2 := (Nat.le_log2 np.ne').mpr hn
  have du := (Nat.lt_log2_self (n:=n)).le
  have dl := Nat.log2_self_le np.ne'
  have cp : H^28 ≤ n^3 := (Nat.le_nthRoot_iff (by decide : 28≠0)).mp le_rfl
  have b := cp.trans (Nat.pow_le_pow_left du 3)
  rw [←pow_mul] at b
  have c := Nat.pow_le_pow_right (by decide : 0<2) (show (n.log2+1)*3 ≤ n.log2*28 by omega)
  have bound : H ≤ 2^n.log2 := by
    rw [pow_mul 2 n.log2 28] at c
    exact (Nat.pow_le_pow_iff_left (by decide : 28≠0)).mp (b.trans c)
  have logBound := Real.log_le_log (show 0<(H:ℝ) by exact_mod_cast hp)
    (show (H:ℝ) ≤ (2:ℝ)^n.log2 by exact_mod_cast bound)
  rw [Real.log_pow] at logBound
  have lb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (show 0 < (2:ℝ)^n.log2 by positivity)
    (show (2:ℝ)^n.log2 ≤ n by exact_mod_cast dl)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at lb
  exact ⟨hp,logBound.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])),lb⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem turn_square :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  ∀ (a : ℝ), normSq (turn a-1) = 4*(Real.sin a)^2 := by
  classical
  intro turn
  exact fun (a : ℝ) => by
    have hz : ‖turn a‖=1 := norm_exp_ofReal_mul_I _
    have sq : normSq (turn a)=1 := by rw [normSq_eq_norm_sq,hz,one_pow]
    rw [normSq_sub,sq]
    simp only [map_one,mul_one,turn,exp_ofReal_mul_I_re,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq a]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem first_difference_test :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  ∀ (z : ℕ → ℂ) (a : ℕ → ℝ) (l h : ℕ) {δ : ℝ} (positive : 0 < δ) (unit : ∀ k, ‖z k‖=1) (rangeA : ∀ k ≤ h, Real.pi*δ ≤ a (l+k) ∧ a (l+k) ≤ Real.pi*(1-δ)) (orderA : ∀ k < h, a (l+k) ≤ a (l+k+1)) (ratio : ∀ k < h, z (l+k+1) = z (l+k)*turn (a (l+k))), ‖∑ k ∈ range h, z (l+k)‖ ≤ 1/δ := by
  classical
  intro turn
  have turn_square : ∀ (a : ℝ), normSq (turn a-1) = 4*(Real.sin a)^2 := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.turn_square
  have turn_imaginary {a : ℝ} (h : 0 < Real.sin a) :
      ((turn a-1)⁻¹).im = -(Real.cos a)/(2*Real.sin a) := by
    rw [inv_im,turn_square]
    simp only [sub_im,one_im,sub_zero,turn,exp_ofReal_mul_I_im,Real.sin_two_mul]
    field_simp
    ring
  exact fun (z : ℕ → ℂ) (a : ℕ → ℝ) (l h : ℕ) {δ : ℝ} (positive : 0 < δ) (unit : ∀ k, ‖z k‖=1) (rangeA : ∀ k ≤ h, Real.pi*δ ≤ a (l+k) ∧ a (l+k) ≤ Real.pi*(1-δ)) (orderA : ∀ k < h, a (l+k) ≤ a (l+k+1)) (ratio : ∀ k < h, z (l+k+1) = z (l+k)*turn (a (l+k))) => by
    let w := fun k => (turn (a k)-1)⁻¹
    have sp (k) (hk : k ≤ h) : 2*δ ≤ Real.sin (a (l+k)) :=
      sine_floor positive.le (rangeA k hk).1 (rangeA k hk).2
    have nz (k) (hk : k ≤ h) : turn (a (l+k))-1 ≠ 0 := by
      apply Complex.normSq_pos.mp
      rw [turn_square]
      positivity [show 0 < Real.sin (a (l+k)) by linarith only [sp k hk,positive]]
    have rv (k) (hk : k ≤ h) : (w (l+k)).re = -1/2 :=
      reciprocal_real _ (norm_exp_ofReal_mul_I _) (sub_ne_zero.mp (nz k hk))
    have iv (k) (hk : k ≤ h) : (w (l+k)).im = -(Real.cos (a (l+k)))/(2*Real.sin (a (l+k))) :=
      turn_imaginary (by linarith only [sp k hk,positive])
    have bound (k) (hk : k ≤ h) : ‖w (l+k)‖ ≤ 1/(4*δ) := by
      have b := sp k hk
      have e := turn_square (a (l+k))
      rw [normSq_eq_norm_sq] at e
      have m := norm_nonneg (turn (a (l+k))-1)
      have v : 4*δ ≤ ‖turn (a (l+k))-1‖ := by nlinarith only [b,e,m,positive,sq_nonneg (Real.sin (a (l+k))-2*δ)]
      dsimp only [w]
      rw [norm_inv,one_div]
      exact inv_anti₀ (by positivity) v
    have inc (k) (hk : k∈range h) : z (l+k) = (z (l+k+1)-z (l+k))*w (l+k) := by
      rw [ratio k (mem_range.mp hk),←mul_sub_one]
      dsimp only [w]
      rw [mul_assoc,mul_inv_cancel₀ (nz k (mem_range.mp hk).le),mul_one]
    have t := bound_from_turns z w l h (1/(4*δ)) unit inc (fun k hk => by
      rw [show l+k+1=l+(k+1) by omega,rv (k+1) (mem_range.mp hk),rv k (mem_range.mp hk).le])
      (fun k hk => by
        have lt := mem_range.mp hk
        rw [show l+k+1=l+(k+1) by omega,iv (k+1) lt,iv k lt.le]
        apply cotangent_order
        · have p := (rangeA k lt.le).1
          nlinarith only [p,mul_pos Real.pi_pos positive]
        · simpa only [Nat.add_assoc] using orderA k lt
        · have p := (rangeA (k+1) lt).2
          nlinarith only [p,mul_pos Real.pi_pos positive])
      (by simpa using bound 0 (Nat.zero_le h)) (bound h le_rfl)
    convert t using 1 <;> field_simp


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem fourier :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  ∀ (J : ℕ) (pos : 0<J) (u : ℝ), kernel J u =
    1+2*(∑ h ∈ range J, (1-((h:ℝ)+1)/J)*Real.cos (2*Real.pi*(h+1)*u)) := by
  classical
  intro turn base kernel
  have base_pow (u : ℝ) (k : ℕ) : base u^k=turn (Real.pi*(k*u)) := by
    dsimp [base,turn]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have base_re (u : ℝ) (k : ℕ) : (base u^k).re = Real.cos (2*Real.pi*k*u) := by
    rw [base_pow]; dsimp only [turn]; rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  exact fun (J : ℕ) (pos : 0<J) (u : ℝ) => by
    have u1 : ‖base u‖=1 := Complex.norm_exp_ofReal_mul_I _
    dsimp only [kernel]; rw [power_square u1]
    simp_rw [base_re]
    push_cast
    have j0 : (J:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [div_eq_iff j0]
    simp only [add_mul,one_mul,mul_assoc,sum_mul]
    congr 2
    apply sum_congr rfl
    intro h _
    field_simp


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem kernel_upper :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  ∀ {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (hi : t≤1/2), kernel J t ≤ 1/(4*(J:ℝ)*t^2) := by
  classical
  intro turn base kernel
  have turn_square : ∀ (a : ℝ), normSq (turn a-1) = 4*(Real.sin a)^2 := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.turn_square
  have base_pow (u : ℝ) (k : ℕ) : base u^k=turn (Real.pi*(k*u)) := by
    dsimp [base,turn]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have kernel_nonneg (J : ℕ) (u : ℝ) : 0 ≤ kernel J u := div_nonneg (sq_nonneg _) (Nat.cast_nonneg J)
  have geometric_identity (J : ℕ) (u : ℝ) :
      (kernel J u*(J:ℝ))*(Real.sin (Real.pi*u))^2 = (Real.sin (Real.pi*((J:ℝ)*u)))^2 := by
    by_cases pos : J=0
    · simp [pos]
    have j0 : (J:ℝ)≠0 := by exact_mod_cast pos
    have g := congrArg Complex.normSq (geom_sum_mul (base u) J)
    rw [Complex.normSq_mul,Complex.normSq_eq_norm_sq,base_pow] at g
    change ‖∑ i ∈ range J,base u^i‖^2*normSq (turn (Real.pi*u)-1)=_ at g
    rw [turn_square,turn_square] at g
    dsimp [kernel]
    rw [div_mul_cancel₀ _ j0]
    nlinarith only [g]
  exact fun {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (hi : t≤1/2) => by
    have sp := sine_floor (δ:=t) lo.le (le_refl (Real.pi*t))
      (mul_le_mul_of_nonneg_left (show t≤1-t by linarith) Real.pi_pos.le)
    have sq := pow_le_pow_left₀ (show 0 ≤ 2*t by positivity) sp 2
    have scale := mul_le_mul_of_nonneg_left sq (mul_nonneg (kernel_nonneg J t) (Nat.cast_nonneg J))
    have id := geometric_identity J t
    have val : Real.sin (Real.pi*((J:ℝ)*t))^2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*((J:ℝ)*t)),sq_nonneg (Real.cos (Real.pi*((J:ℝ)*t)))]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [scale,id,val]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem kernel_lower :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  ∀ {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (tiny : (J:ℝ)*t≤1/2), (J:ℝ)/4 ≤ kernel J t := by
  classical
  intro turn base kernel
  have turn_square : ∀ (a : ℝ), normSq (turn a-1) = 4*(Real.sin a)^2 := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.turn_square
  have base_pow (u : ℝ) (k : ℕ) : base u^k=turn (Real.pi*(k*u)) := by
    dsimp [base,turn]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have kernel_nonneg (J : ℕ) (u : ℝ) : 0 ≤ kernel J u := div_nonneg (sq_nonneg _) (Nat.cast_nonneg J)
  have geometric_identity (J : ℕ) (u : ℝ) :
      (kernel J u*(J:ℝ))*(Real.sin (Real.pi*u))^2 = (Real.sin (Real.pi*((J:ℝ)*u)))^2 := by
    by_cases pos : J=0
    · simp [pos]
    have j0 : (J:ℝ)≠0 := by exact_mod_cast pos
    have g := congrArg Complex.normSq (geom_sum_mul (base u) J)
    rw [Complex.normSq_mul,Complex.normSq_eq_norm_sq,base_pow] at g
    change ‖∑ i ∈ range J,base u^i‖^2*normSq (turn (Real.pi*u)-1)=_ at g
    rw [turn_square,turn_square] at g
    dsimp [kernel]
    rw [div_mul_cancel₀ _ j0]
    nlinarith only [g]
  exact fun {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (tiny : (J:ℝ)*t≤1/2) => by
    have jp : (0:ℝ)<J := by exact_mod_cast pos
    have prod : 0 ≤ (J:ℝ)*t := mul_nonneg jp.le lo.le
    have sp := sine_floor (δ:=(J:ℝ)*t) prod (le_refl (Real.pi*((J:ℝ)*t)))
      (mul_le_mul_of_nonneg_left (show (J:ℝ)*t ≤ 1-(J:ℝ)*t by linarith) Real.pi_pos.le)
    have small : t ≤ 1/2 := (le_mul_of_one_le_left lo.le (by exact_mod_cast pos : (1:ℝ) ≤ J)).trans tiny
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le lo.le)
      (show Real.pi*t ≤ Real.pi by nlinarith only [small,Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr small)])
    have su := (Real.sin_le (mul_nonneg Real.pi_pos.le lo.le)).trans
      (mul_le_mul_of_nonneg_right Real.pi_le_four lo.le)
    have a := pow_le_pow_left₀ (show 0 ≤ 2*((J:ℝ)*t) by positivity) sp 2
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sn su 2)
      (mul_nonneg (kernel_nonneg J t) jp.le)
    have id := geometric_identity J t
    apply (mul_le_mul_iff_left₀ (show 0 < 16*(J:ℝ)*t^2 by positivity)).mp
    nlinarith only [a,b,id]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem fine_remainder :
  let primitive (K : ℕ) (u : ℝ) : ℝ :=
    -(∑ h ∈ range K, ((1-((h:ℝ)+1)/K)/(Real.pi*((h:ℝ)+1)))*
        Real.sin (2*Real.pi*((h:ℝ)+1)*u))
  let remainder (K : ℕ) (u : ℝ) : ℝ := primitive K u-u+1/2
  ∀ {K : ℕ} (kp : 0<K) {t : ℝ} (tp : 0<t) (ht : t≤1/2), 0 ≤ remainder K t ∧ remainder K t ≤ 1/2 ∧
    remainder K t ≤ (4*(K:ℝ))⁻¹/t := by
  classical
  intro primitive remainder
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  have kernel_nonneg (J : ℕ) (u : ℝ) : 0 ≤ kernel J u := div_nonneg (sq_nonneg _) (Nat.cast_nonneg J)
  have fourier : ∀ (J : ℕ) (pos : 0<J) (u : ℝ), kernel J u =
      1+2*(∑ h ∈ range J, (1-((h:ℝ)+1)/J)*Real.cos (2*Real.pi*(h+1)*u)) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.fourier
  have kernel_upper : ∀ {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (hi : t≤1/2), kernel J t ≤ 1/(4*(J:ℝ)*t^2) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.kernel_upper
  have primitive_deriv (K : ℕ) (kp : 0<K) (u : ℝ) :
      HasDerivAt (primitive K) (1-kernel K u) u := by
    have each (h : ℕ) : HasDerivAt
        (fun t:ℝ => ((1-((h:ℝ)+1)/K)/(Real.pi*((h:ℝ)+1)))*Real.sin (2*Real.pi*((h:ℝ)+1)*t))
        (2*((1-((h:ℝ)+1)/K)*Real.cos (2*Real.pi*((h:ℝ)+1)*u))) u := by
      have d := (((hasDerivAt_id u).const_mul (2*Real.pi*((h:ℝ)+1))).sin).const_mul
        ((1-((h:ℝ)+1)/K)/(Real.pi*((h:ℝ)+1)))
      apply d.congr_deriv
      dsimp
      have pp := Real.pi_pos.ne'
      have hp : (h:ℝ)+1 ≠ 0 := by positivity
      field_simp
    have s := (HasDerivAt.fun_sum (u:=range K) (fun i _ => each i)).fun_neg
    apply s.congr_deriv
    rw [←mul_sum,fourier K kp u]
    ring
  have remainder_deriv (K : ℕ) (kp : 0<K) (u : ℝ) :
      HasDerivAt (remainder K) (-kernel K u) u := by
    apply (((primitive_deriv K kp u).fun_sub (hasDerivAt_id u)).add_const (1/2)).congr_deriv
    ring
  have at_zero (K : ℕ) : remainder K 0 = 1/2 := by simp [remainder,primitive]
  have at_half (K : ℕ) : remainder K (1/2) = 0 := by
    have sin0 (h : ℕ) : Real.sin (2*Real.pi*((h:ℝ)+1)*(1/2))=0 := by
      convert Real.sin_nat_mul_pi (h+1) using 2
      push_cast
      ring
    simp only [remainder,primitive,sin0,mul_zero,sum_const_zero,neg_zero,zero_sub,neg_add_cancel]
  exact fun {K : ℕ} (kp : 0<K) {t : ℝ} (tp : 0<t) (ht : t≤1/2) => by
    have anti : Antitone (remainder K) := antitone_of_deriv_nonpos
      (fun u => (remainder_deriv K kp u).differentiableAt)
      (fun u => by rw [(remainder_deriv K kp u).deriv]; exact neg_nonpos.mpr (kernel_nonneg K u))
    have lo := anti ht
    have high := anti tp.le
    rw [at_half] at lo
    rw [at_zero] at high
    refine ⟨lo,high,?_⟩
    let a := (4*(K:ℝ))⁻¹
    let g := fun y : ℝ => remainder K y-a/y
    have gd (y : ℝ) (hy : 0<y) : HasDerivAt g (-kernel K y+a/y^2) y := by
      apply ((remainder_deriv K kp y).fun_sub ((hasDerivAt_const y a).div (hasDerivAt_id y) hy.ne')).congr_deriv
      dsimp only [id_eq]
      ring
    have mono : MonotoneOn g (Set.Ioc 0 (1/2)) := monotoneOn_of_deriv_nonneg (convex_Ioc ..)
      (fun y hy => (gd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (gd y (interior_subset hy).1).differentiableAt.differentiableWithinAt)
      (by
        intro y hy
        have mem := interior_subset hy
        rw [(gd y mem.1).deriv]
        have h := kernel_upper kp mem.1 mem.2
        dsimp [a]
        rw [one_div,mul_inv_rev] at h
        rw [div_eq_inv_mul]
        linarith only [h])
    have result := mono (show t ∈ Set.Ioc 0 (1/2:ℝ) from ⟨tp,ht⟩)
      (show (1/2:ℝ) ∈ Set.Ioc 0 (1/2:ℝ) from ⟨by norm_num,le_rfl⟩) ht
    dsimp only [g] at result
    rw [at_half] at result
    have ap : 0 ≤ a := inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg K))
    change _ ≤ a/t
    linarith only [result,show 0 ≤ a/(1/2:ℝ) by positivity]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem majorant_frequencies :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  let coeff (J h : ℕ) : ℝ := if h < J then 1-(h:ℝ)/J else 0
  let majorant (K : ℕ) (u : ℝ) : ℝ :=
    (4/(K:ℝ))*(∑ s ∈ range (K.log2+1), kernel (2^s) u)
  let meanTerm (K : ℕ) : ℝ := (4/(K:ℝ))*(K.log2+1)
  let cosineCoeff (K h : ℕ) : ℝ := (8/(K:ℝ))*(∑ s ∈ range (K.log2+1), coeff (2^s) h)
  ∀ (H : ℕ) (u : ℝ), let K := H+1
    majorant K u = meanTerm K +
      ∑ h ∈ Icc 1 H, cosineCoeff K h*Real.cos (2*Real.pi*h*u) := by
  classical
  intro turn base kernel coeff majorant meanTerm cosineCoeff
  have fourier : ∀ (J : ℕ) (pos : 0<J) (u : ℝ), kernel J u =
      1+2*(∑ h ∈ range J, (1-((h:ℝ)+1)/J)*Real.cos (2*Real.pi*(h+1)*u)) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.fourier
  have extend_modes {J H : ℕ} (pos : 0<J) (cap : J ≤ H+1) (f : ℕ → ℝ) :
      (∑ h ∈ range J, (1-((h:ℝ)+1)/J)*f (h+1)) =
      ∑ h ∈ Icc 1 H, coeff J h*f h := by
    have base : (∑ h ∈ range J, (1-((h:ℝ)+1)/J)*f (h+1)) =
        ∑ h ∈ Icc 1 J, (1-(h:ℝ)/J)*f h := by
      simpa using shift_range J (fun h => (1-(h:ℝ)/J)*f h)
    rw [base]
    let D := Icc 1 (J-1)
    have zeroAt : (1-(J:ℝ)/J)*f J=0 := by simp [pos.ne']
    have a : (∑ h ∈ D, (1-(h:ℝ)/J)*f h) = ∑ h ∈ Icc 1 J, (1-(h:ℝ)/J)*f h := by
      apply sum_subset_zero_on_sdiff (by intro h hh; obtain ⟨l,u⟩ := mem_Icc.mp hh; exact mem_Icc.mpr ⟨l,by omega⟩) _ (fun _ _ => rfl)
      intro h hh
      obtain ⟨i,o⟩ := mem_sdiff.mp hh
      have q : h=J := by simp only [D,mem_Icc] at *; omega
      simpa [q] using zeroAt
    rw [←a]
    apply sum_subset_zero_on_sdiff (by intro h hh; obtain ⟨l,u⟩ := mem_Icc.mp hh; exact mem_Icc.mpr ⟨l,by omega⟩)
    · intro h hh
      obtain ⟨hi,ho⟩ := mem_sdiff.mp hh
      have q : ¬h<J := by simp only [D,mem_Icc] at *; omega
      simp [coeff,q]
    · intro h hh
      have q : h<J := by obtain ⟨_,u⟩ := mem_Icc.mp hh; omega
      simp [coeff,q]
  have kernel_frequencies {J H : ℕ} (pos : 0<J) (cap : J ≤ H+1) (t : ℝ) :
      kernel J t = 1 + 2*(∑ h ∈ Icc 1 H, coeff J h*Real.cos (2*Real.pi*h*t)) := by
    rw [fourier J pos t]
    simpa using congrArg (fun v : ℝ => 1+2*v) (extend_modes pos cap (fun h => Real.cos (2*Real.pi*h*t)))
  exact fun (H : ℕ) (u : ℝ) => by
    dsimp only
    let K := H+1
    let S := range (K.log2+1)
    have scale (s : ℕ) (hs : s ∈ S) : 2^s ≤ H+1 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show s ≤ K.log2 by have := mem_range.mp hs; omega)).trans (Nat.log2_self_le (Nat.succ_ne_zero H))
    change (4/(K:ℝ))*(∑ s ∈ S,kernel (2^s) u)=_
    rw [sum_congr rfl (fun s hs => kernel_frequencies (by positivity : 0<2^s) (scale s hs) u),sum_add_distrib,←mul_sum,sum_comm,mul_add]
    congr 1
    · simp [S,meanTerm,K]
    · simp only [cosineCoeff,mul_assoc,sum_mul,←mul_sum]
      ring


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem majorant_mass :
  let coeff (J h : ℕ) : ℝ := if h < J then 1-(h:ℝ)/J else 0
  let cosineCoeff (K h : ℕ) : ℝ := (8/(K:ℝ))*(∑ s ∈ range (K.log2+1), coeff (2^s) h)
  ∀ (H : ℕ), (∑ h ∈ Icc 1 H, |cosineCoeff (H+1) h|) ≤ 8 := by
  classical
  intro coeff cosineCoeff
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  have pos_coeff {J h : ℕ} : 0 ≤ coeff J h := by
    dsimp only [coeff]
    split_ifs with l
    · have jp : (0:ℝ) < J := by exact_mod_cast (show 0<J by omega)
      exact sub_nonneg.mpr ((div_le_one jp).mpr (by exact_mod_cast l.le))
    · rfl
  let majorant (K : ℕ) (u : ℝ) : ℝ :=
    (4/(K:ℝ))*(∑ s ∈ range (K.log2+1), kernel (2^s) u)
  have kernel_zero {J : ℕ} (hp : 0<J) : kernel J 0 = J := by
    have base1 : base 0=1 := by simp [base,turn]
    simp [kernel,base1,Complex.norm_natCast, pow_two, hp.ne']
  let meanTerm (K : ℕ) : ℝ := (4/(K:ℝ))*(K.log2+1)
  have majorant_frequencies : ∀ (H : ℕ) (u : ℝ), let K := H+1
      majorant K u = meanTerm K +
        ∑ h ∈ Icc 1 H, cosineCoeff K h*Real.cos (2*Real.pi*h*u) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.majorant_frequencies
  exact fun (H : ℕ) => by
    let K := H+1
    have kp : 0<K := Nat.succ_pos _
    have kpos : (0:ℝ)<K := by exact_mod_cast kp
    have non (h : ℕ) : 0 ≤ cosineCoeff K h := mul_nonneg (div_nonneg (by norm_num) kpos.le) (sum_nonneg (fun _ _ => pos_coeff))
    have identity := majorant_frequencies H 0
    change majorant K 0 = meanTerm K+_ at identity
    simp only [mul_zero,Real.cos_zero,mul_one] at identity
    change (∑ h ∈ Icc 1 H, |cosineCoeff K h|) ≤ 8
    simp_rw [abs_of_nonneg (non _)]
    have mpos : 0 ≤ meanTerm K := by dsimp [meanTerm]; positivity
    have geom := geom_sum_mul (2:ℝ) (K.log2+1)
    norm_num at geom
    have maxPow := Nat.log2_self_le kp.ne'
    have bound : (2:ℝ)^(K.log2+1) ≤ 2*K := by
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast maxPow) (by norm_num)
    have mj : majorant K 0 ≤ 8 := by
      dsimp only [majorant]
      simp_rw [kernel_zero (by positivity : 0 < 2^_)]
      push_cast
      rw [div_mul_eq_mul_div,div_le_iff₀ kpos]
      linarith only [bound,geom]
    linarith only [mj,identity,mpos]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem mean_bound :
  let meanTerm (K : ℕ) : ℝ := (4/(K:ℝ))*(K.log2+1)
  ∀ {H : ℕ} (hp : 0<H), meanTerm (H+1) ≤ 8*(1+Real.log H)/((H:ℝ)+1) := by
  classical
  intro meanTerm
  exact fun {H : ℕ} (hp : 0<H) => by
    let K := H+1
    have hs : (2:ℝ)^K.log2 ≤ K := by exact_mod_cast (Nat.log2_self_le (Nat.succ_ne_zero H))
    have q := Real.log_le_log (show 0 < (2:ℝ)^K.log2 by positivity) hs
    rw [Real.log_pow] at q
    have hpos : (0:ℝ)<H := by exact_mod_cast hp
    have kbound : (K:ℝ) ≤ 2*H := by exact_mod_cast (show K ≤ 2*H by dsimp [K]; omega)
    have b := Real.log_le_log (show (0:ℝ)<K by exact_mod_cast Nat.succ_pos H) kbound
    rw [Real.log_mul (by norm_num) hpos.ne'] at b
    have ll := Real.log_two_gt_d9
    have lu := Real.log_two_lt_d9
    have upper : (K.log2:ℝ) ≤ 2*Real.log H+1 := by
      by_cases z : 1 ≤ (K.log2:ℝ)
      · have c := mul_nonneg (sub_nonneg.mpr z) (show 0 ≤ Real.log 2-1/2 by linarith)
        linarith only [q,b,c]
      · linarith [Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hp)]
    change 4/(K:ℝ)*(K.log2+1) ≤ _
    have hh : (H:ℝ)+1=(K:ℝ) := by simp [K]
    rw [hh,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (show 0<(K:ℝ) by exact_mod_cast Nat.succ_pos H)]
    linarith


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem global_majorant :
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  let primitive (K : ℕ) (u : ℝ) : ℝ :=
    -(∑ h ∈ range K, ((1-((h:ℝ)+1)/K)/(Real.pi*((h:ℝ)+1)))*
        Real.sin (2*Real.pi*((h:ℝ)+1)*u))
  let majorant (K : ℕ) (u : ℝ) : ℝ :=
    (4/(K:ℝ))*(∑ s ∈ range (K.log2+1), kernel (2^s) u)
  ∀ {K : ℕ} (kp : 0<K) (u : ℝ), |Int.fract u-1/2-primitive K u| ≤ majorant K u := by
  classical
  intro turn base kernel primitive majorant
  have kernel_nonneg (J : ℕ) (u : ℝ) : 0 ≤ kernel J u := div_nonneg (sq_nonneg _) (Nat.cast_nonneg J)
  have fourier : ∀ (J : ℕ) (pos : 0<J) (u : ℝ), kernel J u =
      1+2*(∑ h ∈ range J, (1-((h:ℝ)+1)/J)*Real.cos (2*Real.pi*(h+1)*u)) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.fourier
  have kernel_lower : ∀ {J : ℕ} (pos : 0<J) {t : ℝ} (lo : 0<t) (tiny : (J:ℝ)*t≤1/2), (J:ℝ)/4 ≤ kernel J t := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.kernel_lower
  let remainder (K : ℕ) (u : ℝ) : ℝ := primitive K u-u+1/2
  have fine_remainder : ∀ {K : ℕ} (kp : 0<K) {t : ℝ} (tp : 0<t) (ht : t≤1/2), 0 ≤ remainder K t ∧ remainder K t ≤ 1/2 ∧
      remainder K t ≤ (4*(K:ℝ))⁻¹/t := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.fine_remainder
  have component_major {K s : ℕ} (ks : s ≤ K.log2) (t : ℝ) :
      4/(K:ℝ)*kernel (2^s) t ≤ majorant K t :=
    mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => kernel_nonneg (2^i) t) (mem_range.mpr (by omega)))
      (div_nonneg (by norm_num) (Nat.cast_nonneg K))
  have kernel_zero {J : ℕ} (hp : 0<J) : kernel J 0 = J := by
    have base1 : base 0=1 := by simp [base,turn]
    simp [kernel,base1,Complex.norm_natCast, pow_two, hp.ne']
  have near_zero {K : ℕ} (kp : 0<K) {t : ℝ} (tp : 0 ≤ t) (ht : t≤1/2) :
      |(t-1/2)-primitive K t| ≤ majorant K t := by
    have kp' : (0:ℝ)<K := by exact_mod_cast kp
    by_cases zero : t=0
    · subst t
      have comp := component_major (K:=K) (s:=K.log2) le_rfl 0
      rw [kernel_zero (by positivity)] at comp
      have sz : (K:ℝ) ≤ 2*(2:ℝ)^K.log2 := by exact_mod_cast
        (show K ≤ 2*2^K.log2 by simpa [pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=K)).le)
      have cc : 1/2 ≤ 4/(K:ℝ)*((2^K.log2:ℕ):ℝ) := by
        push_cast
        rw [div_mul_eq_mul_div,le_div_iff₀ kp']
        linarith only [sz,show 0 ≤ (2:ℝ)^K.log2 by positivity]
      simpa [primitive] using cc.trans comp
    have pos : 0<t := lt_of_le_of_ne tp (Ne.symm zero)
    let S := (range (K.log2+1)).filter (fun i => (2:ℝ)^i*t ≤ 1/2)
    have z : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),by simpa using ht⟩
    let s := S.max' ⟨0,z⟩
    have ss := mem_filter.mp (S.max'_mem ⟨0,z⟩)
    have sr : s ≤ K.log2 := by have := mem_range.mp ss.1; omega
    have tiny : ((2^s:ℕ):ℝ)*t ≤ 1/2 := by exact_mod_cast ss.2
    have kl := kernel_lower (show 0<2^s by positivity) pos tiny
    have cc := component_major sr t
    have cover : (2:ℝ)^s/K ≤ majorant K t := by
      have w := (mul_le_mul_of_nonneg_left kl (show 0 ≤ 4/(K:ℝ) by positivity)).trans cc
      push_cast at w
      calc _ = 4/(K:ℝ)*((2:ℝ)^s/4) := by ring
           _ ≤ _ := w
    obtain ⟨non,half,inv⟩ := fine_remainder kp pos ht
    have eq : |(t-1/2)-primitive K t|=remainder K t := by
      rw [show (t-1/2)-primitive K t = -remainder K t by dsimp [remainder]; ring,abs_neg,abs_of_nonneg non]
    rw [eq]
    apply le_trans _ cover
    by_cases top : s=K.log2
    · apply half.trans
      apply (le_div_iff₀ kp').mpr
      have q := Nat.lt_log2_self (n:=K)
      rw [←top,pow_succ] at q
      have qs : (K:ℝ) ≤ (2:ℝ)^s*2 := by exact_mod_cast q.le
      linarith
    · have stop : ¬(2:ℝ)^(s+1)*t ≤ 1/2 := by
        intro bad
        have inS : s+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩
        have maxed : s+1 ≤ s := S.le_max' _ inS
        omega
      rw [pow_succ] at stop
      apply inv.trans
      rw [div_le_div_iff₀ pos kp']
      rw [mul_comm ((4*(K:ℝ))⁻¹),mul_inv_rev,←mul_assoc,mul_inv_cancel₀ kp'.ne',one_mul]
      linarith only [lt_of_not_ge stop]
  have base_translate (u : ℝ) (a : ℤ) : base (u+a) = base u := by
    dsimp only [base, turn]
    rw [show 2*(Real.pi*(u+a)) = 2*(Real.pi*u)+a*(2*Real.pi) by ring]
    push_cast
    rw [add_mul,Complex.exp_add,show (a:ℂ)*(2*(Real.pi:ℂ))*I=(a:ℂ)*(2*(Real.pi:ℂ)*I) by ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have kernel_translate (K : ℕ) (u : ℝ) (a : ℤ) : kernel K (u+a) = kernel K u := by simp [kernel,base_translate]
  have kernel_neg (K : ℕ) (u : ℝ) : kernel K (-u)=kernel K u := by
    by_cases kp : K=0
    · simp [kp,kernel]
    · rw [fourier _ (Nat.pos_of_ne_zero kp),fourier _ (Nat.pos_of_ne_zero kp)]
      simp
  have primitive_translate (K : ℕ) (u : ℝ) (a : ℤ) : primitive K (u+a)=primitive K u := by
    have s (h : ℕ) : Real.sin (2*Real.pi*((h:ℝ)+1)*(u+a))=Real.sin (2*Real.pi*((h:ℝ)+1)*u) := by
      convert Real.sin_add_int_mul_two_pi (2*Real.pi*((h:ℝ)+1)*u) (((h:ℤ)+1)*a) using 2
      push_cast
      ring
    simp [primitive,s]
  have primitive_neg (K : ℕ) (u : ℝ) : primitive K (-u)= -primitive K u := by
    simp [primitive]
  have majorant_translate (K : ℕ) (u : ℝ) (a : ℤ) : majorant K (u+a)=majorant K u := by
    simp [majorant,kernel_translate]
  have majorant_neg (K : ℕ) (u : ℝ) : majorant K (-u)=majorant K u := by
    simp [majorant,kernel_neg]
  exact fun {K : ℕ} (kp : 0<K) (u : ℝ) => by
    let r := Int.fract u
    have rz : 0 ≤ r := Int.fract_nonneg _
    have ro : r < 1 := Int.fract_lt_one _
    have atU : r+(⌊u⌋:ℤ) = u := Int.fract_add_floor u
    have pr : primitive K u = primitive K r := atU ▸ primitive_translate K r ⌊u⌋
    have gr : majorant K u = majorant K r := atU ▸ majorant_translate K r ⌊u⌋
    rw [pr,gr]
    by_cases half : r≤1/2
    · exact near_zero kp rz half
    · have p : primitive K (1-r) = -primitive K r := by
        rw [show 1-r = -r+((1:ℤ):ℝ) by norm_num; ring,primitive_translate,primitive_neg]
      have g : majorant K (1-r) = majorant K r := by
        rw [show 1-r = -r+((1:ℤ):ℝ) by norm_num; ring,majorant_translate,majorant_neg]
      have result := near_zero kp (show 0 ≤ 1-r by linarith) (show 1-r ≤ 1/2 by linarith)
      rw [p,g] at result
      change |r-1/2-primitive K r| ≤ _
      rw [←abs_neg,show -(r-1/2-primitive K r)=(1-r-1/2)- -primitive K r by ring]
      exact result


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem typeII_support :
  let low (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≤ U then f n else 0, by simp⟩
  let high (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := f - low U f
  ∀ (U n : ℕ), let A := low U moebius
    let B := high U moebius
    ((high U (A*A)) n ≠ 0 → U < n ∧ n ≤ U^2) ∧
    ((B*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n ≠ 0 → U < n) ∧ (B n ≠ 0 → U < n) := by
  classical
  intro low high
  have low_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : low U f n = if n ≤ U then f n else 0 := rfl
  have high_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : high U f n = if U < n then f n else 0 := by
    change f n - (if n ≤ U then f n else 0) = _
    split_ifs <;> simp_all <;> omega
  have high_zero_product (U n : ℕ) (f g : ArithmeticFunction ℤ) (hn : n ≤ U) :
      (high U f*g) n = 0 := by
    rw [mul_apply]
    apply sum_eq_zero
    intro a ha
    have d := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
    rw [high_apply,if_neg (by omega),zero_mul]
  have low_product_support (U n : ℕ) (f g : ArithmeticFunction ℤ) (hn : U^2 < n) :
      (low U f*low U g) n = 0 := by
    rw [mul_apply]
    apply sum_eq_zero
    intro a ha
    have prod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    rw [low_apply,low_apply]
    split_ifs with h1 h2
    · have := Nat.mul_le_mul h1 h2
      rw [←pow_two,prod] at this
      omega
    all_goals simp
  exact fun (U n : ℕ) => by
    dsimp only
    constructor
    · intro h
      rw [high_apply] at h
      by_cases s : U < n
      · rw [if_pos s] at h
        exact ⟨s,le_of_not_gt fun t => h (low_product_support U n _ _ t)⟩
      · simp [s] at h
    constructor
    · intro h
      exact lt_of_not_ge fun s => h (high_zero_product U n _ _ s)
    · intro h
      by_contra! s
      simp [high_apply,not_lt_of_ge s] at h


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem dyadic_phase :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M) (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑J : Set ℕ)), ‖∑ m ∈ J, phase Y m‖ ≤ 11*(Real.sqrt (Y/(M:ℝ))+(M:ℝ)/Real.sqrt (Y/(M:ℝ))) := by
  classical
  intro phase
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  have first_difference_test : ∀ (z : ℕ → ℂ) (a : ℕ → ℝ) (l h : ℕ) {δ : ℝ} (positive : 0 < δ) (unit : ∀ k, ‖z k‖=1) (rangeA : ∀ k ≤ h, Real.pi*δ ≤ a (l+k) ∧ a (l+k) ≤ Real.pi*(1-δ)) (orderA : ∀ k < h, a (l+k) ≤ a (l+k+1)) (ratio : ∀ k < h, z (l+k+1) = z (l+k)*turn (a (l+k))), ‖∑ k ∈ range h, z (l+k)‖ ≤ 1/δ := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.first_difference_test
  let slope (Y : ℝ) (k : ℕ) : ℝ := Y/((k:ℝ)*((k:ℝ)+1))
  have slope_antitone {Y : ℝ} (hY : 0 ≤ Y) {k : ℕ} (hk : 0 < k) :
      slope Y (k+1) ≤ slope Y k := by
    have p : 0 < (k:ℝ) := by exact_mod_cast hk
    dsimp [slope]
    push_cast
    apply div_le_div_of_nonneg_left hY (by positivity)
    nlinarith
  have phase_ratio (Y : ℝ) (c : ℤ) {k : ℕ} (hk : 0 < k) :
      phase Y (k+1) = phase Y k*turn (Real.pi*((c:ℝ)-slope Y k)) := by
    have p : 0 < (k:ℝ) := by exact_mod_cast hk
    have q : (0:ℝ)<k+1 := by linarith
    have e : 2*Real.pi*Y/(k:ℝ)+2*(Real.pi*((c:ℝ)-slope Y k)) =
        2*Real.pi*Y/((k:ℝ)+1)+c*(2*Real.pi) := by
      dsimp only [slope]
      field_simp
      ring
    dsimp only [phase,turn]
    rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add,e]
    push_cast
    rw [add_mul,Complex.exp_add]
    have z := Complex.exp_int_mul_two_pi_mul_I c
    rw [show (c:ℂ)*(2*(Real.pi:ℂ))*I=c*(2*(Real.pi:ℂ)*I) by ring,z,mul_one]
  have reciprocal_strip (Y : ℝ) (hY : 0 ≤ Y) (l h : ℕ) (hl : 0 < l) (c : ℤ)
      {δ : ℝ} (positive : 0 < δ)
      (strip : ∀ k ≤ h, (c:ℝ)-1+δ ≤ slope Y (l+k) ∧ slope Y (l+k) ≤ c-δ) :
      ‖∑ k ∈ range h, phase Y (l+k)‖ ≤ 1/δ := by
    let a := fun k => Real.pi*((c:ℝ)-slope Y k)
    refine first_difference_test (phase Y) a l h positive (fun k => ?_) ?_ ?_ ?_
    · exact norm_exp_ofReal_mul_I (2*Real.pi*Y/k)
    · intro k hk
      obtain ⟨lo,hi⟩ := strip k hk
      dsimp only [a]
      constructor <;> apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le <;> linarith
    · intro k _
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact sub_le_sub_left (slope_antitone hY (by omega : 0 < l+k)) _
    · intro k _
      exact phase_ratio Y c (by omega)
  have slope_spacing (Y : ℝ) (hY : 0 ≤ Y) (M k : ℕ) (hk : M ≤ k) (hu : k < 2*M) :
      Y/(8*(M:ℝ)^3) ≤ slope Y k-slope Y (k+1) := by
    have pm : 0 < M := by omega
    have pk : 0 < (k:ℝ) := by exact_mod_cast (pm.trans_le hk)
    have pm' : 0 < (M:ℝ) := by exact_mod_cast pm
    have cap : (k:ℝ) ≤ 2*M := by exact_mod_cast hu.le
    have cap1 : (k:ℝ)+1 ≤ 2*M := by exact_mod_cast hu
    have cap2 : (k:ℝ)+2 ≤ 3*M := by exact_mod_cast (show k+2 ≤ 3*M by omega)
    have formula : slope Y k-slope Y (k+1) =
        2*Y/((k:ℝ)*((k:ℝ)+1)*((k:ℝ)+2)) := by
      dsimp [slope]
      push_cast
      field_simp
      ring
    rw [formula]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have major := mul_le_mul_of_nonneg_right (mul_le_mul cap cap1 (by positivity) (by positivity)) (by positivity : 0 ≤ (k:ℝ)+2)
    have major' := mul_le_mul_of_nonneg_left cap2 (by positivity : 0 ≤ (2*(M:ℝ))*(2*M))
    have h := mul_le_mul_of_nonneg_left (major.trans major') hY
    nlinarith only [h,mul_nonneg hY (pow_nonneg pm'.le 3)]
  have slope_spread (Y : ℝ) (hY : 0 ≤ Y) (M l h : ℕ) (lo : M ≤ l) (hi : l+h ≤ 2*M) :
      (h:ℝ)*(Y/(8*(M:ℝ)^3)) ≤ slope Y l-slope Y (l+h) := by
    have s := sum_le_sum (s := range h) (fun k hk =>
      slope_spacing Y hY M (l+k) (by omega) (by have := mem_range.mp hk; omega))
    rw [sum_const,card_range,nsmul_eq_mul] at s
    calc
      _ ≤ ∑ k ∈ range h, (slope Y (l+k)-slope Y (l+k+1)) := s
      _ = _ := by
        have u := sum_range_sub (fun k => -slope Y (l+k)) h
        simpa only [←Nat.add_assoc,Nat.add_zero,neg_sub_neg,neg_sub_neg] using u
  have thin_strip (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M)
      (S : Finset ℕ) (sub : S ⊆ Ico M (2*M)) (a b : ℝ)
      (inside : ∀ k ∈ S, a ≤ slope Y k ∧ slope Y k ≤ b) (width : a ≤ b) :
      ((S.card:ℝ)-1)*(Y/(8*(M:ℝ)^3)) ≤ b-a := by
    by_cases empty : S.Nonempty
    · let l := S.min' empty
      let r := S.max' empty
      have lm : l ∈ S := min'_mem .. 
      have rm : r ∈ S := max'_mem ..
      have lr : l ≤ r := min'_le _ _ rm
      have hl := (mem_Ico.mp (sub lm)).1
      have hr := (mem_Ico.mp (sub rm)).2
      have s := slope_spread Y hY.le M l (r-l) hl (by omega)
      rw [show l+(r-l)=r by omega, Nat.cast_sub lr] at s
      have cont : S ⊆ Icc l r := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
      have cc := card_le_card cont
      rw [Nat.card_Icc] at cc
      have cn : S.card+l ≤ r+1 := by omega
      have cn' : (S.card:ℝ)+(l:ℝ) ≤ r+1 := by exact_mod_cast cn
      have comp := mul_le_mul_of_nonneg_right (show (S.card:ℝ)-1 ≤ r-l by linarith) (show 0 ≤ Y/(8*(M:ℝ)^3) by positivity)
      linarith only [s,comp,(inside l lm).2,(inside r rm).1]
    · have e := not_nonempty_iff_eq_empty.mp empty
      rw [e,card_empty]
      push_cast
      have q : 0 ≤ Y/(8*(M:ℝ)^3) := by positivity
      linarith
  have slope_le {Y : ℝ} (positive : 0 ≤ Y) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
      slope Y y ≤ slope Y x := by
    have pos : 0 < (x:ℝ) := by exact_mod_cast hx
    have le : (x:ℝ) ≤ y := by exact_mod_cast hxy
    apply div_le_div_of_nonneg_left positive (by positivity)
    exact mul_le_mul le (by linarith) (by positivity) (by positivity)
  have good_sum (Y : ℝ) (hY : 0 ≤ Y) (M : ℕ) (hM : 0 < M)
      (S : Finset ℕ) (sub : S ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑S : Set ℕ))
      (c : ℤ) {δ : ℝ} (hd : 0 < δ)
      (strip : ∀ m ∈ S, (c:ℝ)-1+δ ≤ slope Y m ∧ slope Y m ≤ c-δ) :
      ‖∑ m ∈ S, phase Y m‖ ≤ 1/δ+1 := by
    by_cases ne : S.Nonempty
    · let l := S.min' ne
      let r := S.max' ne
      have lm : l ∈ S := min'_mem ..
      have rm : r ∈ S := max'_mem ..
      have lr : l ≤ r := min'_le _ _ rm
      have eq : S = Icc l r := by
        ext k
        exact ⟨fun h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩,
          fun h => conn.out lm rm (mem_Icc.mp h)⟩
      have b := reciprocal_strip Y hY l (r-l) (hM.trans_le (mem_Ico.mp (sub lm)).1) c hd
        (fun k hk => strip _ (eq ▸ mem_Icc.mpr ⟨by omega,by omega⟩))
      rw [eq,←sum_Ico_add_eq_sum_Icc lr,sum_Ico_eq_sum_range]
      have hz : ‖phase Y r‖=1 := norm_exp_ofReal_mul_I _
      exact (norm_add_le ..).trans (add_le_add b hz.le)
    · simp [not_nonempty_iff_eq_empty.mp ne]
      positivity
  have absolute_count (Y : ℝ) (S : Finset ℕ) : ‖∑ m ∈ S,phase Y m‖ ≤ S.card := by
    calc
      _ ≤ ∑ m ∈ S, ‖phase Y m‖ := norm_sum_le .. 
      _ = _ := by simp only [phase,norm_exp_ofReal_mul_I,sum_const,nsmul_eq_mul,mul_one]
  have thin_card {Y δ : ℝ} (hY : 0 < Y) {M : ℕ} (hM : 0 < M) (hd : 0 ≤ δ)
      (S : Finset ℕ) (sub : S ⊆ Ico M (2*M)) (a : ℝ)
      (inside : ∀ k ∈ S, a ≤ slope Y k ∧ slope Y k ≤ a+δ) :
      (S.card:ℝ) ≤ 1+8*δ*(M:ℝ)^3/Y := by
    have b := thin_strip Y hY M hM S sub a (a+δ) inside (by linarith)
    have pm : 0 < (M:ℝ) := by exact_mod_cast hM
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ 8*(M:ℝ)^3 by positivity)
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)] at c
    convert (show (S.card:ℝ) ≤ (Y+8*δ*(M:ℝ)^3)/Y from (le_div_iff₀ hY).mpr (by nlinarith only [c])) using 1 <;> field_simp
    <;> ring
  have cell_bound (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M) (d : ℕ)
      (S : Finset ℕ) (sub : S ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑S : Set ℕ))
      (cell : ∀ k ∈ S, (d:ℝ) ≤ slope Y k ∧ slope Y k < d+1)
      {δ : ℝ} (hd : 0 < δ) :
      ‖∑ m ∈ S, phase Y m‖ ≤ 3+1/δ+16*δ*(M:ℝ)^3/Y := by
    classical
    let a := (d:ℝ)+δ
    let b := (d:ℝ)+1-δ
    let L := S.filter (fun k => slope Y k < a)
    let R := S.filter (fun k => ¬slope Y k < a)
    let H := R.filter (fun k => b < slope Y k)
    let G := R.filter (fun k => ¬b < slope Y k)
    have ul : (L.card:ℝ) ≤ 1+8*δ*(M:ℝ)^3/Y := thin_card hY hM hd.le L
      ((filter_subset ..).trans sub) d (fun k hk => ⟨(cell k (mem_filter.mp hk).1).1,(mem_filter.mp hk).2.le⟩)
    have uh : (H.card:ℝ) ≤ 1+8*δ*(M:ℝ)^3/Y := thin_card hY hM hd.le H
      ((filter_subset ..).trans ((filter_subset ..).trans sub)) b (fun k hk => by
        have up := (cell k (mem_filter.mp (mem_filter.mp hk).1).1).2
        exact ⟨(mem_filter.mp hk).2.le,by dsimp [b]; linarith⟩)
    have good (k : ℕ) : k ∈ G ↔ k ∈ S ∧ a ≤ slope Y k ∧ slope Y k ≤ b := by
      simp only [G,R,mem_filter,not_lt,and_assoc]
    have ordered : Set.OrdConnected (↑G : Set ℕ) := by
      constructor
      intro x hx y hy z hz
      obtain ⟨xs,xl,xu⟩ := (good x).mp hx
      obtain ⟨ys,yl,yu⟩ := (good y).mp hy
      have zs : z ∈ S := conn.out xs ys hz
      exact (good z).mpr ⟨zs,yl.trans (slope_le hY.le (hM.trans_le (mem_Ico.mp (sub zs)).1) hz.2),
        (slope_le hY.le (hM.trans_le (mem_Ico.mp (sub xs)).1) hz.1).trans xu⟩
    have ug : ‖∑ k ∈ G,phase Y k‖ ≤ 1/δ+1 := good_sum Y hY.le M hM G
      (fun k hk => sub ((good k).mp hk).1) ordered ((d:ℤ)+1) hd (fun k hk => by
        obtain ⟨_,l,u⟩ := (good k).mp hk
        dsimp [a,b] at l u
        push_cast
        constructor <;> linarith)
    have r1 : (∑ k ∈ L,phase Y k)+(∑ k ∈ R,phase Y k)=∑ k ∈ S,phase Y k := sum_filter_add_sum_filter_not _ _ _
    have r2 : (∑ k ∈ H,phase Y k)+(∑ k ∈ G,phase Y k)=∑ k ∈ R,phase Y k := sum_filter_add_sum_filter_not _ _ _
    rw [←r1,←r2]
    have p := norm_add_le (∑ k ∈ L,phase Y k) ((∑ k ∈ H,phase Y k)+(∑ k ∈ G,phase Y k))
    have q := norm_add_le (∑ k ∈ H,phase Y k) (∑ k ∈ G,phase Y k)
    apply (p.trans (add_le_add le_rfl q)).trans
    apply (add_le_add ((absolute_count Y L).trans ul) (add_le_add ((absolute_count Y H).trans uh) ug)).trans
    exact le_of_eq (by ring)
  have all_cells (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M)
      (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑J : Set ℕ))
      {δ : ℝ} (hd : 0 < δ) :
      ‖∑ m ∈ J, phase Y m‖ ≤ (1+Y/(M:ℝ)^2)*(3+1/δ+16*δ*(M:ℝ)^3/Y) := by
    classical
    let q := fun k => ⌊slope Y k⌋₊
    let C := ⌊Y/(M:ℝ)^2⌋₊
    let fibre := fun d => J.filter (fun k => q k=d)
    have pm : 0 < (M:ℝ) := by exact_mod_cast hM
    have into (k) (hk : k ∈ J) : q k ∈ range (C+1) := by
      have bound := slope_le hY.le hM (mem_Ico.mp (sub hk)).1
      have bc : slope Y M ≤ Y/(M:ℝ)^2 := by
        apply div_le_div_of_nonneg_left hY.le (by positivity)
        nlinarith
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bound.trans bc)))
    have each (d : ℕ) (_ : d ∈ range (C+1)) : ‖∑ m ∈ fibre d,phase Y m‖ ≤
        3+1/δ+16*δ*(M:ℝ)^3/Y := by
      apply cell_bound Y hY M hM d _ ((filter_subset ..).trans sub) _ _ hd
      · constructor
        intro x hx y hy z hz
        obtain ⟨xm,xd⟩ := mem_filter.mp (show x ∈ fibre d from hx)
        obtain ⟨ym,yd⟩ := mem_filter.mp (show y ∈ fibre d from hy)
        have zm : z ∈ J := conn.out xm ym hz
        have l := Nat.floor_mono (slope_le hY.le (hM.trans_le (mem_Ico.mp (sub zm)).1) hz.2)
        have r := Nat.floor_mono (slope_le hY.le (hM.trans_le (mem_Ico.mp (sub xm)).1) hz.1)
        exact mem_filter.mpr ⟨zm,le_antisymm (r.trans xd.le) (yd.ge.trans l)⟩
      · intro k hk
        have eq := (mem_filter.mp hk).2
        exact (Nat.floor_eq_iff (by dsimp [slope]; positivity)).mp eq
    have b := (norm_sum_le (range (C+1)) (fun d => ∑ k ∈ fibre d,phase Y k)).trans (sum_le_sum each)
    change ‖∑ d ∈ range (C+1), ∑ k ∈ J.filter (fun k => q k=d),phase Y k‖ ≤ _ at b
    rw [sum_fiberwise_of_maps_to into,sum_const,card_range,nsmul_eq_mul] at b
    have count : ((C+1:ℕ):ℝ) ≤ 1+Y/(M:ℝ)^2 := by
      have f := Nat.floor_le (show 0 ≤ Y/(M:ℝ)^2 by positivity)
      dsimp only [C]
      push_cast
      linarith
    exact b.trans (mul_le_mul_of_nonneg_right count (by positivity))
  exact fun (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M) (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑J : Set ℕ)) => by
    let T := Real.sqrt (Y/(M:ℝ))
    have pm : 0 < (M:ℝ) := by exact_mod_cast hM
    have pt : 0 < T := Real.sqrt_pos_of_pos (by positivity)
    have sq : T^2 = Y/(M:ℝ) := Real.sq_sqrt (by positivity)
    have identity := (eq_div_iff pm.ne').mp sq
    change _ ≤ 11*(T+(M:ℝ)/T)
    by_cases large : (M:ℝ) ≤ T
    · have c := card_le_card sub
      rw [Nat.card_Ico] at c
      have cap : (J.card:ℝ) ≤ M := by exact_mod_cast (show J.card ≤ M by omega)
      have b := (absolute_count Y J).trans cap
      linarith only [b,large,pt,div_pos pm pt]
    let δ := T/(4*M)
    have hd : 0 < δ := by dsimp only [δ]; positivity
    have b := all_cells Y hY M hM J sub conn hd
    have term : 3+1/δ+16*δ*(M:ℝ)^3/Y = 3+8*(M:ℝ)/T := by
      dsimp only [δ]
      rw [←identity]
      field_simp
      ring
    rw [term] at b
    have up : 3+8*(M:ℝ)/T ≤ 11*((M:ℝ)/T) := by
      have q : 1 ≤ (M:ℝ)/T := (one_le_div pt).mpr (le_of_not_ge large)
      rw [mul_div_assoc]
      linarith only [q]
    apply b.trans ((mul_le_mul_of_nonneg_left up (show 0 ≤ 1+Y/(M:ℝ)^2 by positivity)).trans ?_)
    rw [←identity]
    apply le_of_eq
    field_simp
    ring


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem short_lag_dispersion :
  ∀ (M : Finset ℕ) (N Q : ℕ) (hQ : 0<Q) (hQN : Q ≤ N) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (F : ℕ → ℝ) (d : ℝ) (pos : ∀ q ∈ Ico 1 Q, 0 ≤ F q) (diag : ∀ u ∈ Ico N (2*N), ‖∑ m ∈ M, K m u*conj (K m u)‖ ≤ d) (off : ∀ u ∈ Ico N (2*N), ∀ v ∈ Ico N (2*N), u<v → v<u+Q →
      ‖∑ m ∈ M, K m u*conj (K m v)‖ ≤ F (v-u)), (Q:ℝ)*‖∑ m ∈ M, a m*(∑ u ∈ Ico N (2*N), b u*K m u)‖^2 ≤
      (2*N:ℝ)*(∑ m ∈ M, ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
        (d+2*∑ q ∈ Ico 1 Q, F q) := by
  classical
  let low (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≤ U then f n else 0, by simp⟩
  let high (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := f - low U f
  have lag_sum (W : Finset ℕ) (u Q : ℕ) (hu : u ∈ W) (F G : ℕ → ℝ) (d : ℝ)
      (hF : ∀ q ∈ Ico 1 Q, 0 ≤ F q) (diag : G u ≤ d)
      (close : ∀ v ∈ W, v < u+Q ∧ u < v+Q)
      (low : ∀ v ∈ W, v<u → G v ≤ F (u-v))
      (high : ∀ v ∈ W, u<v → G v ≤ F (v-u)) :
      ∑ v ∈ W, G v ≤ d+2*∑ q ∈ Ico 1 Q, F q := by
    have inject_sum (S : Finset ℕ) (i : ℕ → ℕ) (hi : Set.InjOn i ↑S)
        (into : ∀ v ∈ S, i v ∈ Ico 1 Q) :
        (∑ v ∈ S, F (i v)) ≤ ∑ q ∈ Ico 1 Q, F q := by
      rw [← sum_image hi]
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
        exact into v hv
      · intro q hq _
        exact hF q hq
    have left : (∑ v ∈ W.filter (fun v => v<u), F (u-v)) ≤ ∑ q ∈ Ico 1 Q, F q := by
      refine inject_sum _ (fun v => u-v) ?_ ?_
      · intro v hv w hw eqn
        obtain ⟨_,hv⟩ := mem_filter.mp hv
        obtain ⟨_,hw⟩ := mem_filter.mp hw
        dsimp at eqn
        omega
      · intro v hv
        obtain ⟨hv,hle⟩ := mem_filter.mp hv
        have ht := (close v hv).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have right : (∑ v ∈ W.filter (fun v => u<v), F (v-u)) ≤ ∑ q ∈ Ico 1 Q, F q := by
      refine inject_sum _ (fun v => v-u) ?_ ?_
      · intro v hv w hw eqn
        obtain ⟨_,hv⟩ := mem_filter.mp hv
        obtain ⟨_,hw⟩ := mem_filter.mp hw
        dsimp at eqn
        omega
      · intro v hv
        obtain ⟨hv,hle⟩ := mem_filter.mp hv
        have ht := (close v hv).1
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have maj : (∑ v ∈ W, G v) ≤ ∑ v ∈ W,
        ((if u=v then d else 0)+(if v<u then F (u-v) else 0)+(if u<v then F (v-u) else 0)) := by
      apply sum_le_sum
      intro v hv
      rcases lt_trichotomy v u with lt|rfl|gt
      · simpa [lt,lt.asymm,ne_of_gt lt] using low v hv lt
      · simpa using diag
      · simpa [gt,gt.asymm,ne_of_lt gt] using high v hv gt
    simp only [sum_add_distrib,sum_ite_eq,if_pos hu,← sum_filter] at maj
    linarith only [maj,left,right]
  exact fun (M : Finset ℕ) (N Q : ℕ) (hQ : 0<Q) (hQN : Q ≤ N) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (F : ℕ → ℝ) (d : ℝ) (pos : ∀ q ∈ Ico 1 Q, 0 ≤ F q) (diag : ∀ u ∈ Ico N (2*N), ‖∑ m ∈ M, K m u*conj (K m u)‖ ≤ d) (off : ∀ u ∈ Ico N (2*N), ∀ v ∈ Ico N (2*N), u<v → v<u+Q →
      ‖∑ m ∈ M, K m u*conj (K m v)‖ ≤ F (v-u)) => by
    let grp (u : ℕ) := (u-N)/Q
    let U := Ico N (2*N)
    let C := range (N/Q+1)
    let L := d+2*∑ q ∈ Ico 1 Q, F q
    have groups (u : ℕ) (hu : u ∈ U) : grp u ∈ C := by
      have ⟨_,h⟩ := mem_Ico.mp hu
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show u-N ≤ N by omega)))
    have hrow (u : ℕ) (hu : u ∈ U) :
        ∑ v ∈ U.filter (fun v => grp v=grp u), ‖∑ m ∈ M, K m u*conj (K m v)‖ ≤ L := by
      have close (v : ℕ) (hv : v ∈ U.filter (fun v => grp v=grp u)) : v<u+Q ∧ u<v+Q := by
        obtain ⟨hv,hg⟩ := mem_filter.mp hv
        dsimp only [grp] at hg
        have h := Nat.div_add_mod (v-N) Q
        rw [hg] at h
        have h' := Nat.div_add_mod (u-N) Q
        have ulo := (mem_Ico.mp hu).1
        have vlo := (mem_Ico.mp hv).1
        have ru := Nat.mod_lt (u-N) hQ
        have rv := Nat.mod_lt (v-N) hQ
        omega
      apply lag_sum (U.filter (fun v => grp v=grp u)) u Q (mem_filter.mpr ⟨hu,rfl⟩)
        F (fun v => ‖∑ m ∈ M, K m u*conj (K m v)‖) d pos (diag u hu) close
      · intro v hv h
        rw [kernel_symmetry M K u v]
        exact off v (mem_filter.mp hv).1 u hu h (close v hv).2
      · intro v hv h
        exact off u hu v (mem_filter.mp hv).1 h (close v hv).1
    have disp := dispersion_row_bound M U C grp groups a b K L hrow
    have card : (Q:ℝ)*C.card ≤ 2*(N:ℝ) := by
      dsimp [C]
      rw [card_range]
      exact_mod_cast (show Q*(N / Q+1) ≤ 2*N by
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.mul_div_le N Q
        omega)
    have nonnegd : 0 ≤ d := (norm_nonneg _).trans (diag N (mem_Ico.mpr ⟨le_rfl,by omega⟩))
    have nonnegL : 0 ≤ L := by
      dsimp [L]
      have := sum_nonneg pos
      linarith
    have step := mul_le_mul_of_nonneg_left disp (Nat.cast_nonneg Q)
    have Bpos : 0 ≤ (∑ m ∈ M, ‖a m‖^2)*(∑ u ∈ U, ‖b u‖^2)*L := by positivity
    have bound := mul_le_mul_of_nonneg_right card Bpos
    dsimp only [L,U] at step bound ⊢
    linarith only [step,bound]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem unconditional_reciprocal_estimate :
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  ∀ (M N Q lo hi : ℕ) (Y : ℝ) (hM : 0 < M) (hQ : 0 < Q) (hQN : Q ≤ N) (hY : 0 < Y) (a b : ℕ → ℂ), let A := Y/((N:ℝ)^2*M)
    (Q:ℝ)*‖∑ m ∈ Ico M (2*M), a m*
      (∑ u ∈ Ico N (2*N), b u*reciprocal_entry (2*Real.pi*Y) lo hi m u)‖^2 ≤
      (2*N:ℝ)*(∑ m ∈ Ico M (2*M), ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
      ((M:ℝ)+256*(Real.sqrt A*((Q:ℝ)*Real.sqrt (Q:ℝ))+
        ((M:ℝ)/Real.sqrt A)*(2*Real.sqrt (Q:ℝ)))) := by
  classical
  intro reciprocal_entry
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  have dyadic_phase : ∀ (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M) (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑J : Set ℕ)), ‖∑ m ∈ J, phase Y m‖ ≤ 11*(Real.sqrt (Y/(M:ℝ))+(M:ℝ)/Real.sqrt (Y/(M:ℝ))) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.dyadic_phase
  have short_lag_dispersion : ∀ (M : Finset ℕ) (N Q : ℕ) (hQ : 0<Q) (hQN : Q ≤ N) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (F : ℕ → ℝ) (d : ℝ) (pos : ∀ q ∈ Ico 1 Q, 0 ≤ F q) (diag : ∀ u ∈ Ico N (2*N), ‖∑ m ∈ M, K m u*conj (K m u)‖ ≤ d) (off : ∀ u ∈ Ico N (2*N), ∀ v ∈ Ico N (2*N), u<v → v<u+Q →
        ‖∑ m ∈ M, K m u*conj (K m v)‖ ≤ F (v-u)), (Q:ℝ)*‖∑ m ∈ M, a m*(∑ u ∈ Ico N (2*N), b u*K m u)‖^2 ≤
        (2*N:ℝ)*(∑ m ∈ M, ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
          (d+2*∑ q ∈ Ico 1 Q, F q) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.short_lag_dispersion
  have reciprocal_diag (M : Finset ℕ) (w : ℝ) (lo hi u : ℕ) :
      ‖∑ m ∈ M, reciprocal_entry w lo hi m u*conj (reciprocal_entry w lo hi m u)‖ ≤ M.card := by
    apply (norm_sum_le M _).trans
    calc
      _ ≤ ∑ _m ∈ M, (1:ℝ) := by
        apply sum_le_sum
        intro m _
        by_cases h : lo ≤ m*u ∧ m*u ≤ hi
        · simp only [reciprocal_entry,if_pos h,norm_mul,Complex.norm_conj,Complex.norm_exp,
            Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,
            sub_zero,Real.exp_zero,one_mul,le_refl]
        · simp [reciprocal_entry,h]
      _ = _ := by simp
  have dispersion_row_phase (M : Finset ℕ) (w : ℝ) (lo hi u v : ℕ)
      (hu : 0 < u) (hv : 0 < v) (hM : ∀ m ∈ M, 0 < m) :
      (∑ m ∈ M, reciprocal_entry w lo hi m u*conj (reciprocal_entry w lo hi m v)) =
        ∑ m ∈ M.filter (fun m => (lo ≤ m*u ∧ m*u ≤ hi) ∧ (lo ≤ m*v ∧ m*v ≤ hi)),
          Complex.exp (Complex.I*((w*((v:ℝ)-u)/((u:ℝ)*v)/m:ℝ):ℂ)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    by_cases h1 : lo ≤ m*u ∧ m*u ≤ hi
    · by_cases h2 : lo ≤ m*v ∧ m*v ≤ hi
      · simp only [reciprocal_entry,if_pos h1,if_pos h2,if_pos (And.intro h1 h2)]
        rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
        congr 1
        have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (hM m hm).ne'
        have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
        have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
        have ht : w/((m:ℝ)*u)-w/((m:ℝ)*v)=w*((v:ℝ)-u)/((u:ℝ)*v)/m := by
          field_simp
        rw [← ht,Complex.ofReal_sub]
        ring
      · simp [reciprocal_entry,h1,h2]
    · simp [reciprocal_entry,h1]
  have reciprocal_bilinear (M N Q lo hi : ℕ) (w : ℝ) (hM : 0 < M)
      (hQ : 0 < Q) (hQN : Q ≤ N) (hw : 0 ≤ w) (a b : ℕ → ℂ) (F : ℕ → ℝ)
      (pos : ∀ q ∈ Ico 1 Q, 0 ≤ F q)
      (linear : ∀ q ∈ Ico 1 Q, ∀ t : ℝ,
        w*q/(4*(N:ℝ)^2) ≤ t → t ≤ w*q/(N:ℝ)^2 →
        ∀ J : Finset ℕ, J ⊆ Ico M (2*M) → Set.OrdConnected (↑J : Set ℕ) →
          ‖∑ m ∈ J, Complex.exp (Complex.I*((t/(m:ℝ):ℝ):ℂ))‖ ≤ F q) :
      (Q:ℝ)*‖∑ m ∈ Ico M (2*M), a m*
        (∑ u ∈ Ico N (2*N), b u*reciprocal_entry w lo hi m u)‖^2 ≤
        (2*N:ℝ)*(∑ m ∈ Ico M (2*M), ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
          ((M:ℝ)+2*∑ q ∈ Ico 1 Q, F q) := by
    refine short_lag_dispersion (Ico M (2*M)) N Q hQ hQN a b (fun m u => reciprocal_entry w lo hi m u) F (M:ℝ) pos
      (fun u _ => by simpa only [Nat.card_Ico,show 2*M-M=M by omega] using reciprocal_diag (Ico M (2*M)) w lo hi u) ?_
    · intro u hu v hv uv vu
      obtain ⟨un,u2⟩ := mem_Ico.mp hu
      obtain ⟨vn,v2⟩ := mem_Ico.mp hv
      have pn : 0 < N := hQ.trans_le hQN
      have up := pn.trans_le un
      have vp := pn.trans_le vn
      rw [dispersion_row_phase _ w lo hi u v up vp (fun m hm => hM.trans_le (mem_Ico.mp hm).1)]
      have posN : (0:ℝ) < N := by exact_mod_cast pn
      have posU : (0:ℝ) < u := by exact_mod_cast up
      have posV : (0:ℝ) < v := by exact_mod_cast vp
      have dx : ((v-u:ℕ):ℝ)=(v:ℝ)-u := Nat.cast_sub uv.le
      have dxpos : (0:ℝ) ≤ (v:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast uv.le)
      have ub : (u:ℝ)*v ≤ 4*(N:ℝ)^2 := calc
        _ ≤ (2*(N:ℝ))*(2*(N:ℝ)) := mul_le_mul (by exact_mod_cast u2.le)
          (by exact_mod_cast v2.le) posV.le (by positivity)
        _ = _ := by ring
      have lb : (N:ℝ)^2 ≤ (u:ℝ)*v := by
        rw [pow_two]
        exact mul_le_mul (by exact_mod_cast un) (by exact_mod_cast vn) posN.le posU.le
      apply linear (v-u) (mem_Ico.mpr ⟨by omega,by omega⟩) (w*((v:ℝ)-u)/(u*v))
      · rw [dx]
        exact div_le_div_of_nonneg_left (mul_nonneg hw dxpos) (mul_pos posU posV) ub
      · rw [dx]
        exact div_le_div_of_nonneg_left (mul_nonneg hw dxpos) (by positivity) lb
      · exact filter_subset _ _
      · exact common_row_interval M lo hi u v
  have reciprocal_estimate (M N Q lo hi : ℕ) (Y : ℝ) (hM : 0 < M)
      (hQ : 0 < Q) (hQN : Q ≤ N) (hY : 0 < Y) (a b : ℕ → ℂ)
      (linear : ∀ x : ℝ, 0 < x → ∀ J : Finset ℕ,
        J ⊆ Ico M (2*M) → Set.OrdConnected (↑J : Set ℕ) →
        ‖∑ m ∈ J, Complex.exp (Complex.I*((2*Real.pi*x/(m:ℝ):ℝ):ℂ))‖ ≤
          64*(Real.sqrt (x/(M:ℝ))+(M:ℝ)/Real.sqrt (x/(M:ℝ)))) :
      let A := Y/((N:ℝ)^2*M)
      (Q:ℝ)*‖∑ m ∈ Ico M (2*M), a m*
        (∑ u ∈ Ico N (2*N), b u*reciprocal_entry (2*Real.pi*Y) lo hi m u)‖^2 ≤
        (2*N:ℝ)*(∑ m ∈ Ico M (2*M), ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
        ((M:ℝ)+256*(Real.sqrt A*((Q:ℝ)*Real.sqrt (Q:ℝ))+
          ((M:ℝ)/Real.sqrt A)*(2*Real.sqrt (Q:ℝ)))) := by
    let A := Y/((N:ℝ)^2*M)
    let F (q : ℕ) := 128*(Real.sqrt A*Real.sqrt (q:ℝ)+((M:ℝ)/Real.sqrt A)*(1/Real.sqrt (q:ℝ)))
    have pn : (0:ℝ) < N := by exact_mod_cast hQ.trans_le hQN
    have pm : (0:ℝ) < M := by exact_mod_cast hM
    have pA : 0 < A := by dsimp [A]; positivity
    have pos (q : ℕ) (_ : q ∈ Ico 1 Q) : 0 ≤ F q := by dsimp [F]; positivity
    have linear' (q : ℕ) (hq : q ∈ Ico 1 Q) (t : ℝ)
        (lower : 2*Real.pi*Y*q/(4*(N:ℝ)^2) ≤ t)
        (upper : t ≤ 2*Real.pi*Y*q/(N:ℝ)^2)
        (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (iv : Set.OrdConnected (↑J : Set ℕ)) :
        ‖∑ m ∈ J, Complex.exp (Complex.I*((t/(m:ℝ):ℝ):ℂ))‖ ≤ F q := by
      have pq : (0:ℝ)<q := by exact_mod_cast (mem_Ico.mp hq).1
      have pp := Real.pi_pos
      have pt : 0 < t := lt_of_lt_of_le (by positivity) lower
      have p : 0 < 2*Real.pi := by positivity
      have h := linear (t/(2*Real.pi)) (div_pos pt p) J sub iv
      rw [show 2*Real.pi*(t/(2*Real.pi))=t by field_simp] at h
      apply h.trans
      apply sqrt_band pA pq pm.le
      · dsimp [A]
        apply (le_div_iff₀ pm).mpr
        apply (le_div_iff₀ p).mpr
        calc
          _ = 2*Real.pi*Y*q/(4*(N:ℝ)^2) := by field_simp
          _ ≤ t := lower
      · dsimp [A]
        apply (div_le_iff₀ pm).mpr
        apply (div_le_iff₀ p).mpr
        calc
          _ ≤ 2*Real.pi*Y*q/(N:ℝ)^2 := upper
          _ = _ := by field_simp
    have disp := reciprocal_bilinear M N Q lo hi (2*Real.pi*Y) hM hQ hQN
      (by positivity) a b F pos linear'
    apply disp.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have total := sum_lag_majorant (Real.sqrt A) ((M:ℝ)/Real.sqrt A)
      (Real.sqrt_nonneg A) (by positivity) Q
    change (M:ℝ)+2*(∑ q ∈ Ico 1 Q, F q) ≤ (M:ℝ)+256*_
    change (∑ q ∈ Ico 1 Q, F q) ≤ 128*_ at total
    linarith only [total]
  exact fun (M N Q lo hi : ℕ) (Y : ℝ) (hM : 0 < M) (hQ : 0 < Q) (hQN : Q ≤ N) (hY : 0 < Y) (a b : ℕ → ℂ) => by
    apply reciprocal_estimate M N Q lo hi Y hM hQ hQN hY a b
    intro x hx J sub conn
    have e := dyadic_phase x hx M hM J sub conn
    have non : 0 ≤ Real.sqrt (x/(M:ℝ))+(M:ℝ)/Real.sqrt (x/(M:ℝ)) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (11:ℝ) ≤ 64 by norm_num) non)
    simpa only [phase,mul_comm Complex.I] using e


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem vaughan_coefficients :
  let low (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≤ U then f n else 0, by simp⟩
  let high (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := f - low U f
  ∀ (U n : ℕ), let A := low U moebius
    let B := high U moebius
    let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
    let τ := (n.divisors.card:ℤ)
    |B n| ≤ τ ∧ |(B*Z) n| ≤ τ ∧ |high U (A*A) n| ≤ τ ∧ |Z n| ≤ τ := by
  classical
  intro low high
  have low_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : low U f n = if n ≤ U then f n else 0 := rfl
  have high_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : high U f n = if U < n then f n else 0 := by
    change f n - (if n ≤ U then f n else 0) = _
    split_ifs <;> simp_all <;> omega
  have typeII_norms (U n : ℕ) :
      let A := low U moebius
      let B := high U moebius
      |(A*A) n| ≤ (n.divisors.card:ℤ) ∧ |(B*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n| ≤ (n.divisors.card:ℤ) := by
    have l (i : ℕ) : |low U moebius i| ≤ 1 := by
      rw [low_apply]
      split_ifs <;> simp [abs_moebius_le_one]
    have b (i : ℕ) : |high U moebius i| ≤ 1 := by
      rw [high_apply]
      split_ifs <;> simp [abs_moebius_le_one]
    have z (i : ℕ) : |(ArithmeticFunction.zeta : ArithmeticFunction ℤ) i| ≤ 1 := by
      change |((ArithmeticFunction.zeta i:ℕ):ℤ)| ≤ 1
      rw [zeta_apply]
      split_ifs <;> norm_num
    exact ⟨coefficient_norm _ _ l l n, coefficient_norm _ _ b z n⟩
  exact fun (U n : ℕ) => by
    obtain ⟨aa,bz⟩ := typeII_norms U n
    have c : |high U (low U moebius*low U moebius) n| ≤ (n.divisors.card:ℤ) := by
      rw [high_apply]
      split_ifs
      · exact aa
      · simp
    refine ⟨?_,bz,c,?_⟩
    · rw [high_apply]
      split_ifs with s
      · have one := Nat.one_mem_divisors.mpr (show n≠0 by omega)
        exact abs_moebius_le_one.trans (by exact_mod_cast Finset.card_pos.mpr ⟨1,one⟩)
      · simp
    · by_cases s : n=0
      · simp [s]
      · have one := Nat.one_mem_divisors.mpr s
        change |((ArithmeticFunction.zeta n:ℕ):ℤ)| ≤ _
        rw [zeta_apply_ne s]
        simpa using (show (1:ℤ) ≤ n.divisors.card by exact_mod_cast Finset.card_pos.mpr ⟨1,one⟩)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem uniform_dyadic_box :
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  ∀ {j u v : ℕ} (hj : 120 ≤ j) (order : v ≤ u) (lower : 49*j ≤ 50*(u+v+2)) (upper : 10*(u+v) ≤ 11*j+22) (wide : 3*j/14 ≤ v) (lo hi : ℕ) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card), let M := 2^u
    let N := 2^v
    ‖∑ m ∈ Ico M (2*M), a m*
      (∑ k ∈ Ico N (2*N), b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)‖ ≤
      80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5) := by
  classical
  intro reciprocal_entry
  have unconditional_reciprocal_estimate : ∀ (M N Q lo hi : ℕ) (Y : ℝ) (hM : 0 < M) (hQ : 0 < Q) (hQN : Q ≤ N) (hY : 0 < Y) (a b : ℕ → ℂ), let A := Y/((N:ℝ)^2*M)
      (Q:ℝ)*‖∑ m ∈ Ico M (2*M), a m*
        (∑ u ∈ Ico N (2*N), b u*reciprocal_entry (2*Real.pi*Y) lo hi m u)‖^2 ≤
        (2*N:ℝ)*(∑ m ∈ Ico M (2*M), ‖a m‖^2)*(∑ u ∈ Ico N (2*N), ‖b u‖^2)*
        ((M:ℝ)+256*(Real.sqrt A*((Q:ℝ)*Real.sqrt (Q:ℝ))+
          ((M:ℝ)/Real.sqrt A)*(2*Real.sqrt (Q:ℝ)))) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.unconditional_reciprocal_estimate
  have product_sum (M N Q lo hi : ℕ) (Y : ℝ) (hm : 0 < M)
      (hq : 0 < Q) (hqn : Q ≤ N) (hy : 0 < Y) (a b : ℕ → ℂ)
      (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card) :
      let A := Y/((N:ℝ)^2*M)
      (Q:ℝ)*‖∑ m ∈ Ico M (2*M), a m*
        (∑ u ∈ Ico N (2*N), b u*reciprocal_entry (2*Real.pi*Y) lo hi m u)‖^2 ≤
        (2*N:ℝ)*((2*M:ℝ)*(1+Real.log (2*M:ℝ))^3)*((2*N:ℝ)*(1+Real.log (2*N:ℝ))^3)*
        ((M:ℝ)+256*(Real.sqrt A*((Q:ℝ)*Real.sqrt (Q:ℝ))+
          ((M:ℝ)/Real.sqrt A)*(2*Real.sqrt (Q:ℝ)))) := by
    apply (unconditional_reciprocal_estimate M N Q lo hi Y hm hq hqn hy a b).trans
    have ba := dyadic_norm hm a ha
    have bb := dyadic_norm (hq.trans_le hqn) b hb
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ba (by positivity)) bb (by positivity)
      ((by positivity : 0 ≤ (2*N:ℝ)*(∑ m ∈ Ico M (2*M), ‖a m‖^2)).trans
        (mul_le_mul_of_nonneg_left ba (by positivity)))
  have saved_product_sum (M N Q lo hi : ℕ) (Y D : ℝ) (hm : 0 < M)
      (hq : 0 < Q) (hqn : Q ≤ N) (hy : 0 < Y) (hd : 0 ≤ D)
      (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card)
      (diagonal : D^2 ≤ Q) (upper : (Y/((N:ℝ)^2*M))*Q*D^4 ≤ (M:ℝ)^2)
      (lower : D^4 ≤ (Y/((N:ℝ)^2*M))*Q) :
      let L := 1+Real.log ((2*max M N:ℕ):ℝ)
      D*‖∑ m ∈ Ico M (2*M), a m*
        (∑ u ∈ Ico N (2*N), b u*reciprocal_entry (2*Real.pi*Y) lo hi m u)‖ ≤
        80*L^3*M*N := by
    let L := 1+Real.log ((2*max M N:ℕ):ℝ)
    let B := 2*L^3
    have hN : 0 < N := hq.trans_le hqn
    have gain (v : ℕ) (hv : 0 < v) (h : v ≤ max M N) :
        (2*v:ℝ)*(1+Real.log (2*v:ℝ))^3 ≤ B*v := by
      have hlog : Real.log (2*v:ℝ) ≤ Real.log ((2*max M N:ℕ):ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 h)
      have hk : (1:ℝ) ≤ 2*v := by exact_mod_cast (show 1 ≤ 2*v by omega)
      have t := pow_le_pow_left₀ (by linarith [Real.log_nonneg hk] : 0 ≤ 1+Real.log (2*v:ℝ)) (add_le_add_right hlog 1) 3
      dsimp [B,L]
      nlinarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(v:ℝ) by positivity)]
    have u := product_sum M N Q lo hi Y hm hq hqn hy a b ha hb
    let A := Y/((N:ℝ)^2*M)
    have ap : 0 < A := by dsimp [A]; positivity
    have lp : 0 ≤ L := by
      have m : 1 ≤ 2*max M N := by have := le_max_left M N; omega
      exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast m))
    have bp : 0 ≤ B := by dsimp [B]; positivity
    have bn (r : ℕ) (hr : 0 < r) : 0 ≤ (2*r:ℝ)*(1+Real.log (2*r:ℝ))^3 := by
      have k := Real.log_nonneg (show (1:ℝ) ≤ 2*r by exact_mod_cast (show 1≤2*r by omega))
      positivity
    have g1 := gain M hm (le_max_left ..)
    have g2 := gain N hN (le_max_right ..)
    have comb := mul_le_mul (mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2*(N:ℝ) by positivity))
      g2 (bn N hN) (show 0 ≤ 2*(N:ℝ)*(B*M) by positivity)
    have v := saving_algebra (Q:ℝ) M N A B D _ (by positivity) (by positivity) (by positivity)
      ap bp hd (norm_nonneg _) diagonal upper lower (u.trans (mul_le_mul_of_nonneg_right comb (by positivity)))
    dsimp only
    calc
      _ ≤ 40*B*M*N := v
      _ = _ := by dsimp [B,L]; ring
  exact fun {j u v : ℕ} (hj : 120 ≤ j) (order : v ≤ u) (lower : 49*j ≤ 50*(u+v+2)) (upper : 10*(u+v) ≤ 11*j+22) (wide : 3*j/14 ≤ v) (lo hi : ℕ) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card) => by
    let q := 3*j/14
    let e := (139*j+139)/140+5
    let d := u+v-e
    let y0 := 2*j-1
    let y1 := 2*j+4+(3*(j+1)+27)/28
    let M : ℕ := 2^u
    let N : ℕ := 2^v
    let Q : ℕ := 2^q
    let D := (2:ℝ)^d
    let L := 1+Real.log ((2*max M N:ℕ):ℝ)
    obtain ⟨diag,up,down,fin⟩ := binary_savings hj order lower upper
    change 2*d ≤ q at diag
    change y1+q+4*d ≤ 3*u+2*v at up
    change u+2*v+4*d ≤ y0+q at down
    change u+v ≤ e+d at fin
    have hm : (M:ℝ) = (2:ℝ)^u := by simp [M]
    have hn : (N:ℝ) = (2:ℝ)^v := by simp [N]
    have hq : (Q:ℝ) = (2:ℝ)^q := by simp [Q]
    have posM : 0<M := by dsimp [M]; positivity
    have posN : 0<N := by dsimp [N]; positivity
    have posQ : 0<Q := by dsimp [Q]; positivity
    have posY := (show 0 < (2:ℝ)^(2*j-1) by positivity).trans_le lowY
    have denom : 0 < (N:ℝ)^2*M := by positivity
    have powle {r t : ℕ} (h : r ≤ t) : (2:ℝ)^r ≤ (2:ℝ)^t := pow_le_pow_right₀ (by norm_num) h
    have diag' : D^2 ≤ Q := by
      rw [hq]; dsimp [D]; rw [←pow_mul]
      exact powle (by omega)
    have up' : (Y/((N:ℝ)^2*M))*Q*D^4 ≤ (M:ℝ)^2 := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ denom]
      have h := mul_le_mul_of_nonneg_right upY (show 0 ≤ (Q:ℝ)*D^4 by positivity)
      calc
        _ ≤ (2:ℝ)^y1*(Q:ℝ)*D^4 := by dsimp only [y1]; linarith only [h]
        _ = (2:ℝ)^(y1+q+4*d) := by rw [hq,Nat.mul_comm 4 d]; dsimp [D]; simp only [pow_add,pow_mul]
        _ ≤ (2:ℝ)^(3*u+2*v) := powle up
        _ = _ := by rw [hm,hn,Nat.mul_comm 3 u,Nat.mul_comm 2 v]; simp only [pow_add,pow_mul]; ring
    have down' : D^4 ≤ (Y/((N:ℝ)^2*M))*Q := by
      rw [div_mul_eq_mul_div,le_div_iff₀ denom]
      calc
        _ = (2:ℝ)^(u+2*v+4*d) := by rw [hm,hn,Nat.mul_comm 4 d,Nat.mul_comm 2 v]; dsimp [D]; simp only [pow_add,pow_mul]; ring
        _ ≤ (2:ℝ)^(y0+q) := powle down
        _ = (2:ℝ)^y0*Q := by rw [hq,pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right lowY (by positivity)
    have leg := saved_product_sum M N Q lo hi Y D posM posQ (Nat.pow_le_pow_right (by decide) wide)
      posY (by dsimp [D]; positivity) a b ha hb diag' up' down'
    have maxeq : max M N = M := max_eq_left (Nat.pow_le_pow_right (by decide) order)
    have logL : L ≤ 1+(j:ℝ) := by
      dsimp only [L]
      rw [maxeq,Nat.cast_mul,Nat.cast_ofNat,hm,←pow_succ',Real.log_pow]
      push_cast
      have q := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9]) (show 0 ≤ (u:ℝ)+1 by positivity)
      have uv : 7*(u+1) ≤ 10*j := by omega
      have w : 7*((u:ℝ)+1) ≤ 10*(j:ℝ) := by exact_mod_cast uv
      linarith only [q,w]
    have Lpos : 0 ≤ L := by
      dsimp [L]
      have pp : 1 ≤ 2*max M N := by have := le_max_left M N; omega
      exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast pp))
    have prod : (M:ℝ)*N ≤ (2:ℝ)^e*D := by rw [hm,hn]; dsimp [D]; rw [←pow_add,←pow_add]; exact powle fin
    have hL := pow_le_pow_left₀ Lpos logL 3
    apply le_of_mul_le_mul_left (a := D) _ (by dsimp [D]; positivity)
    change D*_ ≤ D*(80*(1+(j:ℝ))^3*(2:ℝ)^e)
    change D*_ ≤ 80*L^3*M*N at leg
    have x := mul_le_mul_of_nonneg_left prod (show 0 ≤ 80*L^3 by positivity)
    have y := mul_le_mul_of_nonneg_right hL (show 0 ≤ 80*(2:ℝ)^e*D by positivity)
    linarith only [leg,x,y]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem bound_layer :
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  let term (a b : ℕ → ℂ) (Y : ℝ) (lo hi m k : ℕ) :=
    a m*(b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)
  ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (lo hi : ℕ) (cutlo : 2^r ≤ lo) (cuthi : hi ≤ 2*2^r) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card) (balanced : ∀ m k, term a b Y lo hi m k ≠ 0 → 2^r ≤ m^3 ∧ 2^r ≤ k^3), ‖∑ m ∈ Ico 1 (2^(r+1)), ∑ k ∈ Ico 1 (2^(r+1)), term a b Y lo hi m k‖ ≤
      ((r+1:ℕ):ℝ)^2*(80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5)) := by
  classical
  intro reciprocal_entry term
  have uniform_dyadic_box : ∀ {j u v : ℕ} (hj : 120 ≤ j) (order : v ≤ u) (lower : 49*j ≤ 50*(u+v+2)) (upper : 10*(u+v) ≤ 11*j+22) (wide : 3*j/14 ≤ v) (lo hi : ℕ) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card), let M := 2^u
      let N := 2^v
      ‖∑ m ∈ Ico M (2*M), a m*
        (∑ k ∈ Ico N (2*N), b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)‖ ≤
        80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.uniform_dyadic_box
  let box (F : ℕ → ℕ → ℂ) (u v : ℕ) : ℂ :=
    ∑ m ∈ Ico (2^u) (2*2^u), ∑ k ∈ Ico (2^v) (2*2^v), F m k
  have split_rect (F : ℕ → ℕ → ℂ) (L : ℕ) :
      (∑ m ∈ Ico 1 (2^L), ∑ k ∈ Ico 1 (2^L), F m k) =
        ∑ u ∈ range L, ∑ v ∈ range L, box F u v := by
    rw [split]
    apply sum_congr rfl
    intro u _
    simp_rw [split (F _)]
    exact sum_comm
  have bound_rect (F : ℕ → ℕ → ℂ) (L : ℕ) (B : ℝ)
      (h : ∀ u ∈ range L, ∀ v ∈ range L, ‖box F u v‖ ≤ B) :
      ‖∑ m ∈ Ico 1 (2^L), ∑ k ∈ Ico 1 (2^L), F m k‖ ≤ (L:ℝ)^2*B := by
    rw [split_rect]
    apply (norm_sum_le _ _).trans
    have r (u : ℕ) (hu : u ∈ range L) : ‖∑ v ∈ range L, box F u v‖ ≤ (L:ℝ)*B := by
      apply (norm_sum_le _ _).trans
      simpa using sum_le_sum (h u hu)
    have all := sum_le_sum r
    simpa [pow_two,mul_assoc] using all
  have nonzero_box (F : ℕ → ℕ → ℂ) {u v : ℕ} (h : box F u v ≠ 0) :
      ∃ m ∈ Ico (2^u) (2*2^u), ∃ k ∈ Ico (2^v) (2*2^v), F m k ≠ 0 := by
    by_contra! neg
    exact h (sum_eq_zero fun m hm => sum_eq_zero fun k hk => neg m hm k hk)
  have term_swap (a b : ℕ → ℂ) (Y : ℝ) (lo hi m k : ℕ) :
      term a b Y lo hi m k = term b a Y lo hi k m := by
    simp only [term,reciprocal_entry,Nat.mul_comm k m,mul_comm (k:ℝ) (m:ℝ)]
    ring
  exact fun {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (lo hi : ℕ) (cutlo : 2^r ≤ lo) (cuthi : hi ≤ 2*2^r) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card) (balanced : ∀ m k, term a b Y lo hi m k ≠ 0 → 2^r ≤ m^3 ∧ 2^r ≤ k^3) => by
    apply bound_rect
    intro u _ v _
    by_cases zero : box (term a b Y lo hi) u v = 0
    · rw [zero,norm_zero]; positivity
    obtain ⟨m,hm,k,hk,nz⟩ := nonzero_box _ zero
    have bound : lo ≤ m*k ∧ m*k ≤ hi := by
      by_contra neg
      exact nz (by simp [term,reciprocal_entry,neg])
    have sz := balanced m k nz
    have repr (c d : ℕ → ℂ) (i z : ℕ) :
        box (term c d Y lo hi) i z =
        ∑ m ∈ Ico (2^i) (2*2^i), c m*(∑ k ∈ Ico (2^z) (2*2^z), d k*reciprocal_entry (2*Real.pi*Y) lo hi m k) := by
      simp only [box,term,mul_sum]
    rcases le_total v u with order|order
    · obtain ⟨p,q,w⟩ := geom hj small large hm hk (cutlo.trans bound.1) (bound.2.trans cuthi) sz.2
      rw [repr]
      exact uniform_dyadic_box hj order p q w lo hi Y lowY upY a b ha hb
    · have lo' : 2^r ≤ k*m := by simpa [Nat.mul_comm] using cutlo.trans bound.1
      have hi' : k*m ≤ 2*2^r := by simpa [Nat.mul_comm] using bound.2.trans cuthi
      obtain ⟨p,q,w⟩ := geom hj small large hk hm lo' hi' sz.1
      have symm : box (term a b Y lo hi) u v = box (term b a Y lo hi) v u := by
        dsimp only [box]
        simp_rw [term_swap a b]
        exact sum_comm
      rw [symm,repr]
      exact uniform_dyadic_box hj order p q w lo hi Y lowY upY b a hb ha


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem dyadic_rows :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) (Y : ℝ) (lower : (2:ℝ)^(2*j-1) ≤ Y) (upper : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ m.divisors.card) (J : ℕ → Finset ℕ) (support : ∀ m ∈ Ioc 0 U, ∀ k ∈ J m, (2:ℝ)^r ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*(2:ℝ)^r) (conn : ∀ m ∈ Ioc 0 U, Set.OrdConnected (↑(J m) : Set ℕ)), ‖∑ m ∈ Ioc 0 U, c m*(∑ k ∈ J m, phase (Y/m) k)‖ ≤
      88*(1+(j:ℝ))^2*(2:ℝ)^((139*j+139)/140+5) := by
  classical
  intro phase
  have dyadic_phase : ∀ (Y : ℝ) (hY : 0 < Y) (M : ℕ) (hM : 0 < M) (J : Finset ℕ) (sub : J ⊆ Ico M (2*M)) (conn : Set.OrdConnected (↑J : Set ℕ)), ‖∑ m ∈ J, phase Y m‖ ≤ 11*(Real.sqrt (Y/(M:ℝ))+(M:ℝ)/Real.sqrt (Y/(M:ℝ))) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.dyadic_phase
  have single_phase_row (A W : ℝ) (ha : 0<A) (hw : 1≤W) (J : Finset ℕ)
      (support : ∀ m ∈ J, W ≤ m ∧ (m:ℝ) < 2*W) (conn : Set.OrdConnected (↑J : Set ℕ)) :
      ‖∑ m ∈ J, phase A m‖ ≤ 44*(Real.sqrt (A/W)+W/Real.sqrt (A/W)) := by
    let M := ⌈W⌉₊
    have wp : 0<W := by linarith
    have mp : 0<M := Nat.ceil_pos.mpr wp
    have mp' : 0 < (M:ℝ) := by exact_mod_cast mp
    have lb : W ≤ (M:ℝ) := Nat.le_ceil _
    have ub : (M:ℝ) ≤ 2*W := by linarith [Nat.ceil_lt_add_one (R:=ℝ) wp.le]
    have sub : J ⊆ Ico M (2*M) := by
      intro m hm
      obtain ⟨lo,hi⟩ := support m hm
      exact mem_Ico.mpr ⟨(Nat.ceil_le).mpr lo,by exact_mod_cast (show (m:ℝ) < 2*(M:ℝ) by linarith)⟩
    have t := dyadic_phase A ha M mp J sub conn
    let V := Real.sqrt (A/W)
    let S := Real.sqrt (A/M)
    have vp : 0<V := Real.sqrt_pos.mpr (div_pos ha wp)
    have sp : 0<S := Real.sqrt_pos.mpr (div_pos ha mp')
    have sv : S ≤ V := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ha.le wp lb)
    have bv : V ≤ 2*S := by
      have x : (A/W) ≤ 2*(A/(M:ℝ)) := by
        apply (div_le_iff₀ wp).mpr
        apply le_of_mul_le_mul_right (a := (M:ℝ)) _ mp'
        calc
          _ ≤ A*(2*W) := mul_le_mul_of_nonneg_left ub ha.le
          _ = _ := by field_simp
      have vv : V^2 = A/W := Real.sq_sqrt (by positivity)
      have ss : S^2 = A/(M:ℝ) := Real.sq_sqrt (by positivity)
      nlinarith only [x,vv,ss,sp,vp]
    have rat : (M:ℝ)/S ≤ 4*(W/V) := by
      rw [←mul_div_assoc,div_le_div_iff₀ sp vp]
      calc
        _ ≤ (2*W)*(2*S) := mul_le_mul ub bv vp.le (by positivity)
        _ = _ := by ring
    change ‖∑ m ∈ J, phase A m‖ ≤ 44*(V+W/V)
    change _ ≤ 11*(S+(M:ℝ)/S) at t
    linarith only [t,sv,rat,sp,div_pos wp vp]
  let invWeight : ArithmeticFunction ℝ :=
    ⟨fun n => (n:ℝ)⁻¹,by simp⟩
  have inv_convolution (n : ℕ) :
      (invWeight*invWeight) n = (n.divisors.card:ℝ)*(n:ℝ)⁻¹ := by
    rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => invWeight x*invWeight y)]
    change (∑ d ∈ n.divisors, (d:ℝ)⁻¹*(((n/d:ℕ):ℝ))⁻¹) = _
    have row (d : ℕ) (hd : d ∈ n.divisors) :
        (d:ℝ)⁻¹*(((n/d:ℕ):ℝ))⁻¹ = (n:ℝ)⁻¹ := by
      rw [←mul_inv]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
  have divisor_harmonic (U : ℕ) :
      (∑ m ∈ Ioc 0 U, (m.divisors.card:ℝ)*(m:ℝ)⁻¹) ≤ (1+Real.log U)^2 := by
    let H := ∑ m ∈ Ioc 0 U, (m:ℝ)⁻¹
    have hn : 0 ≤ H := by dsimp [H]; positivity
    have h (k : ℕ) (hk : k ≤ U) : (∑ m ∈ Ioc 0 k, invWeight m) ≤ H :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hk) (fun m _ _ => by change 0 ≤ (m:ℝ)⁻¹; positivity)
    have b := harmonic_le_one_add_log U
    rw [harmonic_eq_sum_Icc] at b
    push_cast at b
    have eq : Ioc 0 U = Icc 1 U := by ext; simp; omega
    have hb : H ≤ 1+Real.log U := by simpa [H,eq] using b
    simp_rw [←inv_convolution]
    rw [sum_Ioc_mul_eq_sum_sum]
    calc
      _ ≤ ∑ m ∈ Ioc 0 U, invWeight m*H := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (h (U/m) (Nat.div_le_self ..)) (by change 0 ≤ (m:ℝ)⁻¹; positivity)
      _ = H^2 := by rw [←sum_mul,pow_two]; rfl
      _ ≤ _ := pow_le_pow_left₀ hn hb 2
  have sum_rows (U : ℕ) (Y R : ℝ) (hy : 0 < Y) (hr : 0 < R) (hU : (U:ℝ) ≤ R)
      (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ m.divisors.card) (J : ℕ → Finset ℕ)
      (support : ∀ m ∈ Ioc 0 U, ∀ k ∈ J m, R ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*R)
      (conn : ∀ m ∈ Ioc 0 U, Set.OrdConnected (↑(J m) : Set ℕ)) :
      let L := 1+Real.log U
      let T := Real.sqrt (Y/R)
      ‖∑ m ∈ Ioc 0 U, c m*(∑ k ∈ J m, phase (Y/m) k)‖ ≤
        44*((U:ℝ)*L*T+L^2*(R/T)) := by
    let L := 1+Real.log U
    let T := Real.sqrt (Y/R)
    have tp : 0<T := Real.sqrt_pos.mpr (div_pos hy hr)
    let F := fun m : ℕ => c m*(∑ k ∈ J m, phase (Y/m) k)
    have row (m : ℕ) (hm : m ∈ Ioc 0 U) : ‖F m‖ ≤
        44*((m.divisors.card:ℝ)*T+((m.divisors.card:ℝ)*(m:ℝ)⁻¹)*(R/T)) := by
      have mp : (0:ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
      have mr : (m:ℝ) ≤ R := (show (m:ℝ) ≤ U by exact_mod_cast (mem_Ioc.mp hm).2).trans hU
      have sr (k : ℕ) (hk : k ∈ J m) : R/m ≤ (k:ℝ) ∧ (k:ℝ) < 2*(R/m) := by
        obtain ⟨l,r⟩ := support m hm k hk
        constructor
        · exact (div_le_iff₀ mp).mpr (by linarith only [l])
        · rw [←mul_div_assoc,lt_div_iff₀ mp]
          linarith only [r]
      have r := single_phase_row (Y/m) (R/m) (div_pos hy mp) ((one_le_div mp).mpr mr) (J m) sr (conn m hm)
      have simpl : (Y/m)/(R/m)=Y/R := by field_simp
      rw [simpl] at r
      change ‖∑ k ∈ J m, phase (Y/m) k‖ ≤ 44*(T+(R/m)/T) at r
      dsimp only [F]
      rw [norm_mul]
      exact (mul_le_mul (hc m) r (norm_nonneg _) (by positivity)).trans_eq (by rw [div_eq_mul_inv R]; ring)
    have total := sum_le_sum row
    simp only [←mul_sum,sum_add_distrib,←sum_mul] at total
    have c1 := divisor_first_moment U
    push_cast at c1
    have c2 := divisor_harmonic U
    have a := mul_le_mul_of_nonneg_right c1 tp.le
    have b := mul_le_mul_of_nonneg_right c2 (div_nonneg hr.le tp.le)
    change ‖∑ m ∈ Ioc 0 U, F m‖ ≤ 44*((U:ℝ)*L*T+L^2*(R/T))
    apply (norm_sum_le _ _).trans
    apply total.trans
    change 44*((∑ m ∈ Ioc 0 U, (m.divisors.card:ℝ))*T+
      (∑ m ∈ Ioc 0 U, (m.divisors.card:ℝ)*(m:ℝ)⁻¹)*(R/T)) ≤ _
    dsimp only [L]
    linarith only [a,b]
  exact fun {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) (Y : ℝ) (lower : (2:ℝ)^(2*j-1) ≤ Y) (upper : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ m.divisors.card) (J : ℕ → Finset ℕ) (support : ∀ m ∈ Ioc 0 U, ∀ k ∈ J m, (2:ℝ)^r ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*(2:ℝ)^r) (conn : ∀ m ∈ Ioc 0 U, Set.OrdConnected (↑(J m) : Set ℕ)) => by
    let f := (3*(j+1)+27)/28
    let p := (r+2)/3
    let v := (2*j+4+f+1-r)/2
    let w := (2*j-1-r)/2
    let e := (139*j+139)/140+5
    let T := Real.sqrt (Y/(2:ℝ)^r)
    let L := 1+Real.log U
    have yp := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^(2*j-1)) lower
    have tp : 0 < T := Real.sqrt_pos.mpr (by positivity)
    have sq : T^2 = Y/(2:ℝ)^r := Real.sq_sqrt (by positivity)
    obtain ⟨_,sv,sw,cp,pj,g1,g2⟩ := typeI_scale hj small large
    have powle {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ (2:ℝ)^b := pow_le_pow_right₀ (by norm_num) h
    have uv : U ≤ 2^p := by
      by_contra! no
      have x := Nat.pow_lt_pow_left no (by decide : 3≠0)
      rw [←pow_mul] at x
      exact (not_lt_of_ge (cube.trans (Nat.pow_le_pow_right (by decide : 0<2) (by change r ≤ p*3; omega)))) x
    have rp : (U:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast (Nat.le_self_pow (by decide : 3≠0) U).trans cube
    have bound := sum_rows U Y ((2:ℝ)^r) yp (by positivity) rp c hc J support conn
    have tl : (2:ℝ)^w ≤ T := by
      have h : ((2:ℝ)^w)^2 ≤ T^2 := by
        rw [sq,le_div_iff₀ (by positivity : 0 < (2:ℝ)^r),←pow_mul,←pow_add]
        exact (powle (show w*2+r ≤ 2*j-1 by change 2*w+r ≤ 2*j-1 at sw; omega)).trans lower
      nlinarith only [h,tp,show 0 < (2:ℝ)^w by positivity]
    have th : T ≤ (2:ℝ)^v := by
      have h : T^2 ≤ ((2:ℝ)^v)^2 := by
        rw [sq,div_le_iff₀ (by positivity : 0 < (2:ℝ)^r),←pow_mul,←pow_add]
        exact upper.trans (powle (show 2*j+4+f ≤ v*2+r by change 2*j+4+f ≤ 2*v+r at sv; omega))
      nlinarith only [h,tp,show 0 < (2:ℝ)^v by positivity]
    have first : (U:ℝ)*T ≤ (2:ℝ)^e := by
      have t := mul_le_mul (show (U:ℝ) ≤ (2:ℝ)^p by exact_mod_cast uv) th tp.le (by positivity)
      rw [←pow_add] at t
      exact t.trans (powle g1)
    have second : (2:ℝ)^r/T ≤ (2:ℝ)^e := by
      apply (div_le_iff₀ tp).mpr
      have h := powle g2
      change (2:ℝ)^r ≤ (2:ℝ)^(e+w) at h
      rw [pow_add] at h
      exact h.trans (mul_le_mul_of_nonneg_left tl (by positivity))
    have lp : 0 ≤ L := by
      dsimp [L]
      have := Real.log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu)
      linarith
    have ll : L ≤ 1+(j:ℝ) := by
      have k := Real.log_le_log (show (0:ℝ) < U by exact_mod_cast hu) (show (U:ℝ) ≤ (2:ℝ)^p by exact_mod_cast uv)
      rw [Real.log_pow] at k
      dsimp [L]
      have b := mul_le_of_le_one_right (show (0:ℝ) ≤ p by positivity) (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      have a : (p:ℝ) ≤ j := by exact_mod_cast pj
      linarith
    have a := mul_le_mul first ll lp (by positivity : 0 ≤ (2:ℝ)^e)
    have b := mul_le_mul (pow_le_pow_left₀ lp ll 2) second (by positivity : 0 ≤ (2:ℝ)^r/T) (by positivity : 0 ≤ (1+(j:ℝ))^2)
    change _ ≤ 44*((U:ℝ)*L*T+L^2*((2:ℝ)^r/T)) at bound
    change _ ≤ 88*(1+(j:ℝ))^2*(2:ℝ)^e
    have g := mul_le_mul_of_nonneg_right (show 1+(j:ℝ) ≤ (1+(j:ℝ))^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]) (show 0≤(2:ℝ)^e by positivity)
    linarith only [bound,a,b,g]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem mul_transform :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  let term (a b : ℕ → ℂ) (Y : ℝ) (lo hi m k : ℕ) :=
    a m*(b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)
  let transform (f : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :=
    ∑ d ∈ Icc lo hi, (f d:ℂ)*phase Y d
  ∀ (f g : ArithmeticFunction ℤ) (Y : ℝ) {lo hi X : ℕ} (hl : 0 < lo) (hh : hi < X), transform (f*g) Y lo hi =
    ∑ m ∈ Ico 1 X, ∑ k ∈ Ico 1 X, term (fun m => (f m:ℂ)) (fun k => (g k:ℂ)) Y lo hi m k := by
  classical
  intro phase reciprocal_entry term transform
  exact fun (f g : ArithmeticFunction ℤ) (Y : ℝ) {lo hi X : ℕ} (hl : 0 < lo) (hh : hi < X) => by
    classical
    let P := Ico 1 X ×ˢ Ico 1 X
    let w := fun z : ℕ × ℕ => (f z.1:ℂ)*(g z.2:ℂ)*phase Y (z.1*z.2)
    have same : Ico 1 X = Ioc 0 (X-1) := by ext i; simp; omega
    have row (d : ℕ) (hd : d ∈ Icc lo hi) :
        ((f*g) d:ℂ)*phase Y d = ∑ z ∈ P, if z.1*z.2=d then w z else 0 := by
      obtain ⟨lb,ub⟩ := mem_Icc.mp hd
      rw [mul_apply,Int.cast_sum,sum_mul]
      simp_rw [Int.cast_mul]
      rw [←sum_filter]
      have ds : d.divisorsAntidiagonal = P.filter (fun z => z.1*z.2=d) := by
        dsimp [P]; rw [same]
        exact Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) (by omega)
      rw [ds]
      refine sum_congr rfl fun z hz => ?_
      dsimp only [w]
      rw [(mem_filter.mp hz).2]
    dsimp only [transform]
    rw [sum_congr rfl row,sum_comm]
    have inner (z : ℕ × ℕ) : (∑ d ∈ Icc lo hi, if z.1*z.2=d then w z else 0) =
        term (fun m => (f m:ℂ)) (fun k => (g k:ℂ)) Y lo hi z.1 z.2 := by
      simp only [sum_ite_eq,mem_Icc,term,reciprocal_entry,phase,w,Nat.cast_mul]
      split_ifs <;> try simp only [mul_zero]
      rw [mul_assoc,mul_comm _ Complex.I]
    rw [sum_congr rfl fun z _ => inner z]
    exact sum_product _ _ _


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem typeI_transform :
  let low (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≤ U then f n else 0, by simp⟩
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  let transform (f : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :=
    ∑ d ∈ Icc lo hi, (f d:ℂ)*phase Y d
  ∀ {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) {lo hi : ℕ} (cutlo : 2^r ≤ lo) (cuthi : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)), ‖transform (low U f*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) Y lo hi‖ ≤
      88*(1+(j:ℝ))^2*(2:ℝ)^((139*j+139)/140+5) := by
  classical
  intro low phase transform
  have low_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : low U f n = if n ≤ U then f n else 0 := rfl
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  let term (a b : ℕ → ℂ) (Y : ℝ) (lo hi m k : ℕ) :=
    a m*(b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)
  have dyadic_rows : ∀ {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) (Y : ℝ) (lower : (2:ℝ)^(2*j-1) ≤ Y) (upper : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ m.divisors.card) (J : ℕ → Finset ℕ) (support : ∀ m ∈ Ioc 0 U, ∀ k ∈ J m, (2:ℝ)^r ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*(2:ℝ)^r) (conn : ∀ m ∈ Ioc 0 U, Set.OrdConnected (↑(J m) : Set ℕ)), ‖∑ m ∈ Ioc 0 U, c m*(∑ k ∈ J m, phase (Y/m) k)‖ ≤
        88*(1+(j:ℝ))^2*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.dyadic_rows
  have mul_transform : ∀ (f g : ArithmeticFunction ℤ) (Y : ℝ) {lo hi X : ℕ} (hl : 0 < lo) (hh : hi < X), transform (f*g) Y lo hi =
      ∑ m ∈ Ico 1 X, ∑ k ∈ Ico 1 X, term (fun m => (f m:ℂ)) (fun k => (g k:ℂ)) Y lo hi m k := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.mul_transform
  exact fun {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) {lo hi : ℕ} (cutlo : 2^r ≤ lo) (cuthi : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)) => by
    classical
    let X := 2^(r+1)
    let J := fun m : ℕ => (Ico 1 X).filter (fun k => lo ≤ m*k ∧ m*k ≤ hi)
    let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
    have pos : 0 < lo := (show 0 < 2^r by positivity).trans_le cutlo
    have ux : U < X := by
      have h := (Nat.le_self_pow (by decide : 3≠0) U).trans cube
      dsimp [X]; rw [pow_succ]; omega
    have inc : Ioc 0 U ⊆ Ico 1 X := by intro m hm; have h := mem_Ioc.mp hm; exact mem_Ico.mpr ⟨h.1,h.2.trans_lt ux⟩
    have row (m : ℕ) : (∑ k ∈ Ico 1 X,
        term (fun q => (low U f q:ℂ)) (fun k => (Z k:ℂ)) Y lo hi m k) =
        ((low U f m:ℤ):ℂ)*∑ k ∈ J m, phase (Y/m) k := by
      dsimp only [J]
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro k hk
      have kp := (mem_Ico.mp hk).1
      have one : Z k = 1 := by change ((ArithmeticFunction.zeta k:ℕ):ℤ)=1; rw [zeta_apply_ne (by omega)]; rfl
      simp only [term,reciprocal_entry,one,Int.cast_one,one_mul,phase]
      split_ifs
      · congr 1
        rw [mul_comm _ Complex.I]
        congr 3
        push_cast
        ring
      · simp
    have conn (m : ℕ) : Set.OrdConnected (↑(J m) : Set ℕ) := by
      constructor
      intro x hx y hy z hz
      obtain ⟨xI,xlo,_⟩ := mem_filter.mp hx
      obtain ⟨yI,_,yhi⟩ := mem_filter.mp hy
      obtain ⟨xz,zy⟩ := hz
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp xI).1.trans xz,zy.trans_lt (mem_Ico.mp yI).2⟩,
        xlo.trans (Nat.mul_le_mul_left _ xz),(Nat.mul_le_mul_left _ zy).trans yhi⟩
    have sup (m : ℕ) (_ : m ∈ Ioc 0 U) (k : ℕ) (hk : k ∈ J m) :
        (2:ℝ)^r ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*(2:ℝ)^r := by
      obtain ⟨_,l,h⟩ := mem_filter.mp hk
      exact ⟨by exact_mod_cast cutlo.trans l,by exact_mod_cast (h.trans_lt (by simpa [pow_succ,Nat.mul_comm] using cuthi) : m*k < 2*2^r)⟩
    rw [mul_transform _ _ _ pos cuthi]
    change ‖∑ m ∈ Ico 1 X, ∑ k ∈ Ico 1 X, term (fun q => (low U f q:ℂ)) (fun k => (Z k:ℂ)) Y lo hi m k‖ ≤ _
    simp_rw [row]
    rw [←sum_subset inc (fun m hm out => by
      have h : ¬ m ≤ U := fun l => out (mem_Ioc.mpr ⟨(mem_Ico.mp hm).1,l⟩)
      simp [low_apply,h])]
    have eq (m : ℕ) (hm : m ∈ Ioc 0 U) : low U f m = f m := by simp [low_apply,(mem_Ioc.mp hm).2]
    rw [sum_congr rfl fun m hm => by rw [eq m hm]]
    exact dyadic_rows hj small large hu cube Y lowY upY (fun m => (f m:ℂ)) (fun m => complex_coeff (hf m)) J sup (fun m _ => conn m)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem typeII_transform :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  let transform (f : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :=
    ∑ d ∈ Icc lo hi, (f d:ℂ)*phase Y d
  ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f g : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)) (hg : ∀ k, |g k| ≤ (k.divisors.card:ℤ)) (support : ∀ m k, f m ≠ 0 → g k ≠ 0 → 2^r ≤ m*k → 2^r ≤ m^3 ∧ 2^r ≤ k^3), ‖transform (f*g) Y lo hi‖ ≤
    ((r+1:ℕ):ℝ)^2*(80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5)) := by
  classical
  intro phase transform
  let reciprocal_entry (w : ℝ) (lo hi m u : ℕ) : ℂ :=
    if lo ≤ m*u ∧ m*u ≤ hi then
      Complex.exp (Complex.I*((w/((m:ℝ)*u):ℝ):ℂ)) else 0
  let term (a b : ℕ → ℂ) (Y : ℝ) (lo hi m k : ℕ) :=
    a m*(b k*reciprocal_entry (2*Real.pi*Y) lo hi m k)
  have bound_layer : ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (lo hi : ℕ) (cutlo : 2^r ≤ lo) (cuthi : hi ≤ 2*2^r) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ m.divisors.card) (hb : ∀ m, ‖b m‖ ≤ m.divisors.card) (balanced : ∀ m k, term a b Y lo hi m k ≠ 0 → 2^r ≤ m^3 ∧ 2^r ≤ k^3), ‖∑ m ∈ Ico 1 (2^(r+1)), ∑ k ∈ Ico 1 (2^(r+1)), term a b Y lo hi m k‖ ≤
        ((r+1:ℕ):ℝ)^2*(80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5)) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.bound_layer
  have mul_transform : ∀ (f g : ArithmeticFunction ℤ) (Y : ℝ) {lo hi X : ℕ} (hl : 0 < lo) (hh : hi < X), transform (f*g) Y lo hi =
      ∑ m ∈ Ico 1 X, ∑ k ∈ Ico 1 X, term (fun m => (f m:ℂ)) (fun k => (g k:ℂ)) Y lo hi m k := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.mul_transform
  have factor_bounds (f g : ArithmeticFunction ℤ) {m k lo hi : ℕ} {Y : ℝ}
      (h : term (fun i => (f i:ℂ)) (fun i => (g i:ℂ)) Y lo hi m k ≠ 0) :
      f m ≠ 0 ∧ g k ≠ 0 ∧ lo ≤ m*k ∧ m*k ≤ hi := by
    refine ⟨fun z => h (by simp [term,z]),fun z => h (by simp [term,z]),?_⟩
    by_contra n
    exact h (by simp [term,reciprocal_entry,n])
  exact fun {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f g : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)) (hg : ∀ k, |g k| ≤ (k.divisors.card:ℤ)) (support : ∀ m k, f m ≠ 0 → g k ≠ 0 → 2^r ≤ m*k → 2^r ≤ m^3 ∧ 2^r ≤ k^3) => by
    rw [mul_transform _ _ _ ((show 0<2^r by positivity).trans_le cl) ch]
    apply bound_layer hj small large lo hi cl (by simpa [pow_succ,Nat.mul_comm] using ch.le)
      Y lowY upY _ _ (fun m => complex_coeff (hf m)) (fun m => complex_coeff (hg m))
    intro m k nz
    obtain ⟨a,b,c,_⟩ := factor_bounds f g nz
    exact support m k a b (cl.trans c)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem mobius_layer :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)), ‖∑ d ∈ Icc lo hi, (moebius d:ℂ)*phase Y d‖ ≤
      1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5) := by
  classical
  intro phase
  let low (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≤ U then f n else 0, by simp⟩
  let high (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := f - low U f
  have low_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : low U f n = if n ≤ U then f n else 0 := rfl
  have high_apply (U n : ℕ) (f : ArithmeticFunction ℤ) : high U f n = if U < n then f n else 0 := by
    change f n - (if n ≤ U then f n else 0) = _
    split_ifs <;> simp_all <;> omega
  have convolution_split (U : ℕ) :
      let A := low U moebius
      let B := high U moebius
      moebius = A+A - (low U (A*A))*(ArithmeticFunction.zeta : ArithmeticFunction ℤ) - (high U (A*A))*(ArithmeticFunction.zeta : ArithmeticFunction ℤ) + B*(B*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
    dsimp only
    let A := low U moebius
    let μz := moebius
    let Z : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
    have unit : μz*Z = 1 := moebius_mul_coe_zeta
    change μz = A+A-low U (A*A)*Z-(A*A-low U (A*A))*Z+(μz-A)*((μz-A)*Z)
    calc
      μz = μz*(μz*Z) := by rw [unit,mul_one]
      _ = A*(μz*Z)+A*(μz*Z)-low U (A*A)*Z-(A*A-low U (A*A))*Z+(μz-A)*((μz-A)*Z) := by ring
      _ = _ := by rw [unit,mul_one]
  have typeII_support : ∀ (U n : ℕ), let A := low U moebius
      let B := high U moebius
      ((high U (A*A)) n ≠ 0 → U < n ∧ n ≤ U^2) ∧
      ((B*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n ≠ 0 → U < n) ∧ (B n ≠ 0 → U < n) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.typeII_support
  have typeII_norms (U n : ℕ) :
      let A := low U moebius
      let B := high U moebius
      |(A*A) n| ≤ (n.divisors.card:ℤ) ∧ |(B*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n| ≤ (n.divisors.card:ℤ) := by
    have l (i : ℕ) : |low U moebius i| ≤ 1 := by
      rw [low_apply]
      split_ifs <;> simp [abs_moebius_le_one]
    have b (i : ℕ) : |high U moebius i| ≤ 1 := by
      rw [high_apply]
      split_ifs <;> simp [abs_moebius_le_one]
    have z (i : ℕ) : |(ArithmeticFunction.zeta : ArithmeticFunction ℤ) i| ≤ 1 := by
      change |((ArithmeticFunction.zeta i:ℕ):ℤ)| ≤ 1
      rw [zeta_apply]
      split_ifs <;> norm_num
    exact ⟨coefficient_norm _ _ l l n, coefficient_norm _ _ b z n⟩
  have vaughan_coefficients : ∀ (U n : ℕ), let A := low U moebius
      let B := high U moebius
      let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
      let τ := (n.divisors.card:ℤ)
      |B n| ≤ τ ∧ |(B*Z) n| ≤ τ ∧ |high U (A*A) n| ≤ τ ∧ |Z n| ≤ τ := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.vaughan_coefficients
  let transform (f : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :=
    ∑ d ∈ Icc lo hi, (f d:ℂ)*phase Y d
  have transform_add (f g : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :
      transform (f+g) Y lo hi = transform f Y lo hi + transform g Y lo hi := by
    simp [transform,add_mul,sum_add_distrib]
  have transform_sub (f g : ArithmeticFunction ℤ) (Y : ℝ) (lo hi : ℕ) :
      transform (f-g) Y lo hi = transform f Y lo hi - transform g Y lo hi := by
    have sub (n : ℕ) : (f-g) n = f n-g n := rfl
    simp [transform,sub,sub_mul,sum_sub_distrib]
  have typeI_transform : ∀ {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) {lo hi : ℕ} (cutlo : 2^r ≤ lo) (cuthi : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)), ‖transform (low U f*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) Y lo hi‖ ≤
        88*(1+(j:ℝ))^2*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.typeI_transform
  have typeII_transform : ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (f g : ArithmeticFunction ℤ) (hf : ∀ m, |f m| ≤ (m.divisors.card:ℤ)) (hg : ∀ k, |g k| ≤ (k.divisors.card:ℤ)) (support : ∀ m k, f m ≠ 0 → g k ≠ 0 → 2^r ≤ m*k → 2^r ≤ m^3 ∧ 2^r ≤ k^3), ‖transform (f*g) Y lo hi‖ ≤
      ((r+1:ℕ):ℝ)^2*(80*(1+(j:ℝ))^3*(2:ℝ)^((139*j+139)/140+5)) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.typeII_transform
  exact fun {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) => by
    let R : ℕ := 2^r
    let U := Nat.nthRoot 3 R
    let A := low U moebius
    let B := high U moebius
    let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
    let transit := fun f => transform f Y lo hi
    let C := low U (A*A)*Z
    let G := high U (A*A)*Z
    let F := B*(B*Z)
    let P := (2:ℝ)^((139*j+139)/140+5)
    let L := 1+(j:ℝ)
    have gtr : 1 < R := Nat.one_lt_pow (by omega : r≠0) (by decide)
    have umin : 0 < U := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by simpa using gtr.le)
    have cube : U^3 ≤ R := (Nat.le_nthRoot_iff (by decide : 3≠0)).mp le_rfl
    have ur : U < R := (Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr
      (show R < R^3 by simpa using (Nat.pow_lt_pow_right gtr (by decide : 1 < 3)))
    have a0 : transit A = 0 := by
      apply sum_eq_zero
      intro d hd
      have du := ur.trans_le (cl.trans (mem_Icc.mp hd).1)
      simp [A,low_apply,not_le.mpr du]
    have c : ‖transit C‖ ≤ 88*L^2*P := typeI_transform hj small large umin cube cl ch Y lowY upY
      (A*A) (fun m => (typeII_norms U m).1)
    have g : ‖transit G‖ ≤ ((r+1:ℕ):ℝ)^2*(80*L^3*P) := by
      apply typeII_transform hj small large cl ch Y lowY upY _ _
        (fun m => (vaughan_coefficients U m).2.2.1) (fun m => (vaughan_coefficients U m).2.2.2)
      intro m k hm _ p
      obtain ⟨lb,ub⟩ := (typeII_support U m).1 hm
      exact ⟨((Nat.nthRoot_lt_iff (by decide : 3≠0)).mp lb).le,free_factor rfl ub p⟩
    have f : ‖transit F‖ ≤ ((r+1:ℕ):ℝ)^2*(80*L^3*P) := by
      apply typeII_transform hj small large cl ch Y lowY upY _ _
        (fun m => (vaughan_coefficients U m).1) (fun m => (vaughan_coefficients U m).2.1)
      intro m k hm hk _
      have u := (typeII_support U m).2.2 hm
      have v := (typeII_support U k).2.1 hk
      exact ⟨((Nat.nthRoot_lt_iff (by decide : 3≠0)).mp u).le,((Nat.nthRoot_lt_iff (by decide : 3≠0)).mp v).le⟩
    have split := congrArg transit (convolution_split U)
    change transit moebius = transform ((A+A-C-G)+F) Y lo hi at split
    simp only [transform_add,transform_sub] at split
    change transit moebius = transit A + transit A - transit C - transit G + transit F at split
    rw [a0,zero_add,zero_sub] at split
    have tri : ‖transit moebius‖ ≤ ‖transit C‖+‖transit G‖+‖transit F‖ := by
      rw [split]
      exact (norm_add_le _ _).trans (add_le_add_left (by simpa only [norm_neg] using norm_sub_le (-transit C) (transit G)) _)
    have lp : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have pp : 0 < P := by dsimp [P]; positivity
    have rcap : ((r+1:ℕ):ℝ) ≤ 2*L := by
      dsimp [L]
      exact_mod_cast (by omega : r+1 ≤ 2*(1+j))
    have rs := pow_le_pow_left₀ (Nat.cast_nonneg (r+1)) rcap 2
    have bigcap := mul_le_mul_of_nonneg_right rs (show 0 ≤ 80*L^3*P by positivity)
    have extra := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lp (by decide : 2 ≤ 5)) pp.le
    change ‖transit moebius‖ ≤ 1024*L^5*P
    nlinarith only [tri,c,g,f,bigcap,extra,show 0 ≤ L^5*P by positivity]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem unweighted_layer :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (v : ℕ) (hi : v < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)), ‖∑ d ∈ Icc (2^r) v, phase Y d‖ ≤ 1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5) := by
  classical
  intro phase
  have dyadic_rows : ∀ {j r U : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (hu : 0<U) (cube : U^3 ≤ 2^r) (Y : ℝ) (lower : (2:ℝ)^(2*j-1) ≤ Y) (upper : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ m.divisors.card) (J : ℕ → Finset ℕ) (support : ∀ m ∈ Ioc 0 U, ∀ k ∈ J m, (2:ℝ)^r ≤ (m:ℝ)*k ∧ (m:ℝ)*k < 2*(2:ℝ)^r) (conn : ∀ m ∈ Ioc 0 U, Set.OrdConnected (↑(J m) : Set ℕ)), ‖∑ m ∈ Ioc 0 U, c m*(∑ k ∈ J m, phase (Y/m) k)‖ ≤
        88*(1+(j:ℝ))^2*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.dyadic_rows
  exact fun {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (v : ℕ) (hi : v < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)) => by
    let c := fun m : ℕ => if m=1 then (1:ℂ) else 0
    let J := fun _ : ℕ => Icc (2^r) v
    have hc (m : ℕ) : ‖c m‖ ≤ m.divisors.card := by
      dsimp only [c]
      split_ifs with h
      · simp [h]
      · simp
    have one : Ioc (0:ℕ) 1 = {1} := by decide
    have bs := dyadic_rows (U:=1) hj small large (by decide)
      (by simpa using (Nat.one_le_two_pow (n:=r))) Y lowY upY c hc J (by
        intro m hm k hk
        rw [one,mem_singleton] at hm
        subst m
        obtain ⟨l,u⟩ := mem_Icc.mp hk
        have up := u.trans_lt hi
        rw [pow_succ,Nat.mul_comm] at up
        simpa using And.intro (show (2:ℝ)^r ≤ k by exact_mod_cast l)
          (show (k:ℝ) < 2*(2:ℝ)^r by exact_mod_cast up))
      (fun m _ => by simpa [J] using (Set.ordConnected_Icc (a:=2^r) (b:=v)))
    simp [one,c,J] at bs
    have l : 1 ≤ 1+(j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have ex := pow_le_pow_right₀ l (by decide : 2 ≤ 5)
    apply bs.trans (mul_le_mul_of_nonneg_right _ (by positivity))
    nlinarith only [ex,show 0 ≤ (1+(j:ℝ))^5 by positivity]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem mobius_prefix_at_square :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2), ‖∑ d ∈ Icc 1 t, (moebius d:ℂ)*phase (h*x:ℕ) d‖ ≤
      131072*(1+(n.log2:ℝ))^6*(n:ℝ)^((139:ℝ)/140) := by
  classical
  intro phase
  have mobius_layer : ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) {lo hi : ℕ} (cl : 2^r ≤ lo) (ch : hi < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)), ‖∑ d ∈ Icc lo hi, (moebius d:ℂ)*phase Y d‖ ≤
        1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.mobius_layer
  have unit_moebius (Y : ℝ) (d : ℕ) : ‖(moebius d:ℂ)*phase Y d‖ ≤ 1 := by
    rw [norm_mul]; dsimp only [phase]; rw [Complex.norm_exp_ofReal_mul_I,mul_one]
    rw [Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n:=d))
  exact fun {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2) => by
    apply square_scale hn cutoff freq hp lowX highX _ (unit_moebius _)
    intro j r v hj small large hi lowY upY
    exact mobius_layer hj small large le_rfl hi _ lowY upY


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem unweighted_prefix_at_square :
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  ∀ {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2), ‖∑ d ∈ Icc 1 t, phase (h*x:ℕ) d‖ ≤
      131072*(1+(n.log2:ℝ))^6*(n:ℝ)^((139:ℝ)/140) := by
  classical
  intro phase
  have unweighted_layer : ∀ {j r : ℕ} (hj : 120 ≤ j) (small : 49*j ≤ 50*r) (large : 10*r ≤ 11*j+11) (v : ℕ) (hi : v < 2^(r+1)) (Y : ℝ) (lowY : (2:ℝ)^(2*j-1) ≤ Y) (upY : Y ≤ (2:ℝ)^(2*j+4+(3*(j+1)+27)/28)), ‖∑ d ∈ Icc (2^r) v, phase Y d‖ ≤ 1024*(1+(j:ℝ))^5*(2:ℝ)^((139*j+139)/140+5) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.unweighted_layer
  exact fun {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2) => by
    apply square_scale hn cutoff freq hp lowX highX _ (fun d => (Complex.norm_exp_ofReal_mul_I _).le)
    intro j r v hj small large hi lowY upY
    exact unweighted_layer hj small large v hi _ lowY upY


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem prefix_of_polynomial :
  let wave (k : ℕ) (u : ℝ) : ℂ :=
    Complex.exp (((2*Real.pi*k*u:ℝ):ℂ)*I)
  let polynomialMajorant : Prop := ∀ H : ℕ, 0 < H → ∃ c b : ℕ → ℂ,
      (∑ h ∈ Icc 1 H, ‖c h‖)+(∑ h ∈ Icc 1 H, ‖b h‖) ≤ 8*(1+Real.log H) ∧
      ∀ u : ℝ, |Int.fract u-1/2-(∑ h ∈ Icc 1 H, c h*wave h u).re| ≤
        8*(1+Real.log H)/((H:ℝ)+1)+(∑ h ∈ Icc 1 H, b h*wave h u).re
  ∀ (poly : polynomialMajorant) {n t x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (lx : n^2 ≤ 2*x) (ux : x ≤ n^2), |∑ d ∈ Icc 1 t, (moebius d:ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
      (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^((139:ℝ)/140) := by
  classical
  intro wave polynomialMajorant
  let coeff (J h : ℕ) : ℝ := if h < J then 1-(h:ℝ)/J else 0
  let phase (Y : ℝ) (k : ℕ) : ℂ :=
    Complex.exp (((2*Real.pi*Y/(k:ℝ):ℝ):ℂ)*Complex.I)
  have mobius_prefix_at_square : ∀ {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2), ‖∑ d ∈ Icc 1 t, (moebius d:ℂ)*phase (h*x:ℕ) d‖ ≤
        131072*(1+(n.log2:ℝ))^6*(n:ℝ)^((139:ℝ)/140) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.mobius_prefix_at_square
  have unweighted_prefix_at_square : ∀ {n t h x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (freq : h^28 ≤ n^3) (hp : 0<h) (lowX : n^2 ≤ 2*x) (highX : x ≤ n^2), ‖∑ d ∈ Icc 1 t, phase (h*x:ℕ) d‖ ≤
        131072*(1+(n.log2:ℝ))^6*(n:ℝ)^((139:ℝ)/140) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.unweighted_prefix_at_square
  have wave_at (h x d : ℕ) : wave h ((x:ℝ)/d) = phase (h*x:ℕ) d := by
    dsimp only [wave, phase]
    push_cast
    congr 1
    ring
  exact fun (poly : polynomialMajorant) {n t x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (lx : n^2 ≤ 2*x) (ux : x ≤ n^2) => by
    let H := Nat.nthRoot 28 (n^3)
    let L := 1+(n.log2:ℝ)
    let P := (n:ℝ)^((139:ℝ)/140)
    let B := 131072*L^6*P
    have ⟨hp,lh,jb⟩ := log_levels hn
    obtain ⟨c,b,coeff,approx⟩ := poly H hp
    have freq (h : ℕ) (inH : h ∈ Icc 1 H) : 0<h ∧ h^28 ≤ n^3 :=
      ⟨(mem_Icc.mp inH).1,(Nat.le_nthRoot_iff (by decide : 28≠0)).mp (mem_Icc.mp inH).2⟩
    have weighted (h : ℕ) (inH : h ∈ Icc 1 H) :
        ‖∑ d ∈ Icc 1 t, (((moebius d:ℝ):ℂ))*phase (h*x:ℕ) d‖ ≤ B := by
      simp only [Complex.ofReal_intCast]
      exact mobius_prefix_at_square hn cutoff (freq h inH).2 (freq h inH).1 lx ux
    have plain (h : ℕ) (inH : h ∈ Icc 1 H) : ‖∑ d ∈ Icc 1 t, phase (h*x:ℕ) d‖ ≤ B :=
      unweighted_prefix_at_square hn cutoff (freq h inH).2 (freq h inH).1 lx ux
    have approxAt (d : ℕ) (_ : d ∈ Icc 1 t) := approx ((x:ℝ)/d)
    simp only [Int.fract_div_natCast_eq_div_natCast_mod,wave_at] at approxAt
    have result := transfer (Icc 1 t) (Icc 1 H) (fun d => (moebius d:ℝ))
      (fun d => ((x%d:ℕ):ℝ)/d-1/2) (fun h d => phase (h*x:ℕ) d) c b B
      (8*(1+Real.log H)/((H:ℝ)+1))
      (fun d _ => by exact_mod_cast (abs_moebius_le_one (n:=d))) weighted plain approxAt
    rw [Nat.card_Icc, Nat.add_sub_cancel] at result
    have log0 : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hp)
    have p0 : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have l1 : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α:=ℝ) n.log2]
    have b0 : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [l1]) 6)) p0
    have capR := cutoff_error cutoff
    change (t:ℝ)/((H:ℝ)+1) ≤ P at capR
    have one : 1+Real.log H ≤ L := by dsimp [L]; linarith
    have err : (t:ℝ)*(8*(1+Real.log H)/((H:ℝ)+1)) ≤ 8*L*P := calc
      _ = (8*(1+Real.log H))*((t:ℝ)/((H:ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [one]) capR (div_nonneg (Nat.cast_nonneg t)
        (add_nonneg (Nat.cast_nonneg H) zero_le_one)) (by linarith only [l1])
    have co := mul_le_mul_of_nonneg_right (coeff.trans (show 8*(1+Real.log H) ≤ 8*L by linarith only [one])) b0
    have lift := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l1 (by decide : 1 ≤ 7)) p0
    have realLog := pow_le_pow_left₀ (show 0 ≤ L by linarith only [l1])
      (show L ≤ 1+Real.logb 2 n by dsimp [L]; linarith only [jb]) 7
    apply result.trans
    calc
      _ ≤ 8*L*P + 8*L*B := add_le_add err co
      _ ≤ 2^22*L^7*P := by dsimp only [B]; nlinarith only [lift, mul_nonneg (pow_nonneg (show 0 ≤ L by linarith only [l1]) 7) p0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left realLog (by positivity)) p0


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem polynomial_suffices :
  let wave (k : ℕ) (u : ℝ) : ℂ :=
    Complex.exp (((2*Real.pi*k*u:ℝ):ℂ)*I)
  let polynomialMajorant : Prop := ∀ H : ℕ, 0 < H → ∃ c b : ℕ → ℂ,
      (∑ h ∈ Icc 1 H, ‖c h‖)+(∑ h ∈ Icc 1 H, ‖b h‖) ≤ 8*(1+Real.log H) ∧
      ∀ u : ℝ, |Int.fract u-1/2-(∑ h ∈ Icc 1 H, c h*wave h u).re| ≤
        8*(1+Real.log H)/((H:ℝ)+1)+(∑ h ∈ Icc 1 H, b h*wave h u).re
  ∀ (poly : polynomialMajorant), (
∀ n : ℕ, 2^22400 ≤ n → ∀ x : ℕ, n^2 ≤ 2*x → x ≤ n^2 → ∀ j : ℕ,
    |∑ d ∈ ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d < j),
      (ArithmeticFunction.moebius d : ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
      (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^(139/140:ℝ)
) := by
  classical
  intro wave polynomialMajorant
  have prefix_of_polynomial : ∀ (poly : polynomialMajorant) {n t x : ℕ} (hn : 2^120 ≤ n) (cutoff : t^10 ≤ n^11) (lx : n^2 ≤ 2*x) (ux : x ≤ n^2), |∑ d ∈ Icc 1 t, (moebius d:ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
        (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^((139:ℝ)/140) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.prefix_of_polynomial
  exact fun (poly : polynomialMajorant) => by
    intro n hn x lx ux j
    let t := min (n^2) (min (Nat.nthRoot 10 (n^11)) (j-1))
    have ident : ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d<j) = Icc 1 t := by
      ext d
      simp only [mem_filter,mem_Icc,t,le_min_iff,Nat.le_nthRoot_iff (by decide : 10≠0)]
      omega
    rw [ident]
    apply prefix_of_polynomial poly ((Nat.pow_le_pow_right (by decide) (by decide : 120 ≤ 22400)).trans hn) _ lx ux
    exact (Nat.le_nthRoot_iff (by decide : 10≠0)).mp ((min_le_right ..).trans (min_le_left ..))


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem dyadic_polynomial :
  let wave (k : ℕ) (u : ℝ) : ℂ :=
    Complex.exp (((2*Real.pi*k*u:ℝ):ℂ)*I)
  let polynomialMajorant : Prop := ∀ H : ℕ, 0 < H → ∃ c b : ℕ → ℂ,
      (∑ h ∈ Icc 1 H, ‖c h‖)+(∑ h ∈ Icc 1 H, ‖b h‖) ≤ 8*(1+Real.log H) ∧
      ∀ u : ℝ, |Int.fract u-1/2-(∑ h ∈ Icc 1 H, c h*wave h u).re| ≤
        8*(1+Real.log H)/((H:ℝ)+1)+(∑ h ∈ Icc 1 H, b h*wave h u).re
  polynomialMajorant := by
  classical
  intro wave polynomialMajorant
  let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
  let base (u : ℝ) : ℂ := turn (Real.pi*u)
  let kernel (J : ℕ) (u : ℝ) : ℝ := ‖∑ k ∈ range J, base u ^ k‖^2/(J:ℝ)
  let primitive (K : ℕ) (u : ℝ) : ℝ :=
    -(∑ h ∈ range K, ((1-((h:ℝ)+1)/K)/(Real.pi*((h:ℝ)+1)))*
        Real.sin (2*Real.pi*((h:ℝ)+1)*u))
  let coeff (J h : ℕ) : ℝ := if h < J then 1-(h:ℝ)/J else 0
  have pos_coeff {J h : ℕ} : 0 ≤ coeff J h := by
    dsimp only [coeff]
    split_ifs with l
    · have jp : (0:ℝ) < J := by exact_mod_cast (show 0<J by omega)
      exact sub_nonneg.mpr ((div_le_one jp).mpr (by exact_mod_cast l.le))
    · rfl
  have coeff_le_one (J h : ℕ) : coeff J h ≤ 1 := by
    dsimp only [coeff]
    split_ifs <;> linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_nonneg (α:=ℝ) J)]
  have extend_modes {J H : ℕ} (pos : 0<J) (cap : J ≤ H+1) (f : ℕ → ℝ) :
      (∑ h ∈ range J, (1-((h:ℝ)+1)/J)*f (h+1)) =
      ∑ h ∈ Icc 1 H, coeff J h*f h := by
    have base : (∑ h ∈ range J, (1-((h:ℝ)+1)/J)*f (h+1)) =
        ∑ h ∈ Icc 1 J, (1-(h:ℝ)/J)*f h := by
      simpa using shift_range J (fun h => (1-(h:ℝ)/J)*f h)
    rw [base]
    let D := Icc 1 (J-1)
    have zeroAt : (1-(J:ℝ)/J)*f J=0 := by simp [pos.ne']
    have a : (∑ h ∈ D, (1-(h:ℝ)/J)*f h) = ∑ h ∈ Icc 1 J, (1-(h:ℝ)/J)*f h := by
      apply sum_subset_zero_on_sdiff (by intro h hh; obtain ⟨l,u⟩ := mem_Icc.mp hh; exact mem_Icc.mpr ⟨l,by omega⟩) _ (fun _ _ => rfl)
      intro h hh
      obtain ⟨i,o⟩ := mem_sdiff.mp hh
      have q : h=J := by simp only [D,mem_Icc] at *; omega
      simpa [q] using zeroAt
    rw [←a]
    apply sum_subset_zero_on_sdiff (by intro h hh; obtain ⟨l,u⟩ := mem_Icc.mp hh; exact mem_Icc.mpr ⟨l,by omega⟩)
    · intro h hh
      obtain ⟨hi,ho⟩ := mem_sdiff.mp hh
      have q : ¬h<J := by simp only [D,mem_Icc] at *; omega
      simp [coeff,q]
    · intro h hh
      have q : h<J := by obtain ⟨_,u⟩ := mem_Icc.mp hh; omega
      simp [coeff,q]
  have primitive_frequencies {K H : ℕ} (pos : 0<K) (cap : K ≤ H+1) (t : ℝ) :
      primitive K t = -(∑ h ∈ Icc 1 H, coeff K h/(Real.pi*h)*Real.sin (2*Real.pi*h*t)) := by
    dsimp only [primitive]
    apply congrArg Neg.neg
    have z := extend_modes pos cap (fun h => Real.sin (2*Real.pi*h*t)/(Real.pi*h))
    push_cast at z
    convert z using 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
  let majorant (K : ℕ) (u : ℝ) : ℝ :=
    (4/(K:ℝ))*(∑ s ∈ range (K.log2+1), kernel (2^s) u)
  let meanTerm (K : ℕ) : ℝ := (4/(K:ℝ))*(K.log2+1)
  let cosineCoeff (K h : ℕ) : ℝ := (8/(K:ℝ))*(∑ s ∈ range (K.log2+1), coeff (2^s) h)
  have majorant_frequencies : ∀ (H : ℕ) (u : ℝ), let K := H+1
      majorant K u = meanTerm K +
        ∑ h ∈ Icc 1 H, cosineCoeff K h*Real.cos (2*Real.pi*h*u) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.majorant_frequencies
  have majorant_mass : ∀ (H : ℕ), (∑ h ∈ Icc 1 H, |cosineCoeff (H+1) h|) ≤ 8 := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.majorant_mass
  have mean_bound : ∀ {H : ℕ} (hp : 0<H), meanTerm (H+1) ≤ 8*(1+Real.log H)/((H:ℝ)+1) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.mean_bound
  have global_majorant : ∀ {K : ℕ} (kp : 0<K) (u : ℝ), |Int.fract u-1/2-primitive K u| ≤ majorant K u := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.global_majorant
  have wave_re (h : ℕ) (u : ℝ) : (wave h u).re = Real.cos (2*Real.pi*h*u) := Complex.exp_ofReal_mul_I_re _
  have wave_im (h : ℕ) (u : ℝ) : (wave h u).im = Real.sin (2*Real.pi*h*u) := Complex.exp_ofReal_mul_I_im _
  intro H hp
  by_cases one : H=1
  · subst H
    refine ⟨fun _ => 0,fun _ => 0,by norm_num,?_⟩
    intro u
    simp only [zero_mul,sum_const_zero,zero_re,sub_zero,Nat.cast_one,Real.log_one]
    have l := Int.fract_nonneg u
    have r := Int.fract_lt_one u
    rw [abs_le]
    constructor <;> linarith
  let K := H+1
  let a := fun h : ℕ => coeff K h/(Real.pi*h)
  let c := fun h : ℕ => ((a h:ℝ):ℂ)*Complex.I
  let b := fun h : ℕ => (cosineCoeff K h:ℂ)
  have kp : 0<K := Nat.succ_pos _
  have apos (h : ℕ) : 0 ≤ a h := div_nonneg pos_coeff (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg h))
  have cNorm (h : ℕ) : ‖c h‖ = a h := by simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (apos h)]
  have harmonic := harmonic_le_one_add_log H
  rw [harmonic_eq_sum_Icc] at harmonic
  push_cast at harmonic
  have ca (h : ℕ) (hh : h ∈ Icc 1 H) : ‖c h‖ ≤ (h:ℝ)⁻¹ := by
    have hpos : (0:ℝ)<h := by exact_mod_cast (mem_Icc.mp hh).1
    rw [cNorm]
    dsimp only [a]
    rw [←one_div,div_le_div_iff₀ (mul_pos Real.pi_pos hpos) hpos,one_mul]
    exact mul_le_mul_of_nonneg_right ((coeff_le_one K h).trans (by linarith [Real.pi_gt_three])) hpos.le
  have cs := (sum_le_sum ca).trans harmonic
  have bs : (∑ h ∈ Icc 1 H, ‖b h‖) ≤ 8 := by simpa [b,Complex.norm_real,Real.norm_eq_abs,K] using majorant_mass H
  have h2 : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
  have log2 := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
  refine ⟨c,b,by linarith only [cs,bs,log2,Real.log_two_gt_d9],?_⟩
  intro u
  have first : (∑ h ∈ Icc 1 H, c h*wave h u).re = primitive K u := by
    rw [primitive_frequencies (H:=H) kp le_rfl,Complex.re_sum,←sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    simp only [c,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,wave_im]
    dsimp [a]
    ring
  have second : (∑ h ∈ Icc 1 H, b h*wave h u).re =
      ∑ h ∈ Icc 1 H, cosineCoeff K h*Real.cos (2*Real.pi*h*u) := by
    rw [Complex.re_sum]
    exact sum_congr rfl (fun h _ => by simp only [b,Complex.re_ofReal_mul,wave_re])
  rw [first,second]
  have maj := global_majorant kp u
  have mf := majorant_frequencies H u
  change majorant K u=meanTerm K+_ at mf
  rw [mf] at maj
  exact maj.trans (add_le_add_left (mean_bound hp) _)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem exact_sawtooth :
  (
∀ n : ℕ, 2^22400 ≤ n → ∀ x : ℕ, n^2 ≤ 2*x → x ≤ n^2 → ∀ j : ℕ,
    |∑ d ∈ ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d < j),
      (ArithmeticFunction.moebius d : ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
      (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^(139/140:ℝ)
) := by
  classical
  let wave (k : ℕ) (u : ℝ) : ℂ :=
    Complex.exp (((2*Real.pi*k*u:ℝ):ℂ)*I)
  let polynomialMajorant : Prop := ∀ H : ℕ, 0 < H → ∃ c b : ℕ → ℂ,
      (∑ h ∈ Icc 1 H, ‖c h‖)+(∑ h ∈ Icc 1 H, ‖b h‖) ≤ 8*(1+Real.log H) ∧
      ∀ u : ℝ, |Int.fract u-1/2-(∑ h ∈ Icc 1 H, c h*wave h u).re| ≤
        8*(1+Real.log H)/((H:ℝ)+1)+(∑ h ∈ Icc 1 H, b h*wave h u).re
  have polynomial_suffices : ∀ (poly : polynomialMajorant), (
  ∀ n : ℕ, 2^22400 ≤ n → ∀ x : ℕ, n^2 ≤ 2*x → x ≤ n^2 → ∀ j : ℕ,
      |∑ d ∈ ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d < j),
        (ArithmeticFunction.moebius d : ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
        (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^(139/140:ℝ)
  ) := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.polynomial_suffices
  have dyadic_polynomial : polynomialMajorant := @OMA.R_oeis_a053001_R2_H4_R1.EndpointEstimates.dyadic_polynomial
  exact polynomial_suffices dyadic_polynomial


/-! Uniform sharp prefixes. The power 139/140 comes from the balanced bilinear range. -/
theorem sawtooth_prefix {n t x : ℕ} (hn : 2^120 ≤ n) (cap : t^10 ≤ n^11)
    (lo : n^2 ≤ 2*x) (hi : x ≤ n^2) :
    |∑ d ∈ Icc 1 t, (moebius d:ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
      (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^((139:ℝ)/140) :=
  prefix_of_polynomial dyadic_polynomial hn cap lo hi

theorem absorb_logs (n : ℝ) (hn : (2:ℝ)^22400 ≤ n) :
    (2:ℝ)^30*(1+Real.logb 2 n)^8*n^(139/140:ℝ) ≤ n/4 := by
  have hpow : (0:ℝ) < 2^22400 := by positivity
  have pn := hpow.trans_le hn
  let t := Real.logb 2 n
  have ht : 22400 ≤ t := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hpow hn
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at h
    simpa [t] using h
  let k := ⌊t/22400⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkl : (k:ℝ) ≤ t/22400 := Nat.floor_le (by positivity)
  have hku : t/22400 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have htwo : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have hL : 1+t ≤ (2:ℝ)^15*2^k := by
    calc
      _ ≤ 22401*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      _ ≤ 22401*(2:ℝ)^k := by linarith
      _ ≤ _ := by norm_num
  have hex : 152+8*k ≤ 160*k := by omega
  have ceiling : 4*((2:ℝ)^30*(1+t)^8) ≤ (2:ℝ)^(160*k) := calc
    _ ≤ 4*((2:ℝ)^30*((2:ℝ)^15*2^k)^8) := by
      gcongr
    _ = (2:ℝ)^(152+8*k) := by
      rw [mul_pow,← pow_mul,← pow_mul,show k*8=8*k by omega,pow_add]
      norm_num
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hex
  have tail : (2:ℝ)^(160*k) ≤ n^(1/140:ℝ) := by
    calc
      _ = (2:ℝ)^((160*k:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^(t*(1/140:ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
                  dsimp [t]
                  rw [Real.rpow_logb (by norm_num) (by norm_num) pn]
  have mul := mul_le_mul_of_nonneg_right (ceiling.trans tail)
    (Real.rpow_nonneg pn.le (139/140:ℝ))
  rw [← Real.rpow_add pn,show (1/140:ℝ)+139/140=1 by norm_num, Real.rpow_one] at mul
  change (2:ℝ)^30*(1+t)^8*n^(139/140:ℝ) ≤ n/4
  linarith

theorem prefix_weight (u w : ℕ → ℝ) (B : ℝ) (t : ℕ)
    (hp : ∀ j ≤ t+1, ∑ i ∈ range j, u i ≤ B)
    (hd : ∀ j < t, w (j+1) ≤ w j) (hn : 0 ≤ w t) :
    ∑ i ∈ range (t+1), u i*w i ≤ B*w 0 := by
  have aux : ∀ s ≤ t, (∑ i ∈ range (s+1), u i*w i) ≤
      B*(w 0-w s)+(∑ i ∈ range (s+1), u i)*w s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      have bound := hp (s+1) (by omega)
      have drop := hd s (by omega)
      have prev := ih (by omega)
      rw [sum_range_succ, sum_range_succ (f:=u)]
      nlinarith only [prev,mul_nonneg (sub_nonneg.mpr bound) (sub_nonneg.mpr drop)]
  have h := aux t le_rfl
  nlinarith only [h,mul_le_mul_of_nonneg_right (hp _ le_rfl) hn]

theorem density_from_ramare (h1 : (∀ z : ℝ, 687 ≤ z →
    -(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d : ℝ)/d)*Real.log z)) (h2 : (∀ z : ℝ, 687 ≤ z →
    1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d : ℝ)/d*(Real.log z-Real.log d))) (n : ℕ) (hn : 512 ≤ n)
    (k : ℕ) (hk : k ∈ Ioo ((n-1)^2) (n^2)) :
    25603/27500 ≤ ∑ d ∈ (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11),
      (moebius d : ℝ)/d*(Real.log k-Real.log d) := by
  let z := (n:ℝ)^(11/10:ℝ)
  have hn' : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hnpos _
  have zpow : z^10 = (n:ℝ)^11 := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast hnpos.le, show (11/10:ℝ)*(10:ℕ) = (11:ℕ) by norm_num,
      Real.rpow_natCast]
  have hzlow : 687 ≤ z := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hz.le
    rw [zpow]
    exact (by norm_num : (687:ℝ)^10 ≤ 512^11).trans (pow_le_pow_left₀ (by norm_num) hn' 11)
  have hlog : Real.log z = (11/10)*Real.log n := Real.log_rpow hnpos _
  have h9 : (256:ℝ)^10 ≤ (n:ℝ)^9 :=
    (by norm_num : (256:ℝ)^10 ≤ 512^9).trans (pow_le_pow_left₀ (by norm_num) hn' 9)
  have zsmall : 256*z ≤ (n:ℝ)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (sq_nonneg _)
    rw [mul_pow,zpow]
    calc
      _ ≤ (n:ℝ)^9*(n:ℝ)^11 := mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = _ := by ring
  have sets : (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11) = Icc 1 ⌊z⌋₊ := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.le_floor_iff hz.le]
    have eqv : d^10 ≤ n^11 ↔ (d:ℝ) ≤ z := by
      rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) hz.le (by decide : 10 ≠ 0),zpow]
      exact_mod_cast Iff.rfl
    rw [eqv]
    constructor
    · rintro ⟨⟨hp,_⟩,hd⟩
      exact ⟨hp,hd⟩
    · rintro ⟨hp,hd⟩
      refine ⟨⟨hp,?_⟩,hd⟩
      exact_mod_cast (show (d:ℝ) ≤ (n:ℝ)^2 by linarith)
  have hl := (mem_Ioo.mp hk).1
  have hu := (mem_Ioo.mp hk).2
  have hn1 : 1 ≤ n := by omega
  have hl' : ((n:ℝ)-1)^2 ≤ k := by
    have H : (((n-1:ℕ):ℝ)^2) ≤ k := by exact_mod_cast hl.le
    simpa [Nat.cast_sub hn1] using H
  have hklo : z ≤ k := by nlinarith only [hl',zsmall,hn',sq_nonneg ((n:ℝ)-2)]
  have hkhi : (k:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu.le
  have loglo : 0 ≤ Real.log k-Real.log z := sub_nonneg.mpr (Real.log_le_log hz hklo)
  have loghi := Real.log_le_log (hz.trans_le hklo) hkhi
  rw [Real.log_pow] at loghi
  let m : ℝ := ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d
  have mlow : -(1/12:ℝ) ≤ m*Real.log z := h1 z hzlow
  have corr : -(9/132:ℝ) ≤ m*(Real.log k-Real.log z) := by
    rcases le_total 0 m with hm | hm
    · linarith only [mul_nonneg hm loglo]
    · have bound : Real.log k-Real.log z ≤ 9/11 * Real.log z := by
        norm_num at loghi
        linarith
      nlinarith only [mlow,mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr bound)]
  rw [sets]
  have split : (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log k-Real.log d)) =
      (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log z-Real.log d)) +
      m*(Real.log k-Real.log z) := by
    dsimp [m]
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    ring
  rw [split]
  linarith only [h2 z hzlow,corr]


/-- Summation by parts with a one-sided variation bound on the discrete remainder. -/

theorem summation_lower (u v w : ℕ → ℝ) (a : ℕ)
    (step : ∀ j, a ≤ j → u (j+1) = v j - v (j+1))
    (variation : ∀ j, a ≤ j → -1 ≤ v j - v a)
    (mono : ∀ j, a ≤ j → w j ≤ w (j+1)) {b : ℕ} (hab : a ≤ b) :
    -(w b - w a) ≤
      (∑ k ∈ Ioc a b, u k * w k) + (v b-v a)*w b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have split := sum_Ioc_consecutive (fun k => u k * w k) hab (Nat.le_succ b)
    have one : (∑ k ∈ Ioc b (b+1), u k * w k) = u (b+1)*w (b+1) := by simp
    rw [← split, one, step b hab]
    nlinarith only [ih, mul_nonneg (show 0 ≤ v b-v a+1 by linarith [variation b hab])
      (sub_nonneg.mpr (mono b hab))]

/-- Within any complete interval of residues the normalized signed remainder
    differs from its initial value by at most one. -/

theorem residue_variation (a k d : ℕ) (hd : 0 < d) (c : ℝ) (hc : |c| ≤ 1) :
    -1 ≤ c*((k%d:ℕ):ℝ)/d - c*((a%d:ℕ):ℝ)/d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hk : ((k%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt k hd
  have ha : ((a%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt a hd
  have hka : |((k%d:ℕ):ℝ)-((a%d:ℕ):ℝ)| ≤ d := abs_le.mpr
    ⟨by linarith [show (0:ℝ) ≤ ((k%d:ℕ):ℝ) by positivity],
     by linarith [show (0:ℝ) ≤ ((a%d:ℕ):ℝ) by positivity]⟩
  have bd := mul_le_mul hc hka (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [← abs_mul, one_mul] at bd
  rw [← sub_div, ← mul_sub, le_div_iff₀ hd']
  linarith only [(abs_le.mp bd).1]

theorem residue_step (j d : ℕ) (hd : 0 < d) (c : ℝ) :
    c*((if d ∣ j+1 then (1:ℝ) else 0) - 1/d) =
       c*((j%d:ℕ):ℝ)/d - c*(((j+1)%d:ℕ):ℝ)/d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr := Nat.mod_lt j hd
  have eq1 : (j+1)%d = (j%d+1)%d := by simp
  split_ifs with h
  · have hz := Nat.mod_eq_zero_of_dvd h
    have one : j%d+1 = d := by
      by_contra! ne
      have hlt : j%d+1 < d := by omega
      rw [eq1, Nat.mod_eq_of_lt hlt] at hz
      omega
    rw [hz]
    have hcast : ((j%d:ℕ):ℝ)+1 = d := by exact_mod_cast one
    field_simp
    linear_combination -c * hcast
  · have hlt : j%d+1 < d := by
      by_contra! high
      have e : j%d+1 = d := by omega
      apply h
      apply Nat.dvd_of_mod_eq_zero
      rw [eq1, e, Nat.mod_self]
    rw [eq1, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem divisor_rounding (a b d : ℕ) (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    -(Real.log b-Real.log a) ≤
      (∑ k ∈ Ioc a b, if d ∣ k then (moebius d : ℝ)*(Real.log k-Real.log d) else 0) -
      (∑ k ∈ Ioc a b, (moebius d : ℝ)/d*(Real.log k-Real.log d)) +
      ((moebius d : ℝ)*((b%d:ℕ):ℝ)/d-(moebius d : ℝ)*((a%d:ℕ):ℝ)/d)*
          (Real.log b-Real.log d) := by
  let c : ℝ := moebius d
  let w (k : ℕ) := Real.log k-Real.log d
  let v (k : ℕ) := c*((k%d:ℕ):ℝ)/d
  let u (k : ℕ) := c*((if d ∣ k then (1:ℝ) else 0)-1/d)
  have hc : |c| ≤ 1 := by
    dsimp [c]
    exact_mod_cast (abs_moebius_le_one (n:=d))
  have h := summation_lower u v w a (fun j _ => residue_step j d hd c)
    (fun k _ => residue_variation a k d hd c hc) (fun j hj => by
      apply sub_le_sub_right
      exact Real.log_le_log (by exact_mod_cast ha.trans_le hj) (by exact_mod_cast Nat.le_succ j)) hab
  have terms : (∑ k ∈ Ioc a b, u k*w k) =
       (∑ k ∈ Ioc a b, if d ∣ k then c*w k else 0) -
       (∑ k ∈ Ioc a b, c/d*w k) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold u
    split_ifs <;> ring
  rw [terms] at h
  dsimp [v,w,c] at h
  linarith only [h]

theorem small_cutoff_count {n : ℕ} (hn : 512 ≤ n)
    (S : Finset ℕ) (hs : ∀ d ∈ S, 1 ≤ d ∧ d^10 ≤ n^11) :
    256*S.card ≤ n^2 := by
  have hp : 256^10 ≤ n^9 :=
    (by decide : 256^10 ≤ 512^9).trans (Nat.pow_le_pow_left hn 9)
  have hsub : S ⊆ Icc 1 (n^2/256) := by
    intro d hd
    obtain ⟨hpos,hcut⟩ := hs d hd
    have hpow : (d*256)^10 ≤ (n^2)^10 := calc
      _ = d^10 * 256^10 := by ring
      _ ≤ n^11 * n^9 := Nat.mul_le_mul hcut hp
      _ = _ := by ring
    have hmul : d*256 ≤ n^2 := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp hpow
    exact mem_Icc.mpr ⟨hpos,(Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr hmul⟩
  have hcard := card_le_card hsub
  simp at hcard
  omega

theorem divisor_cell (k n : ℕ) (hk : 0 < k) (hkn : k ≤ n^2) :
    (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
      (moebius p.1 : ℝ)*Real.log p.2) =
    ∑ d ∈ (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11),
      if d ∣ k then (moebius d : ℝ)*(Real.log k-Real.log d) else 0 := by
  rw [sum_filter, Nat.sum_divisorsAntidiagonal
    (fun d m => if d^10 ≤ n^11 then (moebius d : ℝ)*Real.log m else 0)]
  rw [← sum_filter, ← sum_filter]
  have sets : k.divisors.filter (fun d => d^10 ≤ n^11) =
      ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d ∣ k) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, h⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hk, (Nat.le_of_dvd hk hd).trans hkn⟩,h⟩,hd⟩
    · rintro ⟨⟨_,h⟩, hd⟩
      exact ⟨⟨hd,hk.ne'⟩,h⟩
  rw [sets]
  apply sum_congr rfl
  intro d hd
  have hdiv := (mem_filter.mp hd).2
  have hpos : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have prod := Nat.div_mul_cancel hdiv
  have hq : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk hdiv) hpos
  have leq := congrArg (fun m : ℕ => Real.log (m:ℝ)) prod
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hpos.ne')] at leq
  congr 1
  linarith

theorem log_budget {n D : ℝ} (hn : 512 ≤ n) (hd : 0 ≤ D) (hdc : 256*D ≤ n^2) :
    D*(Real.log (n^2-1)-Real.log ((n-1)^2)) ≤ 4*n/511 := by
  have ho : 0 < n-1 := by linarith
  have hp : 0 < n+1 := by linarith
  have fact : n^2-1 = (n+1)*(n-1) := by ring
  have logs : Real.log (n^2-1)-Real.log ((n-1)^2) = Real.log ((n+1)/(n-1)) := by
    rw [fact,Real.log_mul hp.ne' ho.ne',Real.log_pow,Real.log_div hp.ne' ho.ne']
    ring
  have hrat : (n+1)/(n-1)-1 = 2/(n-1) := by field_simp; ring
  have hu := Real.log_le_sub_one_of_pos (div_pos hp ho)
  rw [hrat] at hu
  rw [logs]
  calc
    _ ≤ D*(2/(n-1)) := mul_le_mul_of_nonneg_left hu hd
    _ ≤ (n^2/256)*(2/(n-1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 4*n/511 := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n-512 by linarith)]

theorem tail_rounding_strong (h : (∀ n : ℕ, 2^22400 ≤ n → ∀ x : ℕ, n^2 ≤ 2*x → x ≤ n^2 → ∀ j : ℕ,
    |∑ d ∈ ((Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)).filter (fun d => d < j),
      (moebius d : ℝ)*(((x%d:ℕ):ℝ)/d-1/2)| ≤
      (2:ℝ)^22*(1+Real.logb 2 n)^7*(n:ℝ)^(139/140:ℝ))) (n : ℕ) (hn : 512 ≤ n) (ht : 2^22400 ≤ n) :
    let a := (n-1)^2
    let b := n^2-1
    (∑ d ∈ (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11),
      ((moebius d : ℝ)*((b%d:ℕ):ℝ)/d - (moebius d : ℝ)*((a%d:ℕ):ℝ)/d)*
        (Real.log b-Real.log d)) ≤ (n:ℝ)/256 := by
  let a := (n-1)^2
  let b := n^2-1
  let S := (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)
  let f (x d : ℕ) := (moebius d : ℝ)*(((x%d:ℕ):ℝ)/d-1/2)
  let u (d : ℕ) : ℝ := if d ∈ S then f b d-f a d else 0
  let w (d : ℕ) := Real.log b-Real.log ((max 1 d:ℕ):ℝ)
  let L := 1+Real.logb 2 n
  let B := (2:ℝ)^22*L^7*(n:ℝ)^(139/140:ℝ)
  have hn1 : 1 ≤ n := by omega
  have haeq : n-1+1 = n := by omega
  have hb1 : b+1=n^2 := by
    dsimp [b]
    have := Nat.one_le_pow 2 n hn1
    omega
  have ha2 : n^2 ≤ 2*a := by
    have q : (n-1+1)^2=n^2 := congrArg (fun x : ℕ => x^2) haeq
    have big : 4 ≤ n-1 := by omega
    have big2 := Nat.mul_le_mul_right (n-1) big
    dsimp [a]
    nlinarith only [q,big,big2]
  have hau : a ≤ n^2 := Nat.pow_le_pow_left (by omega) 2
  have hb2 : n^2 ≤ 2*b := by
    have := Nat.pow_le_pow_left hn 2
    omega
  have hbu : b ≤ n^2 := by omega
  have sab : ∀ d ∈ S, 1 ≤ d ∧ d ≤ b := by
    intro d hd
    obtain ⟨di,hcut⟩ := mem_filter.mp hd
    obtain ⟨hp,hs⟩ := mem_Icc.mp di
    refine ⟨hp,?_⟩
    by_contra! outside
    have he : d=n^2 := by omega
    rw [he,← pow_mul] at hcut
    exact (not_lt_of_ge hcut) (Nat.pow_lt_pow_right (by omega) (by decide))
  have select (j : ℕ) : (range j).filter (fun d => d ∈ S) = S.filter (fun d => d < j) := by
    ext d
    simp [and_comm]
  have hprefix (j : ℕ) : ∑ i ∈ range j, u i ≤ 2*B := by
    change (∑ i ∈ range j, if i ∈ S then f b i-f a i else 0) ≤ _
    rw [←sum_filter,select,sum_sub_distrib]
    have hb : |∑ i ∈ S.filter (fun i => i<j), f b i| ≤ B := h n ht b hb2 hbu j
    have ha : |∑ i ∈ S.filter (fun i => i<j), f a i| ≤ B := h n ht a ha2 hau j
    linarith only [(abs_le.mp hb).2,(abs_le.mp ha).1]
  have bpos : 1 ≤ b := by
    have := Nat.pow_le_pow_left hn 2
    omega
  have decr : ∀ j < b, w (j+1) ≤ w j := by
    intro j _
    apply sub_le_sub_left
    apply Real.log_le_log
    · exact_mod_cast (show 0 < max 1 j by omega)
    · exact_mod_cast (show max 1 j ≤ max 1 (j+1) by omega)
  have wb : 0 ≤ w b := by
    dsimp only [w]
    rw [max_eq_right bpos,sub_self]
  have weighted := prefix_weight u w (2*B) b (fun j _ => hprefix j) decr wb
  have filtered : (range (b+1)).filter (fun d => d ∈ S) = S := by
    ext d
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hd => ⟨Nat.lt_succ_iff.mpr (sab d hd).2,hd⟩⟩
  have equiv : (∑ i ∈ range (b+1), u i*w i) =
      ∑ d ∈ S, ((moebius d:ℝ)*((b%d:ℕ):ℝ)/d -
        (moebius d:ℝ)*((a%d:ℕ):ℝ)/d)*(Real.log b-Real.log d) := by
    simp only [u,ite_mul,zero_mul,← sum_filter,filtered]
    apply sum_congr rfl
    intro d hd
    dsimp [f,w]
    rw [max_eq_right (sab d hd).1]
    ring
  rw [equiv] at weighted
  have wz : w 0=Real.log b := by simp [w]
  rw [wz] at weighted
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have Ln := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn'
  have Lpos : 0 ≤ L := by dsimp [L]; linarith
  have het := Real.log_le_log (show (0:ℝ)<b by exact_mod_cast bpos)
    (show (b:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hbu)
  rw [Real.log_pow] at het
  have logid : Real.log n = Real.logb 2 n * Real.log 2 := by
    rw [Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have logB : Real.log b ≤ 2*L := by
    dsimp [L]
    norm_num at het
    nlinarith only [het,logid,mul_le_mul_of_nonneg_right
      (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) Ln,Ln]
  have Bpos : 0 ≤ B := by dsimp [B]; positivity
  have tail := absorb_logs (n:ℝ) (by exact_mod_cast ht)
  change 2^30*L^8*(n:ℝ)^(139/140:ℝ) ≤ (n:ℝ)/4 at tail
  change (∑ d ∈ S, _) ≤ _
  calc
    _ ≤ 2*B*Real.log b := weighted
    _ ≤ 2*B*(2*L) := mul_le_mul_of_nonneg_left logB (by positivity)
    _ ≤ (2^30*L^8*(n:ℝ)^(139/140:ℝ))/64 := by
      dsimp [B]
      nlinarith only [mul_nonneg (pow_nonneg Lpos 8)
        (Real.rpow_nonneg (Nat.cast_nonneg n) (139/140:ℝ))]
    _ ≤ _ := by linarith only [tail,hn']

theorem small_divisors_from_ramare : (∀ z : ℝ, 687 ≤ z →
    -(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d : ℝ)/d)*Real.log z) → (∀ z : ℝ, 687 ≤ z →
    1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d : ℝ)/d*(Real.log z-Real.log d)) → (∀ n : ℕ, 2^22400 ≤ n →
    11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2),
      ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
        (moebius p.1:ℝ)*Real.log p.2) := by
  intro mertens logarithmic n ht
  have tail := exact_sawtooth
  have hn : 512 ≤ n := (show 512 ≤ 2^10 by decide).trans ((Nat.pow_le_pow_right (by decide) (by decide : 10 ≤ 22400)).trans ht)
  let a : ℕ := (n-1)^2
  let b : ℕ := n^2-1
  let S := (Icc 1 (n^2)).filter (fun d => d^10 ≤ n^11)
  have hn1 : 1 ≤ n := by omega
  have hpred : n-1+1 = n := by omega
  have hsquare : 1 ≤ n^2 := by nlinarith only [Nat.one_le_pow 2 n hn1]
  have hbpred : b+1 = n^2 := by dsimp [b]; omega
  have ha : 0 < a := by
    dsimp [a]
    exact pow_pos (by omega) _
  have hlen : b = a+(2*n-2) := by
    have hw : 2*n-2+2=2*n := by omega
    have q : (n-1+1)^2 = n^2 := congrArg (fun x : ℕ => x^2) hpred
    dsimp [a]
    nlinarith only [hbpred,q,hw,hpred]
  have hab : a ≤ b := by omega
  have sets : Ioo a (n^2) = Ioc a b := by
    ext k
    simp only [mem_Ioo, mem_Ioc]
    omega
  have hsubset : ∀ d ∈ S, 1 ≤ d ∧ d^10 ≤ n^11 := by
    intro d h
    exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hc := small_cutoff_count hn S hsubset
  have hn' : (512:ℝ) ≤ n := by exact_mod_cast hn
  have ah : (a:ℝ) = ((n:ℝ)-1)^2 := by dsimp [a]; push_cast [hn1]; ring
  have bh : (b:ℝ) = (n:ℝ)^2-1 := by dsimp [b]; push_cast [hsquare]; ring
  have budget : (S.card:ℝ)*(Real.log b-Real.log a) ≤ 4*(n:ℝ)/511 := by
    rw [ah,bh]
    exact log_budget hn' (by positivity) (by exact_mod_cast hc)
  let ordinary (d k : ℕ) : ℝ := if d ∣ k then (moebius d:ℝ)*(Real.log k-Real.log d) else 0
  let density (d k : ℕ) : ℝ := (moebius d:ℝ)/d*(Real.log k-Real.log d)
  let error (d : ℕ) : ℝ := ((moebius d:ℝ)*((b%d:ℕ):ℝ)/d-
      (moebius d:ℝ)*((a%d:ℕ):ℝ)/d)*(Real.log b-Real.log d)
  have per := sum_le_sum (s:=S) (fun d hd => divisor_rounding a b d ha hab (hsubset d hd).1)
  change (∑ _d ∈ S, -(Real.log b-Real.log a)) ≤
      ∑ d ∈ S, ((∑ k ∈ Ioc a b, ordinary d k)-
        (∑ k ∈ Ioc a b, density d k)+error d) at per
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_comm (s:=S) (t:=Ioc a b) (f:=ordinary),
    sum_comm (s:=S) (t:=Ioc a b) (f:=density)] at per
  have point : ∀ k ∈ Ioc a b, (25603:ℝ)/27500 ≤ ∑ d ∈ S, density d k := by
    intro k hk
    apply density_from_ramare mertens logarithmic n hn k
    exact sets.symm ▸ hk
  have mainlower := sum_le_sum point
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc] at mainlower
  have width : b-a = 2*n-2 := by omega
  have wr : ((b-a:ℕ):ℝ) = 2*(n:ℝ)-2 := by
    rw [width,Nat.cast_sub (by omega : 2 ≤ 2*n)]
    push_cast
    ring
  rw [wr] at mainlower
  have loss : (∑ d ∈ S, error d) ≤ (n:ℝ)/256 := tail_rounding_strong tail n hn ht
  change 11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo a (n^2), _
  rw [sets]
  calc
    _ ≤ ∑ k ∈ Ioc a b, ∑ d ∈ S, ordinary d k := by
      nlinarith only [per,budget,mainlower,loss,hn']
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      exact (divisor_cell k n (ha.trans ((mem_Ioc.mp hk).1))
        (by have := (mem_Ioc.mp hk).2; omega)).symm

end EndpointEstimates

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem shift_set_suffices (hyp : ∀ n : ℕ, 2^22400 ≤ n →
    let s := n.log2/10
    let K := s+1
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    let C (h : ℕ) : ℤ := ∑ b ∈ U, moebius (b+1)*moebius (b+h+1)
    ∃ (H : ℕ) (A : Finset ℕ), (∀ a ∈ A, a ≤ H) ∧ 2^28*K^4 ≤ A.card ∧
      2^40*K^3*H ≤ 2^s ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2^23*(K:ℤ)^3*C (Nat.dist a b) ≤ n) : H4 := by
  classical
  apply unweighted_deficit_suffices
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  have as_window (n m : ℕ) : middleValue n m =
      mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m) := by
    let l := leftEnd n m
    let r := rightEnd n m
    change (∑ d ∈ Ioc l r, moebius d) = ∑ j ∈ range (r-l), moebius (l+j+1)
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have m_bounds {n s m : ℕ} (hn : 0 < n) (upper : n < 2^(10*(s+1)))
      (hm : m ∈ cofactors n) :
      m ≤ 2^(9*(s+1)) ∧ rightEnd n m ≤ 2^(20*(s+1)) := by
    obtain ⟨⟨mp,mn⟩,small⟩ := (show (1 ≤ m ∧ m ≤ n) ∧ m^10 ≤ n^9 by
      simpa [cofactors] using hm)
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
      apply small.trans
      apply (Nat.pow_le_pow_left upper.le 9).trans_eq
      simp only [← pow_mul]
      congr 1
      omega
    · calc
        rightEnd n m ≤ n^2 := (Nat.div_le_self ..).trans (Nat.sub_le ..)
        _ ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left upper.le 2
        _ = _ := by rw [← pow_mul]; congr 1; omega

  have separated {n s : ℕ} (large : 96 ≤ s) (low : 2^(10*s) ≤ n)
      (upper : n < 2^(10*(s+1))) {u v : ℕ} (hu : u ∈ cofactors n) (uv : u < v) :
      rightEnd n v ≤ leftEnd n u := by
    have n4 : 4 ≤ n := (show 2^2 ≤ 2^(10*s) from Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have up := (m_bounds (by omega) upper hu).1
    have order : 4*u ≤ n := by
      calc
        _ ≤ 2^2*2^(9*(s+1)) := Nat.mul_le_mul_left 4 up
        _ = 2^(2+9*(s+1)) := (pow_add ..).symm
        _ ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have un := (mem_Icc.mp (mem_filter.mp hu).1).1
    have e : n-1+1=n := by omega
    have sq := congrArg (fun a : ℕ => a^2) e
    have x := Nat.mul_le_mul_right n order
    have width : (2*n)*u ≤ (n-1)^2 := by nlinarith only [x,sq,n4,e,sq_nonneg (n-1:ℤ)]
    dsimp only [rightEnd, leftEnd]
    apply le_trans _ (le_max_left _ _)
    apply (Nat.div_le_div_right _).trans (right_le_left un uv width)
    nlinarith only [sq,e, Nat.sub_le (n^2) 1]

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  have neg_card_bound {n s : ℕ} (hn : 1 ≤ n) (hi : n < 2^(10*(s+1)))
      {I : Finset ℕ} (sub : I ⊆ cofactors n) : I.card ≤ 512*2^(9*s) := by
    let K := s+1
    let P := 2^(9*s)
    have eqQ : 2^(9*K) = 512*P := by
      dsimp [K,P]
      rw [Nat.mul_add,pow_add]
      ring
    change I.card ≤ 512*P
    rw [← eqQ]
    have inc : I ⊆ Icc 1 (2^(9*K)) := by
        intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (sub hm)).1).1,(m_bounds hn hi (sub hm)).1⟩
    simpa [Nat.card_Icc] using card_le_card inc

  let corr (U : Finset ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ := ∑ b ∈ U, f b * f (b+h)

  have translate (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (l m) (r m)))
      (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (u h : ℕ) :
      let U := I.biUnion (fun m => Ico (l m) (r m))
      (∑ b ∈ U, f (b+u)*f (b+u+h)) ≤ corr U f h + 2*(I.card:ℤ)*u := by
    let g := fun x => f x*f (x+h)
    have hg (b : ℕ) : |g b| ≤ 1 := by
      dsimp [g]
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hf b) (hf (b+h)) (abs_nonneg _) zero_le_one
    have one (m : ℕ) : (∑ b ∈ Ico (l m) (r m), g (b+u)) ≤
        (∑ b ∈ Ico (l m) (r m), g b)+2*u := by
      rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
      have b := translate_bound g hg (l m) (r m-l m) u
      linarith only [(le_abs_self _).trans b]
    have all := sum_le_sum (s := I) (fun m _ => one m)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at all
    dsimp only [corr]
    rw [sum_biUnion disj,sum_biUnion disj]
    simpa [g,mul_left_comm,mul_comm,mul_assoc] using all

  let sites (n : ℕ) := (cofactors n).biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
  have disjoint_sites {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) {I : Finset ℕ} (sub : I ⊆ cofactors n) :
      (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (leftEnd n m) (rightEnd n m)) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro b bu bv
    obtain ⟨lu,ru⟩ := mem_Ico.mp bu
    obtain ⟨lv,rv⟩ := mem_Ico.mp bv
    rcases lt_or_gt_of_ne ne with h|h
    · have := separated hs lo hi (sub hu) h
      omega
    · have := separated hs lo hi (sub hv) h
      omega

  have sites_card {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) : ((sites n).card:ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    dsimp only [sites]
    rw [card_biUnion (disjoint_sites hs lo hi Subset.rfl)]
    simp_rw [Nat.card_Ico]
    exact length_sum hn hi Subset.rfl

  let shifted (A : Finset ℕ) (f : ℕ → ℤ) (b : ℕ) : ℤ := ∑ j ∈ A, f (b+j)

  have smooth (A : Finset ℕ) (H : ℕ) (cap : ∀ a ∈ A, a ≤ H)
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (l r : ℕ) :
      |(∑ b ∈ Ico l r, shifted A f b)-(A.card:ℤ)*window f (r-l) l| ≤
        2*(H:ℤ)*A.card := by
    rw [sum_Ico_eq_sum_range]
    dsimp only [shifted,window]
    rw [sum_comm, show (A.card:ℤ)*(∑ j ∈ range (r-l),f (l+j)) =
        ∑ _a ∈ A, ∑ j ∈ range (r-l), f (l+j) by simp, ←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have each (a : ℕ) (ha : a ∈ A) := (translate_bound f hf l (r-l) a).trans
      (show 2*(a:ℤ) ≤ 2*(H:ℤ) by exact_mod_cast Nat.mul_le_mul_left 2 (cap a ha))
    simpa [mul_comm] using (sum_le_sum each)

  have signed_family (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun q => Ico (l q) (r q)))
      (A : Finset ℕ) (H : ℕ) (cap : ∀ a ∈ A, a ≤ H)
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) :
      (A.card:ℤ)*(∑ q ∈ I, -window f (r q-l q) (l q)) ≤
        2*(I.card:ℤ)*H*A.card +
          ∑ b ∈ I.biUnion (fun q => Ico (l q) (r q)), -shifted A f b := by
    rw [sum_biUnion disj,mul_sum]
    have each (q : ℕ) : (A.card:ℤ)*(-window f (r q-l q) (l q)) ≤
        2*(H:ℤ)*A.card + ∑ b ∈ Ico (l q) (r q), -shifted A f b := by
      rw [sum_neg_distrib,mul_neg]
      have s := (le_abs_self _).trans (smooth A H cap f hf (l q) (r q))
      linarith
    have z := sum_le_sum (s:=I) (fun q _ => each q)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at z
    apply z.trans_eq
    ring

  have translated_pair (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (l m) (r m)))
      (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) {a b H : ℕ} (ha : a ≤ H) (hb : b ≤ H) :
      let U := I.biUnion (fun m => Ico (l m) (r m))
      (∑ x ∈ U, f (x+a)*f (x+b)) ≤ corr U f (Nat.dist a b)+2*(I.card:ℤ)*H := by
    let U := I.biUnion (fun m => Ico (l m) (r m))
    have forward (u v : ℕ) (h : u ≤ v) (uh : u ≤ H) :
        (∑ x ∈ U, f (x+u)*f (x+v)) ≤ corr U f (v-u)+2*(I.card:ℤ)*H := by
      have z := translate I l r disj f hf u (v-u)
      have eq (x : ℕ) : x+u+(v-u)=x+v := by omega
      simp only [eq] at z
      exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (show (u:ℤ) ≤ H by exact_mod_cast uh) (by positivity)) _)
    rcases le_total a b with h|h
    · simpa [Nat.dist_eq_sub_of_le h] using forward a b h ha
    · simpa only [mul_comm (f (_+b)),Nat.dist_comm a b,Nat.dist_eq_sub_of_le h] using forward b a h hb

  have energy_if_all_good (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (l m) (r m)))
      (A : Finset ℕ) (H : ℕ) (cap : ∀ a ∈ A, a ≤ H)
      (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1)
      (B : ℝ) (hB : 0 ≤ B)
      (good : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        (corr (I.biUnion (fun m => Ico (l m) (r m))) f (Nat.dist a b):ℝ) ≤ B) :
      let U := I.biUnion (fun m => Ico (l m) (r m))
      (∑ x ∈ U, (shifted A f x:ℝ)^2) ≤
        (A.card:ℝ)*U.card+(A.card:ℝ)^2*(B+2*(I.card:ℝ)*H) := by
    classical
    let U := I.biUnion (fun m => Ico (l m) (r m))
    let C := B+2*(I.card:ℝ)*H
    have cz : 0 ≤ C := by dsimp [C]; positivity
    let P := fun a b : ℕ => ∑ x ∈ U, (f (x+a):ℝ)*(f (x+b):ℝ)
    have row (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
        P a b ≤ C + if a=b then (U.card:ℝ) else 0 := by
      by_cases eq : a=b
      · subst b
        rw [if_pos rfl]
        have each (x : ℕ) : f (x+a)*f (x+a) ≤ 1 := by
          have lo := (abs_le.mp (hf (x+a))).1
          have up := (abs_le.mp (hf (x+a))).2
          nlinarith only [mul_nonneg (by omega : 0 ≤ 1+f (x+a)) (by omega : 0 ≤ 1-f (x+a))]
        have z := sum_le_sum (s:=U) (fun x _ => each x)
        simp only [sum_const,nsmul_eq_mul,mul_one] at z
        have z' : P a a ≤ U.card := by dsimp [P]; exact_mod_cast z
        linarith
      · rw [if_neg eq,add_zero]
        have z := translated_pair I l r disj f hf (cap a ha) (cap b hb)
        have u : P a b ≤ (corr U f (Nat.dist a b):ℝ)+2*(I.card:ℝ)*H := by
          dsimp [P,U]; exact_mod_cast z
        exact u.trans (add_le_add_left (good a ha b hb eq) _)
    have rr := sum_le_sum (s:=A) (fun a ha => sum_le_sum (s:=A) (row a ha))
    have expand : (∑ x ∈ U, (shifted A f x:ℝ)^2) = ∑ a ∈ A, ∑ b ∈ A, P a b := by
      dsimp [shifted,P]
      simp only [Int.cast_sum,pow_two,sum_mul,mul_sum]
      rw [sum_comm (s:=U) (t:=A)]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp only [mul_comm]
    change (∑ x ∈ U, (shifted A f x:ℝ)^2) ≤ (A.card:ℝ)*U.card+(A.card:ℝ)^2*C
    rw [expand]
    apply rr.trans_eq
    simp [sum_add_distrib,Finset.sum_ite_eq,pow_two]
    ring

  have variable_edge {n s T : ℕ} (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) (short : 2^40*(s+1)^3*T ≤ 2^s) :
      2^31*(cofactors n).card*(s+1)^3*T ≤ n := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have cap := neg_card_bound hn hi (I := cofactors n) Subset.rfl
    calc
      _ ≤ 2^31*(512*2^(9*s))*(s+1)^3*T :=
        Nat.mul_le_mul_right T (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
      _ = 2^(9*s)*(2^40*(s+1)^3*T) := by ring
      _ ≤ 2^(9*s)*2^s := Nat.mul_le_mul_left _ short
      _ = 2^(10*s) := by rw [← pow_add]; congr 1; omega
      _ ≤ n := lo

  let setEnergy (n : ℕ) (A : Finset ℕ) : ℝ :=
    ∑ b ∈ sites n, (shifted A (fun i => moebius (i+1)) b:ℝ)^2

  have shift_charge {n K T H Q D E V : ℝ} (hn : 0 ≤ n) (hk : 0 < K) (ht : 0 < T)
      (raw : T*D ≤ 2*Q*H*T+V)
      (edgeCost : 1024*Q*K*H ≤ n)
      (normal : 1048576*K^3*E ≤ n*T^2)
      (young : 8192*K^2*T*V ≤ 40*n*K*T^2+16777216*K^4*E) :
      40*K*D ≤ n := by
    have a := mul_le_mul_of_nonneg_left raw (show 0 ≤ 8192*K^2*T by positivity)
    have b := mul_le_mul_of_nonneg_right edgeCost (show 0 ≤ K*T^2 by positivity)
    have c := mul_le_mul_of_nonneg_right normal hk.le
    have nn : 0 ≤ n*K*T^2 := by positivity
    apply le_of_mul_le_mul_right (a := K*T^2) _ (by positivity)
    nlinarith only [a,b,c,young,nn]

  have mass_of_set_energy {n s H : ℕ} (A : Finset ℕ) (cap : ∀ a ∈ A, a≤H) (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (hT : 0 < A.card) (edgeBound : 2^31*(cofactors n).card*(s+1)^3*H ≤ n)
      (normal : 1048576*((s+1:ℕ):ℝ)^3*setEnergy n A ≤ (n:ℝ)*(A.card:ℝ)^2) :
      40*((s+1:ℕ):ℝ)*((∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), -middleValue n m : ℤ):ℝ) ≤ n := by
    classical
    let K := s+1
    let T := A.card
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let U := I.biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
    let W := fun b => (shifted A (fun i => moebius (i+1)) b:ℝ)
    have sub : I ⊆ cofactors n := filter_subset ..
    have inc : U ⊆ sites n := by
      intro b hb
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨m,sub hm,hb⟩
    have uc : (U.card:ℝ) ≤ 40*(n:ℝ)*K :=
      (show (U.card:ℝ) ≤ (sites n).card by exact_mod_cast card_le_card inc).trans
        (by simpa [K] using sites_card (by omega) lo hi)
    have qe : 1024*I.card*K*H ≤ n := by
      have k3 : K ≤ K^3 := by
        simpa using Nat.pow_le_pow_right (n:=K) (by dsimp [K]; omega) (show 1 ≤ 3 by decide)
      exact (Nat.mul_le_mul_right H (Nat.mul_le_mul
        (Nat.mul_le_mul (by decide : 1024 ≤ 2^31) (card_le_card sub)) k3)).trans edgeBound
    have sg := signed_family I (leftEnd n) (rightEnd n)
      (disjoint_sites (by omega) lo hi sub) A H cap _ abs_mobius
    change (T:ℤ)*(∑ m ∈ I, -mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m)) ≤
      2*(I.card:ℤ)*H*T+∑ b ∈ U, -shifted A (fun i => moebius (i+1)) b at sg
    simp_rw [← as_window] at sg
    have point (b : ℕ) : 8192*(K:ℝ)^2*T*(-W b) ≤ (T:ℝ)^2+16777216*(K:ℝ)^4*(W b)^2 := by
      nlinarith only [sq_nonneg ((T:ℝ)+4096*(K:ℝ)^2*W b)]
    have y := sum_le_sum (s := U) (fun b _ => point b)
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at y
    have e : ∑ b ∈ U, (W b)^2 ≤ setEnergy n A :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _)
    refine shift_charge (n := (n:ℝ)) (K := (K:ℝ)) (H := (H:ℝ)) (Q := (I.card:ℝ)) (T := (T:ℝ)) (E := setEnergy n A) (V := ∑ b ∈ U, -W b) (by positivity) (by dsimp [K]; positivity) (by exact_mod_cast hT) ?_ ?_ normal ?_
    · dsimp [W]; exact_mod_cast sg
    · exact_mod_cast qe
    · have h := mul_le_mul_of_nonneg_right uc (sq_nonneg (T:ℝ))
      have j := mul_le_mul_of_nonneg_left e (show 0 ≤ 16777216*(K:ℝ)^4 by positivity)
      linarith only [y,h,j]

  intro n large
  obtain ⟨H,A,reach,many,short,noBad⟩ := hyp n large
  let s := n.log2/10
  let K := s+1
  let T := A.card
  let Q := (cofactors n).card
  let B := (n:ℝ)/(2^23*(K:ℝ)^3)
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  have edgeBound := variable_edge lo hi short
  have ed : 2147483648*(Q:ℝ)*(K:ℝ)^3*H ≤ n := by exact_mod_cast edgeBound
  have dg : 268435456*(K:ℝ)^4 ≤ T := by exact_mod_cast many
  have tc : 0 < A.card := lt_of_lt_of_le (by positivity) many
  have ep : 0 < (2:ℝ)^23*(K:ℝ)^3 := by dsimp [K]; positivity
  have bEq : (2:ℝ)^23*(K:ℝ)^3*B = n := mul_div_cancel₀ _ ep.ne'
  have good (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (ne : a≠b) :
      (corr (sites n) (fun i => moebius (i+1)) (Nat.dist a b):ℝ) ≤ B := by
    apply (le_div_iff₀ ep).mpr
    rw [mul_comm]
    exact_mod_cast noBad a ha b hb ne
  have upper := energy_if_all_good (cofactors n) (leftEnd n) (rightEnd n)
    (disjoint_sites (by omega) lo hi Subset.rfl) A H reach _ abs_mobius B
    (div_nonneg (Nat.cast_nonneg _) ep.le) good
  change setEnergy n A ≤ (T:ℝ)*(sites n).card+(T:ℝ)^2*(B+2*(Q:ℝ)*H) at upper
  have sc : ((sites n).card:ℝ) ≤ 40*(n:ℝ)*K := by simpa [K] using sites_card (by omega) lo hi
  have normal : 1048576*(K:ℝ)^3*setEnergy n A ≤ (n:ℝ)*(T:ℝ)^2 := by
    have u := mul_le_mul_of_nonneg_left upper (show 0 ≤ 1048576*(K:ℝ)^3 by positivity)
    have c := mul_le_mul_of_nonneg_right sc (show 0 ≤ (K:ℝ)^3*T by positivity)
    have d := mul_le_mul_of_nonneg_right dg (show 0 ≤ (n:ℝ)*T by positivity)
    have e := mul_le_mul_of_nonneg_right ed (sq_nonneg (T:ℝ))
    have v := congrArg (fun x : ℝ => x*(T:ℝ)^2) bEq
    nlinarith only [u,c,d,e,v,show 0 ≤ (n:ℝ)*(T:ℝ)^2 by positivity]
  have mass := mass_of_set_energy A reach hs lo hi tc edgeBound normal
  exact mass

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem one_modulus_suffices (hyp : ∀ n : ℕ, 2^22400 ≤ n →
    let s := n.log2/10
    let K := s+1
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    let C (h : ℕ) : ℤ := ∑ b ∈ U, moebius (b+1)*moebius (b+h+1)
    ∃ q : ℕ, 0 < q ∧ 2^68*K^7*q ≤ 2^s ∧
      ∀ j : ℕ, 0 < j → j < 2^28*K^4 → 2^23*(K:ℤ)^3*C (q*j) ≤ n) : H4 := by
  apply shift_set_suffices
  intro n large
  obtain ⟨q,pos,short,good⟩ := hyp n large
  let s := n.log2/10
  let K := s+1
  let M := 2^28*K^4
  let A := (range M).image (fun j => q*j)
  have size : A.card=M := by
    rw [show A=(range M).image (fun j => q*j) by rfl,
      card_image_of_injective _ (show Function.Injective (fun j : ℕ => q*j) from
        fun x y e => Nat.eq_of_mul_eq_mul_left pos e),card_range]
  have reach (a : ℕ) (ha : a∈A) : a ≤ q*M := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact Nat.mul_le_mul_left _ (mem_range.mp hi).le
  have allowed : 2^40*K^3*(q*M) ≤ 2^s := by
    calc
      _ = 2^68*K^7*q := by dsimp [M]; ring
      _ ≤ _ := short
  refine ⟨q*M,A,reach,?_,allowed,?_⟩
  · change 2^28*K^4 ≤ A.card
    rw [size]
  · intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    rw [Nat.dist_mul_left]
    have il := mem_range.mp hi
    have kl := mem_range.mp hk
    have neq : i≠k := fun e => ne (congrArg (fun j => q*j) e)
    exact good _ (by unfold Nat.dist; omega) (by change Nat.dist i k < M; unfold Nat.dist; omega)

namespace DivisorSpectrum
open ZMod Complex
open scoped ComplexConjugate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem band_energy {N n T K : ℕ} [NeZero N] (np : 0<n) (kp : 0<K) (tp : 0<T)
    (leN : T≤N) (S : Finset (ZMod N)) (sc : (S.card:ℝ) ≤ 40*(n:ℝ)*K)
    (f : ZMod N → ℂ) (bnd : ∀ x, ‖f x‖≤1) (off : ∀ x∉S, f x=0)
    (ordinary : ∀ k : ZMod N, N/(2^36*n*K^5) ≤ min k.val (N-k.val) →
      (T:ℝ)*4*((min k.val (N-k.val):ℕ):ℝ)/(N:ℝ) < 2^15*(K:ℝ)^2 →
      ‖dft f k‖^2 ≤ (n:ℝ)*T/(2^22*(K:ℝ)^3)) :
    2^20*(K:ℝ)^3*(∑ x : ZMod N, ‖∑ j ∈ range T, f (x+j)‖^2) ≤ (n:ℝ)*T^2 := by
  classical
  have conj_char (j : ZMod N) : conj (stdAddChar j) = stdAddChar (-j) := by
    rw [AddChar.map_neg_eq_inv, stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

  have dual (f g : ZMod N → ℂ) :
      (∑ k, dft f k*g k) = ∑ j, f j*dft g j := by
    simp only [dft_apply, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [mul_comm k j]
    ring

  have dft_conj (f : ZMod N → ℂ) (j : ZMod N) :
      dft (fun k => conj (f k)) j = conj (dft f (-j)) := by
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul,conj_char,mul_neg,neg_neg]

  have parseval (f : ZMod N → ℂ) : (∑ k, ‖dft f k‖^2) = (N:ℝ)*∑ x, ‖f x‖^2 := by
    have h (j : ZMod N) : dft (fun k => conj (dft f k)) j = (N:ℂ)*conj (f j) := by
      rw [dft_conj, dft_dft]; simp
    have z := dual f (fun k => conj (dft f k))
    simp only [h] at z
    have z' : (∑ k, dft f k*conj (dft f k)) = (N:ℂ)*∑ j, f j*conj (f j) := by
      rw [z, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp only [Complex.mul_conj, ←Complex.sq_norm] at z'
    exact_mod_cast z'

  let kernel (T : ℕ) (k : ZMod N) : ℂ :=
    ∑ j ∈ range T, stdAddChar ((j:ZMod N)*k)

  let sliding (f : ZMod N → ℂ) (T : ℕ) (x : ZMod N) : ℂ :=
    ∑ j ∈ range T, f (x+j)

  have translated (f : ZMod N → ℂ) (a k : ZMod N) :
      dft (fun x => f (x+a)) k = stdAddChar (a*k)*dft f k := by
    simp only [dft_apply,smul_eq_mul,mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    simp only [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring

  have sliding_transform (f : ZMod N → ℂ) (T : ℕ) (k : ZMod N) :
      dft (sliding f T) k = kernel T k * dft f k := by
    calc
      _ = ∑ j ∈ range T, dft (fun x : ZMod N => f (x+j)) k := by
        simp only [dft_apply,smul_eq_mul,sliding,mul_sum]
        rw [sum_comm]
      _ = _ := by simp only [translated,kernel,sum_mul]

  have sliding_energy (f : ZMod N → ℂ) (T : ℕ) :
      (N:ℝ)*(∑ x, ‖sliding f T x‖^2) = ∑ k, ‖kernel T k‖^2*‖dft f k‖^2 := by
    rw [←parseval]
    simp only [sliding_transform,norm_mul,mul_pow]

  have char_norm (k : ZMod N) : ‖stdAddChar k‖ = 1 := Circle.norm_coe _

  have kernel_norm_le (T : ℕ) (k : ZMod N) : ‖kernel T k‖ ≤ T := by
    apply (norm_sum_le _ _).trans
    simp

  have kernel_chord (T : ℕ) (k : ZMod N) :
      ‖kernel T k‖*‖stdAddChar k-1‖ ≤ 2 := by
    have step (j : ℕ) : stdAddChar ((j:ZMod N)*k) = stdAddChar k^j := by
      rw [← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
    have z := congrArg norm (geom_sum_mul (stdAddChar k) T)
    rw [norm_mul] at z
    simp only [kernel,step]
    rw [z]
    exact (norm_sub_le ..).trans (by norm_num [norm_pow])

  have nat_inj_on {A : Finset ℕ} (small : ∀ j∈A, j<N) :
      Set.InjOn (fun j : ℕ => (j:ZMod N)) A := by
    intro i hi j hj e
    simpa only [val_natCast_of_lt (small i hi),val_natCast_of_lt (small j hj)] using congrArg ZMod.val e

  have kernel_total {T : ℕ} (leN : T≤N) : (∑ k : ZMod N, ‖kernel T k‖^2) = (N:ℝ)*T := by
    classical
    let toZ := fun j : ℕ => -(j:ZMod N)
    let S := (range T).image toZ
    let f := fun x : ZMod N => if x∈S then (1:ℂ) else 0
    have inj : Set.InjOn toZ (range T) := by
      intro i hi j hj h
      exact nat_inj_on (A:=range T) (fun _ hm => (mem_range.mp hm).trans_le leN) hi hj (neg_inj.mp h)
    have card : S.card=T := (card_image_of_injOn inj).trans (card_range _)
    have transform (k : ZMod N) : dft f k = kernel T k := by
      simp only [dft_apply, smul_eq_mul, f,mul_ite,mul_one,mul_zero,←sum_filter]
      rw [show (univ.filter (fun x : ZMod N => x∈S))=S by ext; simp]
      dsimp only [S]
      rw [sum_image inj]
      simp only [toZ,neg_mul,neg_neg,kernel]
    have total := parseval f
    simp_rw [transform] at total
    rw [total]
    congr 1
    simp [f,apply_ite,card]

  have support_bounds (S : Finset (ZMod N)) (f : ZMod N → ℂ)
      (bounded : ∀ x, ‖f x‖ ≤ 1) (off : ∀ x∉S, f x=0) :
      (∀ k, ‖dft f k‖ ≤ S.card) ∧ (∑ k, ‖dft f k‖^2) ≤ (N:ℝ)*S.card := by
    classical
    have l1 (x : ZMod N) : ‖f x‖ ≤ if x∈S then (1:ℝ) else 0 := by
      split_ifs with hx
      · exact bounded x
      · simp [off x hx]
    have l2 (x : ZMod N) : ‖f x‖^2 ≤ if x∈S then (1:ℝ) else 0 := by
      split_ifs with hx
      · simpa using pow_le_pow_left₀ (norm_nonneg _) (bounded x) 2
      · simp [off x hx]
    constructor
    · intro k
      apply (norm_sum_le _ _).trans
      simp only [smul_eq_mul,norm_mul,char_norm,one_mul]
      simpa using sum_le_sum (s:=univ) (fun x _ => l1 x)
    · rw [parseval]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      simpa using sum_le_sum (s:=univ) (fun x _ => l2 x)

  let central (J : ℕ) : Finset (ZMod N) :=
    (range J).image (fun j : ℕ => (j:ZMod N)) ∪ (range J).image (fun j : ℕ => -(j:ZMod N))

  have central_size (J : ℕ) : (central J).card ≤ 2*J := by
    apply (card_union_le ..).trans
    have q := Nat.add_le_add (card_image_le (f:=fun j : ℕ => (j:ZMod N)) (s:=range J))
      (card_image_le (f:=fun j : ℕ => -(j:ZMod N)) (s:=range J))
    simpa only [card_range,two_mul] using q

  let binDistance (k : ZMod N) := min k.val (N-k.val)

  have away {k : ZMod N} {J : ℕ} (notCentral : k∉central J) : J ≤ binDistance k := by
    apply le_min
    · by_contra! low
      exact notCentral (mem_union_left _ (mem_image.mpr ⟨k.val,mem_range.mpr low,k.natCast_zmod_val⟩))
    · by_contra! low
      apply notCentral
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨N-k.val,mem_range.mpr low,?_⟩
      rw [Nat.cast_sub k.val_lt.le,ZMod.natCast_self,zero_sub,neg_neg,k.natCast_zmod_val]

  have chord_lower (k : ZMod N) : 4*((binDistance k:ℕ):ℝ)/(N:ℝ) ≤ ‖stdAddChar k-1‖ := by
    let turn (a : ℝ) : ℂ := Complex.exp (((2*a:ℝ):ℂ)*Complex.I)
    have turn_square : ∀ a : ℝ, normSq (turn a-1) = 4*(Real.sin a)^2 := EndpointEstimates.turn_square
    let u := (k.val:ℝ)/(N:ℝ)
    let d := ((binDistance k:ℕ):ℝ)/(N:ℝ)
    have pp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have du : d ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left k.val (N-k.val))) pp.le
    have dr : d ≤ 1-u := by
      have h : ((binDistance k:ℕ):ℝ) ≤ (N:ℝ)-(k.val:ℝ) := by
        rw [← Nat.cast_sub k.val_lt.le]; exact_mod_cast min_le_right k.val (N-k.val)
      dsimp only [d,u]
      apply (le_sub_iff_add_le).mpr
      rw [←add_div,div_le_one pp]
      linarith
    have dn : 0≤d := by dsimp [d]; positivity
    have sn := EndpointEstimates.sine_floor dn (mul_le_mul_of_nonneg_left du Real.pi_pos.le)
      (mul_le_mul_of_nonneg_left (by linarith : u≤1-d) Real.pi_pos.le)
    have e : stdAddChar k = turn (Real.pi*u) := by
      have old := stdAddChar_coe (N:=N) (k.val:ℤ)
      rw [Int.cast_natCast,ZMod.natCast_zmod_val] at old
      rw [old]; dsimp only [turn]
      congr 1
      dsimp only [u]
      push_cast
      ring
    have sq := turn_square (Real.pi*u)
    rw [normSq_eq_norm_sq,← e] at sq
    have sl := pow_le_pow_left₀ (show 0≤2*d by positivity) sn 2
    change 4*((binDistance k:ℕ):ℝ)/(N:ℝ) ≤ _
    have t : 4*((binDistance k:ℕ):ℝ)/(N:ℝ) = 4*d := by dsimp only [d]; ring
    rw [t]
    nlinarith only [sq,sl,norm_nonneg (stdAddChar k-1),dn]

  have split_energy (low : Finset (ZMod N))
      (far : ZMod N → Prop) (w v : ZMod N → ℝ) (U V W Z : ℝ)
      (wn : ∀ k, 0≤w k) (vn : ∀ k, 0≤v k) (un : 0≤U) (v0 : 0≤V) (w0 : 0≤W) (z0 : 0≤Z)
      (capW : ∀ k, w k≤U) (capV : ∀ k, v k≤V)
      (outer : ∀ k, far k → w k ≤ W) (ordinary : ∀ k∉low, ¬far k → v k ≤ Z) :
      (∑ k, w k * v k) ≤ low.card*(U*V)+W*(∑ k, v k)+Z*(∑ k,w k) := by
    classical
    have row (k : ZMod N) : w k*v k ≤ (if k∈low then U*V else 0)+W*v k+Z*w k := by
      have nw := mul_nonneg w0 (vn k)
      have nz := mul_nonneg z0 (wn k)
      by_cases lo : k∈low
      · rw [if_pos lo]; linarith only [nw,nz,mul_le_mul (capW k) (capV k) (vn k) un]
      · rw [if_neg lo,zero_add]
        by_cases h : far k
        · linarith only [nz,mul_le_mul_of_nonneg_right (outer k h) (vn k)]
        · nlinarith only [nw,mul_le_mul_of_nonneg_left (ordinary k lo h) (wn k)]
    have a := sum_le_sum (s:=univ) (fun k _ => row k)
    simpa only [sum_add_distrib,←sum_filter,←mul_sum,sum_const,nsmul_eq_mul,
      filter_mem_eq_inter,univ_inter,mul_left_comm] using a

  have budget {n K T P J : ℝ} (hn : 0<n) (hk : 0<K) (ht : 0≤T) (hp : 0≤P)
      (central : 2^35*n*K^5*J ≤ P) (jn : 0≤J) :
      J*(T^2*(40*n*K)^2)+(T^2/(2^28*K^4))*(P*(40*n*K))+
        (n*T/(2^22*K^3))*(P*T) ≤ P*n*T^2/(2^20*K^3) := by
    have nn : 0 ≤ J*n^2*K^5*T^2 := by positivity
    have first : J*(T^2*(40*n*K)^2) ≤ P*n*T^2/(2^23*K^3) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have z := mul_le_mul_of_nonneg_right central (show 0≤n*T^2 by positivity)
      nlinarith only [nn,z]
    have tail : P*n*T^2/(2^23*K^3)+(T^2/(2^28*K^4))*(P*(40*n*K))+
        (n*T/(2^22*K^3))*(P*T) ≤ P*n*T^2/(2^20*K^3) := by
      field_simp
      nlinarith only [show 0≤P*T^2 by positivity]
    linarith only [first,tail]

  have small_kernel_of_far {T K : ℝ} (ht : 0≤T) (hk : 0<K) {a c : ℝ}
      (an : 0≤a) (geom : a*c≤2) (far : 2^15*K^2≤T*c) : a^2 ≤ T^2/(2^28*K^4) := by
    have u := mul_le_mul_of_nonneg_right far an
    have v := mul_le_mul_of_nonneg_left geom ht
    have main : 2^14*K^2*a ≤ T := by nlinarith only [u,v]
    have sq := pow_le_pow_left₀ (show 0≤2^14*K^2*a by positivity) main 2
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq]

  let J := N/(2^36*n*K^5)
  let C := central J
  let w := fun k : ZMod N => ‖kernel T k‖^2
  let v := fun k : ZMod N => ‖dft f k‖^2
  let hiFreq := fun k : ZMod N => (2:ℝ)^15*(K:ℝ)^2 ≤ T*‖stdAddChar k-1‖
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have pr : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  obtain ⟨vmax,vsum⟩ := support_bounds S f bnd off
  have vn (k : ZMod N) : 0≤v k := sq_nonneg _
  have wn (k : ZMod N) : 0≤w k := sq_nonneg _
  have vmax' (k : ZMod N) : v k≤(40*(n:ℝ)*K)^2 := pow_le_pow_left₀ (norm_nonneg _) ((vmax k).trans sc) 2
  have wmax (k : ZMod N) : w k ≤ (T:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (kernel_norm_le T k) 2
  have outer (k : ZMod N) (h : hiFreq k) : w k≤(T:ℝ)^2/(2^28*(K:ℝ)^4) :=
    small_kernel_of_far tr.le kr (norm_nonneg _) (kernel_chord T k) h
  have ws : (∑ k,w k)=(N:ℝ)*T := kernel_total leN
  have vs : (∑ k,v k)≤(N:ℝ)*(40*n*K) := vsum.trans (mul_le_mul_of_nonneg_left sc pr.le)
  have count : 2^35*(n:ℝ)*(K:ℝ)^5*(C.card:ℝ)≤N := by
    have d : J*(2^36*n*K^5) ≤ N := Nat.div_mul_le_self .. 
    have a := Nat.mul_le_mul_left (2^35*n*K^5) (central_size J)
    have b : 2^35*n*K^5*C.card ≤ N := by
      apply a.trans
      calc
        2^35*n*K^5*(2*J) = J*(2^36*n*K^5) := by ring
        _ ≤ N := d
    exact_mod_cast b
  have row := split_energy C hiFreq w v ((T:ℝ)^2) ((40*(n:ℝ)*K)^2)
    ((T:ℝ)^2/(2^28*(K:ℝ)^4)) ((n:ℝ)*T/(2^22*(K:ℝ)^3))
    wn vn (sq_nonneg _) (sq_nonneg _) (by positivity) (by positivity) wmax vmax' outer (by
      intro k notC notF
      apply ordinary k (away notC)
      have u := mul_le_mul_of_nonneg_left (chord_lower k) tr.le
      calc
        _ = (T:ℝ)*(4*(binDistance k:ℕ)/(N:ℝ)) := by ring
        _ ≤ _ := u
        _ < _ := lt_of_not_ge notF)
  rw [ws] at row
  have vb := mul_le_mul_of_nonneg_left vs (show 0≤(T:ℝ)^2/(2^28*(K:ℝ)^4) by positivity)
  have b := budget nr kr tr.le pr.le count (Nat.cast_nonneg C.card)
  have main : ∑ k,w k*v k ≤ (N:ℝ)*n*T^2/(2^20*(K:ℝ)^3) := by linarith only [row,vb,b]
  rw [←sliding_energy] at main
  have h := (le_div_iff₀ (show 0<(2:ℝ)^20*(K:ℝ)^3 by positivity)).mp main
  apply le_of_mul_le_mul_left (a := (N:ℝ)) _ pr
  change (N:ℝ)*(2^20*(K:ℝ)^3*(∑ x : ZMod N, ‖sliding f T x‖^2)) ≤ (N:ℝ)*((n:ℝ)*T^2)
  nlinarith only [h]

end DivisorSpectrum

open ZMod in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem frequency_band_suffices (hyp : ∀ n : ℕ, 2^22400 ≤ n →
    let s := n.log2/10
    let K := s+1
    let P := n^2+1
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    ∃ T : ℕ, 0<T ∧ 2^40*K^3*T≤2^s ∧ ∀ k : ZMod P, P/(2^36*n*K^5) ≤ min k.val (P-k.val) →
      (T:ℝ)*4*((min k.val (P-k.val):ℕ):ℝ)/(P:ℝ) < 2^15*(K:ℝ)^2 →
      ‖∑ b ∈ U, stdAddChar (-((b:ZMod P)*k))*(moebius (b+1):ℂ)‖^2 ≤ (n:ℝ)*T/(2^22*(K:ℝ)^3)) : H4 := by
  classical
  apply unweighted_deficit_suffices
  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  have smooth (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (l r T : ℕ) :
      |(∑ b ∈ Ico l r, window f T b) - (T:ℤ)*window f (r-l) l| ≤ 2*(T:ℤ)^2 := by
    rw [sum_Ico_eq_sum_range]
    dsimp only [window]
    rw [sum_comm]
    exact weighted_shifts f hf l (r-l) T

  have signed_family (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun q => Ico (l q) (r q)))
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (T : ℕ) :
      (T:ℤ)*(∑ q ∈ I, -window f (r q-l q) (l q)) ≤
        2*(I.card:ℤ)*(T:ℤ)^2 +
          ∑ b ∈ I.biUnion (fun q => Ico (l q) (r q)), -window f T b := by
    rw [sum_biUnion disj, mul_sum]
    have each (q : ℕ) : (T:ℤ)*(-window f (r q-l q) (l q)) ≤
        2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b := by
      rw [sum_neg_distrib, mul_neg]
      have s := (le_abs_self _).trans (smooth f hf (l q) (r q) T)
      linarith
    have all := sum_le_sum (s := I) (fun q _ => each q)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using
      (show (∑ q ∈ I, (T:ℤ)*(-window f (r q-l q) (l q))) ≤
        ∑ q ∈ I, (2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b) from all) |>.trans_eq (by
          simp [sum_add_distrib]; ring)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  have as_window (n m : ℕ) : middleValue n m =
      mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m) := by
    let l := leftEnd n m
    let r := rightEnd n m
    change (∑ d ∈ Ioc l r, moebius d) = ∑ j ∈ range (r-l), moebius (l+j+1)
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have m_bounds {n s m : ℕ} (hn : 0 < n) (upper : n < 2^(10*(s+1)))
      (hm : m ∈ cofactors n) :
      m ≤ 2^(9*(s+1)) ∧ rightEnd n m ≤ 2^(20*(s+1)) := by
    obtain ⟨⟨mp,mn⟩,small⟩ := (show (1 ≤ m ∧ m ≤ n) ∧ m^10 ≤ n^9 by
      simpa [cofactors] using hm)
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
      apply small.trans
      apply (Nat.pow_le_pow_left upper.le 9).trans_eq
      simp only [← pow_mul]
      congr 1
      omega
    · calc
        rightEnd n m ≤ n^2 := (Nat.div_le_self ..).trans (Nat.sub_le ..)
        _ ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left upper.le 2
        _ = _ := by rw [← pow_mul]; congr 1; omega

  have separated {n s : ℕ} (large : 96 ≤ s) (low : 2^(10*s) ≤ n)
      (upper : n < 2^(10*(s+1))) {u v : ℕ} (hu : u ∈ cofactors n) (uv : u < v) :
      rightEnd n v ≤ leftEnd n u := by
    have n4 : 4 ≤ n := (show 2^2 ≤ 2^(10*s) from Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have up := (m_bounds (by omega) upper hu).1
    have order : 4*u ≤ n := by
      calc
        _ ≤ 2^2*2^(9*(s+1)) := Nat.mul_le_mul_left 4 up
        _ = 2^(2+9*(s+1)) := (pow_add ..).symm
        _ ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have un := (mem_Icc.mp (mem_filter.mp hu).1).1
    have e : n-1+1=n := by omega
    have sq := congrArg (fun a : ℕ => a^2) e
    have x := Nat.mul_le_mul_right n order
    have width : (2*n)*u ≤ (n-1)^2 := by nlinarith only [x,sq,n4,e,sq_nonneg (n-1:ℤ)]
    dsimp only [rightEnd, leftEnd]
    apply le_trans _ (le_max_left _ _)
    apply (Nat.div_le_div_right _).trans (right_le_left un uv width)
    nlinarith only [sq,e, Nat.sub_le (n^2) 1]

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  have neg_card_bound {n s : ℕ} (hn : 1 ≤ n) (hi : n < 2^(10*(s+1)))
      {I : Finset ℕ} (sub : I ⊆ cofactors n) : I.card ≤ 512*2^(9*s) := by
    let K := s+1
    let P := 2^(9*s)
    have eqQ : 2^(9*K) = 512*P := by
      dsimp [K,P]
      rw [Nat.mul_add,pow_add]
      ring
    change I.card ≤ 512*P
    rw [← eqQ]
    have inc : I ⊆ Icc 1 (2^(9*K)) := by
        intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (sub hm)).1).1,(m_bounds hn hi (sub hm)).1⟩
    simpa [Nat.card_Icc] using card_le_card inc

  let sites (n : ℕ) := (cofactors n).biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
  have disjoint_sites {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) {I : Finset ℕ} (sub : I ⊆ cofactors n) :
      (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (leftEnd n m) (rightEnd n m)) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro b bu bv
    obtain ⟨lu,ru⟩ := mem_Ico.mp bu
    obtain ⟨lv,rv⟩ := mem_Ico.mp bv
    rcases lt_or_gt_of_ne ne with h|h
    · have := separated hs lo hi (sub hu) h
      omega
    · have := separated hs lo hi (sub hv) h
      omega

  have sites_card {n s : ℕ} (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) : ((sites n).card:ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    dsimp only [sites]
    rw [card_biUnion (disjoint_sites hs lo hi Subset.rfl)]
    simp_rw [Nat.card_Ico]
    exact length_sum hn hi Subset.rfl

  have energy_charge {n K T Q D E V : ℝ} (hn : 0 ≤ n) (hk : 0 < K) (ht : 0 < T)
      (raw : T*D ≤ 2*Q*T^2 + V)
      (edgeCost : 1024*Q*K*T ≤ n)
      (normal : 1048576*K^3*E ≤ n*T^2)
      (young : 8192*K^2*T*V ≤ 40*n*K*T^2+16777216*K^4*E) :
      40*K*D ≤ n := by
    have a := mul_le_mul_of_nonneg_left raw (show 0 ≤ 8192*K^2*T by positivity)
    have b := mul_le_mul_of_nonneg_right edgeCost (show 0 ≤ K*T^2 by positivity)
    have c := mul_le_mul_of_nonneg_right normal hk.le
    have nn : 0 ≤ n*K*T^2 := by positivity
    apply le_of_mul_le_mul_right (a := K*T^2) _ (by positivity)
    nlinarith only [a,b,c,young,nn]

  have variable_edge {n s T : ℕ} (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) (short : 2^40*(s+1)^3*T ≤ 2^s) :
      2^31*(cofactors n).card*(s+1)^3*T ≤ n := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have cap := neg_card_bound hn hi (I := cofactors n) Subset.rfl
    calc
      _ ≤ 2^31*(512*2^(9*s))*(s+1)^3*T :=
        Nat.mul_le_mul_right T (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
      _ = 2^(9*s)*(2^40*(s+1)^3*T) := by ring
      _ ≤ 2^(9*s)*2^s := Nat.mul_le_mul_left _ short
      _ = 2^(10*s) := by rw [← pow_add]; congr 1; omega
      _ ≤ n := lo

  let extensionEnergy (n T : ℕ) (f : ℕ → ℤ) : ℝ :=
    ∑ b ∈ sites n, (window f T b:ℝ)^2

  have mass_of_extension {n s T : ℕ} (f : ℕ → ℤ) (bounded : ∀ i, |f i| ≤ 1)
      (agrees : ∀ x ∈ sites n, f x = moebius (x+1)) (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (hT : 0 < T) (edgeBound : 2^31*(cofactors n).card*(s+1)^3*T ≤ n)
      (normal : 1048576*((s+1:ℕ):ℝ)^3*extensionEnergy n T f ≤ (n:ℝ)*(T:ℝ)^2) :
      40*((s+1:ℕ):ℝ)*((∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0), -middleValue n m : ℤ):ℝ) ≤ n := by
    classical
    let K := s+1
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let U := I.biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
    let W := fun b => (window f T b:ℝ)
    have sub : I ⊆ cofactors n := filter_subset ..
    have inc : U ⊆ sites n := by
      intro b hb
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨m,sub hm,hb⟩
    have uc : (U.card:ℝ) ≤ 40*(n:ℝ)*K :=
      (show (U.card:ℝ) ≤ (sites n).card by exact_mod_cast card_le_card inc).trans
        (by simpa [K] using sites_card (by omega) lo hi)
    have qe : 1024*I.card*K*T ≤ n := by
      have k3 : K ≤ K^3 := by
        simpa using Nat.pow_le_pow_right (n:=K) (by dsimp [K]; omega) (show 1 ≤ 3 by decide)
      exact (Nat.mul_le_mul_right T (Nat.mul_le_mul
        (Nat.mul_le_mul (by decide : 1024 ≤ 2^31) (card_le_card sub)) k3)).trans edgeBound
    have sg := signed_family I (leftEnd n) (rightEnd n)
      (disjoint_sites (by omega) lo hi sub) f bounded T
    have cell (u : ℕ) (hu : u∈I) :
        window f (rightEnd n u-leftEnd n u) (leftEnd n u) = middleValue n u := by
      rw [as_window]
      apply sum_congr rfl
      intro j hj
      apply agrees
      exact mem_biUnion.mpr ⟨u,sub hu,mem_Ico.mpr ⟨by omega,by have := mem_range.mp hj; omega⟩⟩
    have ident := sum_congr (s₁:=I) rfl (fun u hu => congrArg Neg.neg (cell u hu))
    rw [ident] at sg
    have point (b : ℕ) : 8192*(K:ℝ)^2*T*(-W b) ≤ (T:ℝ)^2+16777216*(K:ℝ)^4*(W b)^2 := by
      nlinarith only [sq_nonneg ((T:ℝ)+4096*(K:ℝ)^2*W b)]
    have y := sum_le_sum (s := U) (fun b _ => point b)
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at y
    have e : ∑ b ∈ U, (W b)^2 ≤ extensionEnergy n T f :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _)
    refine energy_charge (n := (n:ℝ)) (K := (K:ℝ)) (Q := (I.card:ℝ)) (T := (T:ℝ)) (E := extensionEnergy n T f) (V := ∑ b ∈ U, -W b) (by positivity) (by dsimp [K]; positivity) (by exact_mod_cast hT) ?_ ?_ normal ?_
    · dsimp [W]; exact_mod_cast sg
    · exact_mod_cast qe
    · have h := mul_le_mul_of_nonneg_right uc (sq_nonneg (T:ℝ))
      have j := mul_le_mul_of_nonneg_left e (show 0 ≤ 16777216*(K:ℝ)^4 by positivity)
      linarith only [y,h,j]

  intro n large
  obtain ⟨T,pos,short,good⟩ := hyp n large
  let s := n.log2/10
  let K := s+1
  let P := n^2+1
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  have np : 0<n := (show 0<2^22400 by positivity).trans_le large
  let S := (sites n).image (fun b : ℕ => (b:ZMod P))
  let v (x : ZMod P) : ℤ := if x.val∈sites n then moebius (x.val+1) else 0
  let f (x : ZMod P) : ℂ := v x
  let g (b : ℕ) := v (b:ZMod P)
  have small (b : ℕ) (hb : b∈sites n) : b<P := by
    obtain ⟨m,hm,hm'⟩ := mem_biUnion.mp hb
    have z := (mem_Ico.mp hm').2
    change b<(n^2-1)/m at z
    exact z.trans_le ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (Nat.le_succ _)))
  have inj : Set.InjOn (fun b : ℕ => (b:ZMod P)) (sites n) := by
    intro i hi j hj e
    simpa only [val_natCast_of_lt (small i hi),val_natCast_of_lt (small j hj)] using congrArg ZMod.val e
  have mBound (x : ZMod P) : |v x| ≤ 1 := by
    dsimp only [v]
    split_ifs
    · exact abs_mobius _
    · norm_num
  have off (x : ZMod P) (hx : x∉S) : f x=0 := by
    have hv : x.val ∉ sites n := fun h => hx (mem_image.mpr ⟨x.val,h,x.natCast_zmod_val⟩)
    simp [f,v,hv]
  have tl : T≤P := by
    have o : 1 ≤ 2^40*K^3 := Nat.succ_le_of_lt (by dsimp [K]; positivity)
    have first : T ≤ 2^40*K^3*T := by simpa only [one_mul] using Nat.mul_le_mul_right T o
    have cmp : 2^s ≤ 2^(10*s) := Nat.pow_le_pow_right (by decide) (by omega)
    have nn : n≤n^2 := by simpa using Nat.pow_le_pow_right (n:=n) np (show 1≤2 by decide)
    exact first.trans (short.trans (cmp.trans (lo.trans (nn.trans (Nat.le_succ _)))))
  have sc : (S.card:ℝ) ≤ 40*(n:ℝ)*K :=
    (show (S.card:ℝ) ≤ (sites n).card by exact_mod_cast card_image_le).trans
      (by simpa [K] using sites_card (by omega) lo hi)
  have cf (k : ZMod P) : dft f k = ∑ b ∈ sites n, stdAddChar (-((b:ZMod P)*k))*(moebius (b+1):ℂ) := by
    simp only [dft_apply,smul_eq_mul]
    rw [←sum_subset (s₁:=S) (s₂:=univ) (subset_univ _) (fun x _ hx => by rw [off x hx,mul_zero])]
    dsimp only [S]
    rw [sum_image inj]
    apply sum_congr rfl
    intro b hb
    simp [f,v,Nat.mod_eq_of_lt (small b hb),hb]
  have normal := DivisorSpectrum.band_energy np (show 0<K by dsimp [K]; positivity) pos tl S sc f
    (fun x => by dsimp [f]; simpa using (show (|v x|:ℝ)≤1 by exact_mod_cast mBound x)) off
    (fun k a b => by rw [cf]; exact good k a b)
  apply mass_of_extension g (fun i => mBound _) (fun b hb => by simp [g,v,Nat.mod_eq_of_lt (small b hb),hb])
    hs lo hi pos (variable_edge lo hi short)
  apply le_trans _ normal
  rw [show (1048576:ℝ)=2^20 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq (b : ℕ) : ((window g T b:ℤ):ℂ) = ∑ j ∈ range T, f ((b:ZMod P)+j) := by
    simp [window,g,f,Nat.cast_add]
  have eqr (b : ℕ) : ((window g T b:ℤ):ℝ)^2 = ‖∑ j ∈ range T, f ((b:ZMod P)+j)‖^2 := by
    rw [←eq]; simp
  dsimp only [extensionEnergy]
  simp_rw [eqr]
  rw [←sum_image (f:=fun x : ZMod P => ‖∑ j ∈ range T, f (x+j)‖^2) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

open ZMod in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem power_band_suffices (hyp : ∀ n : ℕ, 2^22400 ≤ n →
    let s := n.log2/10
    let K := s+1
    let P := n^2+1
    let M := (Icc 1 n).filter (fun m => m^10 ≤ n^9)
    let U := M.biUnion (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
    ∀ k : ZMod P, let α := ((min k.val (P-k.val):ℕ):ℝ)/(P:ℝ)
      1/(2^37*(n:ℝ)*(K:ℝ)^5) ≤ α → α*(n:ℝ)^(1/10:ℝ)<2^55*(K:ℝ)^5 →
      ‖∑ b ∈ U, stdAddChar (-((b:ZMod P)*k))*(moebius (b+1):ℂ)‖ ≤ (n:ℝ)^(11/20:ℝ)/(2^32*(K:ℝ)^3)) : H4 := by
  apply frequency_band_suffices
  have double_quotient {a b : ℕ} (bp : 0<b) (enough : b≤a) : a≤2*b*(a/b) := by
    have one : 1≤a/b := (Nat.le_div_iff_mul_le bp).mpr (by simpa using enough)
    have next := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self (a/b))
    calc
      a ≤ (a/b+1)*b := next.le
      _ ≤ (2*(a/b))*b := Nat.mul_le_mul_right b (by omega)
      _ = _ := by ring
  intro n large
  let P := n^2+1
  let s := n.log2/10
  let K := s+1
  let T := 2^s/(2^40*K^3)
  obtain ⟨hs,lo,hi⟩ := explicit_scale n large
  have kp : 0<2^40*K^3 := by dsimp [K]; positivity
  have enough : 2^40*K^3 ≤ 2^s := by
    calc
      _ ≤ 2^40*(2^(s/128-5))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (K_bound hs) 3)
      _ = 2^(40+(s/128-5)*3) := by rw [←pow_mul,←pow_add]
      _ ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
  have tp : 0<T := (Nat.le_div_iff_mul_le kp).mpr (by simpa using enough)
  have short : 2^40*K^3*T ≤ 2^s := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self .. 
  refine ⟨T,tp,short,?_⟩
  intro k lower upper
  let a := min k.val (P-k.val)
  let U := ((Icc 1 n).filter (fun m => m^10 ≤ n^9)).biUnion
    (fun m => Ico (max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))) ((n^2-1)/m))
  let F := ‖∑ b ∈ U, stdAddChar (-((b:ZMod P)*k))*(moebius (b+1):ℂ)‖
  have hn : n^2≤P := Nat.le_succ _
  by_contra! peak
  change (n:ℝ)*T/(2^22*(K:ℝ)^3)<F^2 at peak
  let α := (a:ℝ)/(P:ℝ)
  let u := (n:ℝ)^(1/10:ℝ)
  have nr : 0 < (n:ℝ) := by exact_mod_cast (show 0<2^22400 by positivity).trans_le large
  have pr : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have kr : 0 < (K:ℝ) := by dsimp [K]; positivity
  have tr : 0 < (T:ℝ) := by exact_mod_cast tp
  have lr : 2^36*K^5 ≤ n := by
    calc
      _ ≤ 2^36*(2^(s/128-5))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (K_bound hs) 5)
      _ = 2^(36+(s/128-5)*5) := by rw [←pow_mul,←pow_add]
      _ ≤ 2^(10*s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := lo
  have dn : 2^36*n*K^5 ≤ P := by
    calc
      _ = (2^36*K^5)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right n lr
      _ ≤ P := by simpa [pow_two] using hn
  have lowNat : P ≤ 2^37*n*K^5*a := by
    calc
      _ ≤ 2*(2^36*n*K^5)*(P/(2^36*n*K^5)) := double_quotient (by dsimp [K]; positivity [show 0<n by exact_mod_cast nr]) dn
      _ ≤ 2*(2^36*n*K^5)*a := Nat.mul_le_mul_left _ lower
      _ = _ := by ring
  have oneN : 2^40*K^3 ≤ 2^s := by
    exact (show 2^40*K^3≤2^40*K^3*T by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^40*K^3) tp).trans short
  have tBound : 2^(s+1) ≤ 2^42*K^3*T := by
    calc
      _ = 2*2^s := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2*(2*(2^40*K^3)*T) := Nat.mul_le_mul_left 2 (double_quotient (by dsimp [K]; positivity) oneN)
      _ = _ := by ring
  have uPow : u^10 = n := by
    dsimp [u]
    rw [←Real.rpow_natCast,←Real.rpow_mul nr.le]
    norm_num
  have uBound : u < 2^42*(K:ℝ)^3*T := by
    have cut : u < (2:ℝ)^(s+1) := by
      by_contra! bad
      have lifted := pow_le_pow_left₀ (show 0≤(2:ℝ)^(s+1) by positivity) bad 10
      rw [uPow,←pow_mul,Nat.mul_comm (s+1) 10] at lifted
      exact (not_le_of_gt (by exact_mod_cast hi : (n:ℝ)<2^(10*(s+1)))) lifted
    exact cut.trans_le (by exact_mod_cast tBound)
  have amp : ((n:ℝ)^(11/20:ℝ))^2 = n*u := by
    rw [←Real.rpow_natCast,←Real.rpow_mul nr.le]
    rw [show (11/20:ℝ)*(2:ℕ)=1+(1/10:ℝ) by norm_num,Real.rpow_add nr,Real.rpow_one]
  have bot : 1/(2^37*(n:ℝ)*(K:ℝ)^5) ≤ α := by
    apply (div_le_div_iff₀ (by positivity) pr).mpr
    have lowR : (P:ℝ) ≤ 2^37*(n:ℝ)*(K:ℝ)^5*(a:ℕ) := by exact_mod_cast lowNat
    nlinarith only [lowR]
  have top : α*u<2^55*(K:ℝ)^5 := by
    have h : 4*(T:ℝ)*α < 2^15*(K:ℝ)^2 := by
      dsimp [α]; convert upper using 1 <;> ring
    have r := mul_le_mul_of_nonneg_left uBound.le (show 0≤α by dsimp [α]; positivity)
    have v := mul_lt_mul_of_pos_right h (show 0<(2:ℝ)^40*(K:ℝ)^3 by positivity)
    change α*u < _
    nlinarith only [r,v]
  have high : (n:ℝ)^(11/20:ℝ)/(2^32*(K:ℝ)^3)<F := by
    have z := (div_lt_iff₀ (show 0<(2:ℝ)^22*(K:ℝ)^3 by positivity)).mp peak
    have x := mul_lt_mul_of_pos_left uBound nr
    have y := mul_lt_mul_of_pos_right z (show 0<(2:ℝ)^42*(K:ℝ)^3 by positivity)
    apply (div_lt_iff₀ (by positivity)).mpr
    by_contra! neg
    have sq := pow_le_pow_left₀ (show 0≤F*(2^32*(K:ℝ)^3) by dsimp [F]; positivity) neg 2
    rw [amp] at sq
    nlinarith only [x,y,sq]
  exact (not_lt_of_ge (hyp n large k bot top)) high

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a053001_R2.H4 := by
  intro finite baseline ramare large
  apply larger_factor_of_small_divisors finite baseline _ large
  exact EndpointEstimates.small_divisors_from_ramare (fun z hz => (ramare z hz).1)
    (fun z hz => (ramare z hz).2)

end OMA.R_oeis_a053001_R2_H4_R1
