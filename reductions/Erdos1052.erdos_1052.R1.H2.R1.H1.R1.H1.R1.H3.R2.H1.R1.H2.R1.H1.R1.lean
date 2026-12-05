import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
import Mathlib

/-!
The parent is the prime-cofactor branch of upstream reduction 68693.
Unfolding the tree gives a finite product of (p+1)/p with at most one
factor per binary leaf. Rational denominator separation bounds the original
exponent by 4+(2B+3)*3^B for B = W 3 (2^a+1). The two residual bounds
concern the number of distinct contributors to B and their largest load.

For the general method of bounding finite products by their partial
denominators see Pace P. Nielsen, An upper bound for odd perfect numbers,
Integers 3 (2003), A14, Lemma 1, and the earlier work of R. J. Cook cited
there. The weight transfer and product estimates used here are proved below.
-/

namespace CofactorTree


theorem tree_mass {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) (x : ℕ) (hx : 0<x) :
    ∃ L : List ℕ, (∀ p∈L, p.Prime ∧ 5≤p) ∧ L.length ≤ W 2 x ∧
      (2:ℚ)^(W 2 x)*3^(W 3 x) = x*(L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have one (b) : W b 1 = 0 := by
      have h := H.1 b 1 1 (by decide) (by decide)
      simp only [one_mul] at h
      omega
    have two2 : W 2 2 = 1 := by simpa using H.2.1 2
    have two3 : W 3 2 = 0 := by simpa using H.2.1 3
    have three2 : W 2 3 = 0 := by simpa using H.2.2.1 2
    have three3 : W 3 3 = 1 := by simpa using H.2.2.1 3
    by_cases small : x≤3
    · refine ⟨[],by simp,by simp,?_⟩
      interval_cases x <;> simp_all
    by_cases pp : x.Prime
    · have five : 5≤x := by
        by_contra! h
        have : x=4 := by omega
        subst x
        contradiction
      let y := (x+1)/2
      have odd := pp.eq_two_or_odd.resolve_left (by omega)
      have hy : x+1=2*y := by dsimp [y]; omega
      have yl : y<x := by omega
      have yp : 0<y := by omega
      obtain ⟨L,LP,Lk,LM⟩ := ih y yl yp
      have w2 : W 2 x = 1+W 2 y := by
        rw [H.2.2.2 2 x pp five,hy,H.1 2 2 y (by decide) yp.ne',two2]
        simp [show 2≠x by omega]
      have w3 : W 3 x = W 3 y := by
        rw [H.2.2.2 3 x pp five,hy,H.1 3 2 y (by decide) yp.ne',two3]
        simp [show 3≠x by omega]
      refine ⟨x::L, ?_, by simp; omega, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · exact ⟨pp,five⟩
        · exact LP p h
      · have hxQ : (x:ℚ)≠0 := by positivity
        have hx2 : (x:ℚ)+1=2*y := by exact_mod_cast hy
        simp only [w2,w3,pow_add,pow_one,List.map_cons,List.prod_cons]
        rw [mul_assoc, LM]
        field_simp
        nlinarith only [congrArg (fun z:ℚ => z*(L.map (fun p:ℕ => ((p:ℚ)+1)/p)).prod) hx2]
    · obtain ⟨a,b,ax,bx,ab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have ha : 0<a := by by_contra! h; simp [show a=0 by omega] at ab; omega
      have hb : 0<b := by by_contra! h; simp [show b=0 by omega] at ab; omega
      obtain ⟨L,LP,Lk,LM⟩ := ih a ax ha
      obtain ⟨J,JP,Jk,JM⟩ := ih b bx hb
      rw [← ab, H.1 2 a b ha.ne' hb.ne', H.1 3 a b ha.ne' hb.ne']
      refine ⟨L++J,?_,by simp; omega,?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (LP p) (JP p)
      · simp only [pow_add,List.map_append,List.prod_append,Nat.cast_mul]
        linear_combination (2:ℚ)^W 2 b * 3^W 3 b * LM + (a:ℚ)*(L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod * JM

end CofactorTree

namespace CofactorTree

theorem ratio_one {L : List ℕ} (h : ∀ p∈L, p.Prime ∧ 5≤p) : 1 ≤ (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := (h p (by simp)).2
    have hL := ih (fun q hq => h q (by simp [hq]))
    have hp' : 1≤(fun p : ℕ => ((p:ℚ)+1)/p) p := by
      dsimp only
      apply (le_div_iff₀ (by positivity : 0<(p:ℚ))).mpr
      linarith
    calc
      (1:ℚ) = 1*1 := by norm_num
      _ ≤ (fun p : ℕ => ((p:ℚ)+1)/p) p * (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod := mul_le_mul hp' hL (by norm_num) (by linarith)
      _ = _ := by simp

theorem leaf_lower {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) (x : ℕ) (hx : 0<x) :
    x ≤ 2^(W 2 x)*3^(W 3 x) := by
  obtain ⟨L,hL,_,hm⟩ := tree_mass H x hx
  have h : (x:ℚ) ≤ (2:ℚ)^(W 2 x)*3^(W 3 x) := by
    rw [hm]
    simpa using (mul_le_mul_of_nonneg_left (ratio_one hL) (show (0:ℚ)≤x by positivity))
  exact_mod_cast h

theorem stripped {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) {a e c : ℕ} (hc : 3^e+1=10*c)
    (h2 : W 2 (2^a+1) + W 2 (c+1) + 1 = a)
    (h3 : W 3 (2^a+1) + W 3 (c+1) + 1 = e) :
    let U := W 2 (c+1)
    let B := W 3 (2^a+1)
    ∃ L : List ℕ, (∀ p∈L, p.Prime ∧ 5≤p) ∧ L.length≤U ∧ 2^(U+1)<3^B ∧
      (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod ≤ 2 ∧
      ((10*2^U : ℚ) / (3^(B+1)) - (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod)*3^e = 11*(L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod := by
  let U := W 2 (c+1)
  let B := W 3 (2^a+1)
  let V := W 3 (c+1)
  let T := W 2 (2^a+1)
  change T+U+1=a at h2
  change B+V+1=e at h3
  obtain ⟨L,LP,hk,hMass⟩ := tree_mass H (c+1) (by omega)
  let A := (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod
  change 2^U*3^V=(↑(c+1:ℕ):ℚ)*A at hMass
  push_cast at hMass
  have hsrc : 2^a+1 ≤ 2^T*3^B := leaf_lower H _ (by positivity)
  have hcap : 2^(U+1) < 3^B := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^T)
    rw [←pow_add,show T+(U+1)=a by omega]
    omega
  have hcap' : (2:ℚ)^U * 2 < 3^B := by exact_mod_cast (show 2^U*2<3^B by simpa [pow_succ] using hcap)
  have ht : (10*2^U:ℚ)/(3^(B+1)) < 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [pow_succ]
    linarith [show (0:ℚ)<3^B by positivity]
  have heq : (10*2^U/(3^(B+1))-A)*(3:ℚ)^e = 11*A := by
    have hpow : (3:ℚ)^e = 3^(B+1)*3^V := by rw [←pow_add]; congr 1; omega
    have hcv : (3:ℚ)^e+1=10*c := by exact_mod_cast hc
    calc
      _ = 10*(2^U*3^V)-A*(3:ℚ)^e := by
        rw [sub_mul, hpow]
        field_simp
      _ = 11*A := by rw [hMass]; nlinarith only [congrArg (fun v:ℚ => v*A) hcv]
  have hA : 0<A := lt_of_lt_of_le (by norm_num) (ratio_one LP)
  have hs : 0 < 10*2^U/(3^(B+1))-A := by
    apply (mul_pos_iff_of_pos_right (show 0<(3:ℚ)^e by positivity)).mp
    rw [heq]
    positivity
  exact ⟨L,LP,hk,hcap,le_of_lt (lt_trans (sub_pos.mp hs) ht),heq⟩

end CofactorTree

namespace CofactorTree


theorem tree_load {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) (x : ℕ) (hx : 0<x) :
    ∃ L : List ℕ, (∀ p∈L, p.Prime ∧ 5≤p) ∧
      (∀ b, 5≤b → L.count b = W b x) ∧
      W 3 x = x.factorization 3 + (L.map (fun p : ℕ => (p+1).factorization 3)).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have one (b) : W b 1 = 0 := by
      have h := H.1 b 1 1 (by decide) (by decide)
      simp only [one_mul] at h
      omega
    have two3 : W 3 2=0 := by simpa using H.2.1 3
    have three3 : W 3 3=1 := by simpa using H.2.2.1 3
    by_cases h : x≤3
    · refine ⟨[],by simp, ?_, ?_⟩
      · intro b hb
        interval_cases x <;> simp_all [H.2.1,H.2.2.1,show b≠2 by omega,show b≠3 by omega]
      · have z : (2:ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
        have u : (3:ℕ).factorization 3=1 := Nat.prime_three.factorization_self
        interval_cases x <;> simp_all
    by_cases pp : x.Prime
    · have five : 5≤x := by
        by_contra! hf
        have : x=4 := by omega
        subst x
        contradiction
      let y := (x+1)/2
      have odd := pp.eq_two_or_odd.resolve_left (by omega)
      have hy : x+1=2*y := by dsimp [y]; omega
      have yp : 0<y := by omega
      obtain ⟨L,LP,LC,LM⟩ := ih y (by omega) yp
      refine ⟨x::L,?_,?_,?_⟩
      · intro p hp
        exact (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨pp,five⟩) (LP p)
      · intro b hb
        rw [H.2.2.2 b x pp five,hy,H.1 b 2 y (by decide) yp.ne',H.2.1,← LC b hb]
        by_cases hbx : b=x
        · subst b
          simp [show x≠2 by omega]
        · simp [hbx,Ne.symm hbx,show b≠2 by omega]
      · have hx3 : x.factorization 3 = 0 := by
          rw [pp.factorization, Finsupp.single_eq_of_ne (by omega)]
        have hf : (x+1).factorization 3 = y.factorization 3 := by
          rw [hy,Nat.factorization_mul (by decide) yp.ne',Finsupp.add_apply]
          norm_num
        rw [H.2.2.2 3 x pp five,hy,H.1 3 2 y (by decide) yp.ne',two3,LM,hx3]
        simp [show 3≠x by omega,hf]
    · obtain ⟨a,b,ax,bx,ab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have ha : 0<a := by by_contra! h; simp [show a=0 by omega] at ab; omega
      have hb : 0<b := by by_contra! h; simp [show b=0 by omega] at ab; omega
      obtain ⟨L,LP,LC,LM⟩ := ih a ax ha
      obtain ⟨T,TP,TC,TM⟩ := ih b bx hb
      refine ⟨L++T,?_,?_,?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (LP p) (TP p)
      · intro s hs
        rw [←ab,H.1 s a b ha.ne' hb.ne',List.count_append,LC s hs,TC s hs]
      · rw [←ab,H.1 3 a b ha.ne' hb.ne',LM,TM,Nat.factorization_mul ha.ne' hb.ne',
            Finsupp.add_apply,List.map_append,List.sum_append]
        omega

end CofactorTree

/- The binary seed's direct contribution at three. -/
namespace CofactorTree

theorem binary_three_le_two (a : ℕ) (ha : a%18 ≠ 9) :
    (2^a+1).factorization 3 ≤ 2 := by
  have period : (2:ℕ)^18 ≡ 1 [MOD 27] := by decide
  have hpow : (2:ℕ)^a ≡ 2^(a%18) [MOD 27] := calc
    2^a = 2^(a%18 + 18*(a/18)) := congrArg (fun n : ℕ => 2^n) (Nat.mod_add_div a 18).symm
    _ ≡ 2^(a%18) [MOD 27] := by
      rw [pow_add,pow_mul]
      simpa using (Nat.ModEq.refl (2^(a%18))).mul (period.pow (a/18))
  by_contra! hv
  have hd : 3^3 ∣ 2^a+1 := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
    (by positivity : 2^a+1 ≠ 0)).mpr (by omega)
  have hzero : (2^a+1)%27=0 := Nat.mod_eq_zero_of_dvd hd
  have heq : (2^a+1)%27=(2^(a%18)+1)%27 := hpow.add_right 1
  have table : ∀ r : Fin 18, (2^r.val+1)%27=0 → r.val=9 := by decide +kernel
  exact ha (table ⟨a%18,Nat.mod_lt _ (by decide)⟩ (heq.symm.trans hzero))

end CofactorTree

namespace CofactorTree

private theorem sum_load_le (L : List ℕ) (s : ℕ) (h : ∀ p∈L, (p+1).factorization 3 ≤ s) :
    (L.map (fun p : ℕ => (p+1).factorization 3)).sum ≤ (L.filter (fun p => 0<(p+1).factorization 3)).length*s := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hL := ih (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    by_cases hb : 0<(p+1).factorization 3
    · simp [hb,Nat.succ_mul]
      omega
    · have z : (p+1).factorization 3=0 := by omega
      simp [z]
      exact hL

theorem bound_sources {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) {a s t : ℕ} (ha : a%18≠9)
    (h5 : W 5 (2^a+1)=0)
    (hcap : ∀ p, p.Prime → 5<p → W p (2^a+1) ≤ 1)
    (size : ∀ p, (p.Prime ∧ 5<p ∧ 0<W p (2^a+1) ∧ 0<(p+1).factorization 3) → (p+1).factorization 3 ≤ s)
    (count : ∀ S : Finset ℕ, (∀ p∈S, (p.Prime ∧ 5<p ∧ 0<W p (2^a+1) ∧ 0<(p+1).factorization 3)) → S.card ≤ t) :
    W 3 (2^a+1) ≤ 2+t*s := by
  let x := 2^a+1
  obtain ⟨L, LP, LC, LM⟩ := tree_load H x (by positivity)
  have occ {p} (hp : p∈L) : 5<p ∧ 0<W p x := by
    have h5p := (LP p hp).2
    have pos := List.count_pos_iff.mpr hp
    rw [LC p h5p] at pos
    have ne : p≠5 := by rintro rfl; change 0<W 5 (2^a+1) at pos; omega
    exact ⟨by omega,pos⟩
  have nd : L.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro p
    by_cases hp : p∈L
    · rw [LC p (LP p hp).2]
      exact hcap p (LP p hp).1 (occ hp).1
    · simp [List.count_eq_zero.mpr hp]
  let T := L.filter (fun p => 0<(p+1).factorization 3)
  have Tk : T.length ≤ t := by
    rw [← List.toFinset_card_of_nodup (show T.Nodup from nd.filter _)]
    apply count
    intro p hp
    have ht := List.mem_toFinset.mp hp
    obtain ⟨hm,hv⟩ := List.mem_filter.mp ht
    exact ⟨(LP p hm).1,(occ hm).1,(occ hm).2,of_decide_eq_true hv⟩
  have hsum := sum_load_le L s (by
    intro p hp
    by_cases hd : 0<(p+1).factorization 3
    · exact size p ⟨(LP p hp).1,(occ hp).1,(occ hp).2,hd⟩
    · omega)
  have hv := binary_three_le_two a ha
  change W 3 x ≤ _
  rw [LM]
  exact Nat.add_le_add hv (hsum.trans (Nat.mul_le_mul_right s Tk))

end CofactorTree

/- Quantitative denominator separation for a partial product of abundancy factors. -/
namespace EgyptGap

/-- The product of the inverse abundancy factors is close to one for a tail of large primes. -/
theorem inverse_tail (S : List ℕ) (x : ℕ) (h : ∀ p ∈ S, x ≤ p) :
    (x : ℚ) * (1 - (S.map (fun p : ℕ => (p : ℚ) / (p+1))).prod) ≤ S.length := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have hx : (x : ℚ) ≤ a := by exact_mod_cast h a (by simp)
    have hden : (0 : ℚ) < a+1 := by positivity
    let r : ℚ := a / (a+1 : ℚ)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr₁ : r ≤ 1 := by dsimp [r]; rw [div_le_one hden]; linarith
    have hb : (x : ℚ)*(1-r) ≤ 1 := by
      have h₁ : 1-r = 1/((a:ℚ)+1) := by dsimp [r]; field_simp; ring
      rw [h₁, mul_one_div, div_le_one hden]
      linarith
    have rest := ih (fun p hp => h p (by simp [hp]))
    have hbound := mul_le_mul_of_nonneg_left rest hr
    have hlen := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ (S.length:ℚ) by positivity)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change (x:ℚ) * (1 - r * _) ≤ _
    nlinarith only [hb,hbound,hlen]

private theorem small_part (D x C z : ℚ) (hD : 0 ≤ D) (hx : 0 ≤ x)
    (h : x*z ≤ C) (hs : 2*C*D < x) : 2*D*z < 1 := by
  by_contra! hh
  have ha := mul_le_mul_of_nonneg_left hh hx
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*D by positivity)
  nlinarith only [ha,hb,hs]

/-- Either the source size is bounded, or the next potential denominator is bounded.
The representation of the prefix and target as rationals needs no coprimality assumption. -/
theorem cutoff (M D N P X shift x : ℕ) (S : List ℕ) (r : ℚ)
    (hD : 0 < D) (hP : 0 < P) (hX : 0 < X) (hr : 0 ≤ r) (hr₂ : r ≤ 2)
    (hlarge : ∀ p ∈ S, x ≤ p)
    (hprefix : (N:ℚ)/P = r * (S.map (fun p : ℕ => (p:ℚ)/(p+1))).prod)
    (htarget : ((M:ℚ)/D-r)*X = shift*r)
    (hlt : (N:ℚ)/P < (M:ℚ)/D) :
    X ≤ 4*shift*D*P ∨ x ≤ 4*S.length*D*P := by
  by_contra! too
  obtain ⟨hu,hx⟩ := too
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  have hp : (0:ℚ) < P := by exact_mod_cast hP
  have cross := (div_lt_div_iff₀ hp hd).mp hlt
  have crossNat : N*D < M*P := by exact_mod_cast cross
  have unit : (N:ℚ)*D + 1 ≤ (M:ℚ)*P := by exact_mod_cast (Nat.succ_le_of_lt crossNat)
  have g : 1 ≤ ((M:ℚ)/D - (N:ℚ)/P)*(D*P) := by
    have eq : ((M:ℚ)/D - (N:ℚ)/P)*(D*P) = (M:ℚ)*P - (N:ℚ)*D := by field_simp
    linarith
  have hu' : (4:ℚ)*shift*D*P < X := by exact_mod_cast hu
  have hx' : (4:ℚ)*S.length*D*P < x := by exact_mod_cast hx
  have er := small_part (D*P) X (2*shift) ((M:ℚ)/D-r) (by positivity) (by positivity)
    (by rw [mul_comm, htarget]; nlinarith only [mul_le_mul_of_nonneg_left hr₂ (Nat.cast_nonneg (α:=ℚ) shift)])
    (by linarith only [hu'])
  have it := mul_le_mul_of_nonneg_left (inverse_tail S x hlarge) hr
  have lt := mul_le_mul_of_nonneg_right hr₂ (Nat.cast_nonneg (α:=ℚ) S.length)
  have er' := small_part (D*P) x (2*S.length) (r-(N:ℚ)/P) (by positivity) (by positivity)
    (by rw [hprefix]; nlinarith only [it,lt]) (by linarith only [hx'])
  nlinarith only [g,er,er']

/-- Iterating the prefix gap bounds the source once the denominator and the number of factors are fixed. -/
theorem list_bound (M D X shift K : ℕ) (r : ℚ) (hD : 0 < D) (hX : 0 < X)
    (hr : 0 ≤ r) (hr₂ : r ≤ 2) (_hshift : 0 < shift)
    (htarget : ((M:ℚ)/D-r)*X = shift*r) (hgoal : r < (M:ℚ)/D)
    (S : List ℕ) (hsort : S.Pairwise (· ≤ ·)) (hlen : S.length ≤ K)
    (hpos : ∀ p ∈ S, 0 < p) (N P : ℕ) (hP : 0 < P)
    (hprefix : (N:ℚ)/P = r * (S.map (fun p : ℕ => (p:ℚ)/(p+1))).prod) :
    X ≤ 4*shift*((4*K+1)*D*P)^(2^S.length) := by
  have major (P : ℕ) (hP : 0 < P) (l : ℕ) :
      D*P ≤ ((4*K+1)*D*P)^(2^l) := by
    have hx : 0 < (4*K+1)*D*P := by positivity
    calc
      D*P ≤ (4*K+1)*(D*P) := by simpa using Nat.mul_le_mul_right (D*P) (show 1 ≤ 4*K+1 by omega)
      _ = (4*K+1)*D*P := by ring
      _ ≤ _ := le_self_pow hx (by positivity)
  induction S generalizing N P with
  | nil =>
    have hsmall := cutoff M D N P X shift 1 [] r hD hP hX hr hr₂ (by simp) hprefix htarget
      (by simpa using hprefix.trans_lt (by simpa using hgoal))
    have h := hsmall.resolve_right (by simp)
    exact h.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (4*shift) (major P hP 0))
  | cons a S ih =>
    have ha := hpos a (by simp)
    have hT := List.pairwise_cons.mp hsort
    have ht : S.length ≤ K := by simp only [List.length_cons] at hlen; omega
    have hn : (N:ℚ)/P < (M:ℚ)/D := by
      apply lt_of_le_of_lt _ hgoal
      rw [hprefix]
      have ones (l : List ℕ) : (l.map (fun p : ℕ => (p:ℚ)/(p+1))).prod ≤ 1 := by
        induction l with
        | nil => simp
        | cons b T ih =>
          simp only [List.map_cons, List.prod_cons]
          have hb : (b:ℚ)/(b+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by simpa using hb)
      simpa using mul_le_mul_of_nonneg_left (ones (a::S)) hr
    obtain h|h := cutoff M D N P X shift a (a::S) r hD hP hX hr hr₂
      (by simpa using hT.1) hprefix htarget hn
    · exact h.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (4*shift) (major P hP _))
    · have ha' : a ≤ 4*K*D*P := h.trans (by gcongr)
      have hpre : ((N*(a+1):ℕ):ℚ)/(P*a:ℕ) = r * (S.map (fun p : ℕ => (p:ℚ)/(p+1))).prod := by
        simp only [List.map_cons, List.prod_cons] at hprefix
        push_cast
        have hpq : (P : ℚ) ≠ 0 := by positivity
        have haq : (a : ℚ) ≠ 0 := by positivity
        field_simp at hprefix ⊢
        linear_combination hprefix
      have sub := ih hT.2 ht (fun p hp => hpos p (by simp [hp])) (N*(a+1)) (P*a) (by positivity) hpre
      have base : (4*K+1)*D*(P*a) ≤ ((4*K+1)*D*P)^2 := by
        calc
          _ = ((4*K+1)*D*P)*a := by ring
          _ ≤ _ := by rw [pow_two]; gcongr; nlinarith only [ha']
      have lift := Nat.pow_le_pow_left base (2^S.length)
      rw [← pow_mul] at lift
      simp only [List.length_cons, pow_succ 2 S.length]
      rw [mul_comm 2 (2^S.length)] at lift
      exact sub.trans (Nat.mul_le_mul_left _ lift)

/-- Exponent bound after substituting the two-source weight inequalities. -/
theorem exponent_bound {e B U h : ℕ} (hc : 2^(U+1) < 3^B) (hl : h ≤ U)
    (hsize : 3^e ≤ 44*((4*U+1)*3^(B+1))^(2^h)) :
    e ≤ 4+(2*B+2)*3^B := by
  have hg (v : ℕ) : v+1 ≤ 2^v := by
    induction v with
    | zero => decide
    | succ v ih => rw [pow_succ]; omega
  have hx : 4*U+1 ≤ 3^(B+1) := by
    rw [pow_succ] at hc ⊢
    have := hg U
    omega
  have he : 2^h ≤ 3^B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : h ≤ U+1)).trans hc.le
  have ha : (4*U+1)*3^(B+1) ≤ 3^(2*B+2) := by
    rw [show 2*B+2 = (B+1)+(B+1) by omega,pow_add _ (B+1) (B+1)]
    exact Nat.mul_le_mul_right _ hx
  have hpow : ((4*U+1)*3^(B+1))^(2^h) ≤ 3^((2*B+2)*3^B) := by
    calc
      _ ≤ (3^(2*B+2))^(2^h) := Nat.pow_le_pow_left ha _
      _ ≤ (3^(2*B+2))^(3^B) := Nat.pow_le_pow_right (by positivity) he
      _ = _ := (pow_mul _ _ _).symm
  have hfinal : (3:ℕ)^e ≤ 3^(4+(2*B+2)*3^B) := by
    rw [pow_add]
    exact hsize.trans (Nat.mul_le_mul (by decide) hpow)
  by_contra! hn
  exact (Nat.not_lt_of_ge hfinal) (Nat.pow_lt_pow_right (by decide) hn)

end EgyptGap

namespace CofactorTree


private theorem self_le_two_pow (k : ℕ) : k≤2^k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega

theorem bound_mono : Monotone (fun b : ℕ => 4+(2*b+3)*3^b) := by
  intro b c h
  dsimp only
  gcongr
  omega

theorem exponent_estimate {e B U k : ℕ} (hk : k≤U) (hc : 2^(U+1)<3^B)
    (h : 3^e ≤ 44*((4*k+1)*3^(B+1))^(2^k)) : e ≤ (fun b : ℕ => 4+(2*b+3)*3^b) B := by
  have hkcap : 2^k≤3^B :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show k≤U+1 by omega)).trans hc.le
  have kk := self_le_two_pow k
  have hb : 4*k+1 ≤ 3^(B+2) := by
    rw [pow_add]
    norm_num
    have := Nat.pow_pos (n:=B) (by decide : 0<3)
    omega
  have hbase : (4*k+1)*3^(B+1) ≤ 3^(2*B+3) := by
    calc
      _ ≤ 3^(B+2)*3^(B+1) := Nat.mul_le_mul_right _ hb
      _ = _ := by rw [← pow_add]; congr 1; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
  calc
    3^e ≤ _ := h
    _ ≤ 3^4*(3^(2*B+3))^(2^k) :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hbase _)
    _ = 3^(4+(2*B+3)*2^k) := by rw [pow_add 3 4, pow_mul 3 (2*B+3)]
    _ ≤ 3^((fun b : ℕ => 4+(2*b+3)*3^b) B) := Nat.pow_le_pow_right (by decide) (by dsimp only; gcongr)

end CofactorTree

namespace CofactorTree

theorem prod_inv_ratio (L : List ℕ) (hp : ∀ p∈L, 0<p) :
    (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod * (L.map (fun p : ℕ => (p:ℚ)/(p+1))).prod = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := ih (fun q hq => hp q (by simp [hq]))
    have ppos := hp p (by simp)
    have pi : (fun p : ℕ => ((p:ℚ)+1)/p) p*((p:ℚ)/(p+1))=1 := by
      dsimp only
      field_simp
    simp only [List.map_cons,List.prod_cons]
    linear_combination ((fun p : ℕ => ((p:ℚ)+1)/p) p * ((p:ℚ)/(p+1))) * h + pi

/-- The exponent is bounded by the number of ternary leaves in the binary tree. -/
theorem exponent_of_weight {W : ℕ → ℕ → ℕ} (H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0))) {a e c : ℕ}
    (hc : 3^e+1=10*c) (h2 : W 2 (2^a+1) + W 2 (c+1) + 1 = a)
    (h3 : W 3 (2^a+1) + W 3 (c+1) + 1 = e) :
    e ≤ (fun b : ℕ => 4+(2*b+3)*3^b) (W 3 (2^a+1)) := by
  let U := W 2 (c+1)
  let B := W 3 (2^a+1)
  obtain ⟨L,hL,hlen,hcap,hA,heq⟩ := stripped H hc h2 h3
  let S := L.mergeSort (fun x y => decide (x≤y))
  have perm : S.Perm L := List.mergeSort_perm _ _
  have hs : S.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) _
  let A := (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod
  have hpos : ∀ p∈S, 0<p := fun p hp => Nat.Prime.pos (hL p (perm.mem_iff.mp hp)).1
  have hrec : A*(S.map (fun p:ℕ => (p:ℚ)/(p+1))).prod=1 := by
    change (L.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod * _ = _
    rw [←(perm.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod_eq]
    exact prod_inv_ratio S hpos
  have hT : ((↑(10*2^U:ℕ):ℚ)/↑(3^(B+1):ℕ)-A)*↑(3^e:ℕ)=11*A := by
    push_cast
    exact heq
  have hr : 0 < A := lt_of_lt_of_le (by norm_num) (ratio_one hL)
  have hlt : A < (↑(10*2^U:ℕ):ℚ)/↑(3^(B+1):ℕ) := by
    apply sub_pos.mp
    apply (mul_pos_iff_of_pos_right (show (0:ℚ)<↑(3^e:ℕ) by positivity)).mp
    rw [hT]
    positivity
  have h := EgyptGap.list_bound (10*2^U) (3^(B+1)) (3^e) 11 S.length A
    (by positivity) (by positivity) hr.le hA (by decide) hT hlt S hs le_rfl hpos 1 1
    (by decide) (by simpa using hrec.symm)
  apply exponent_estimate (U:=U) (k:=S.length) (perm.length_eq.trans_le hlen) hcap
  simpa using h

end CofactorTree

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1

/-- Uniformly bound the 3-adic contribution of each occupied prime above 5
in the tree of the binary seed. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ, ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0)) → ∃ J : ℕ, ∀ e a c,
    200 < e → e % 4 = 2 →
    5 ∣ 3 ^ e + 1 → a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * c → 5 < c → c.Prime →
    (∀ q : ℕ, q.Prime → 5 ≤ q → 5 ∣ q + 1 → ¬ q ∣ c ∧ ¬ q ∣ 2 ^ a + 1) →
    e % 508 ≠ 254 →
    W 2 (2 ^ a + 1) + W 2 (c + 1) + 1 = a →
    W 3 (2 ^ a + 1) + W 3 (c + 1) + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 (c + 1) = 0 →
    (∀ p : ℕ, p.Prime → 5 < p →
      W p (2 ^ a + 1) + W p (c + 1) + (if p = c then 1 else 0) ≤ 1) → ∀ p, (p.Prime ∧ 5<p ∧ 0<W p (2^a+1) ∧ 0<(p+1).factorization 3) →
      (p+1).factorization 3 ≤ J

/-- Uniformly bound the number of distinct positive contributors above 5
in the tree of the binary seed. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ, ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0)) → ∃ K : ℕ, ∀ e a c,
    200 < e → e % 4 = 2 →
    5 ∣ 3 ^ e + 1 → a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * c → 5 < c → c.Prime →
    (∀ q : ℕ, q.Prime → 5 ≤ q → 5 ∣ q + 1 → ¬ q ∣ c ∧ ¬ q ∣ 2 ^ a + 1) →
    e % 508 ≠ 254 →
    W 2 (2 ^ a + 1) + W 2 (c + 1) + 1 = a →
    W 3 (2 ^ a + 1) + W 3 (c + 1) + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 (c + 1) = 0 →
    (∀ p : ℕ, p.Prime → 5 < p →
      W p (2 ^ a + 1) + W p (c + 1) + (if p = c then 1 else 0) ≤ 1) → ∀ S : Finset ℕ,
      (∀ p∈S, (p.Prime ∧ 5<p ∧ 0<W p (2^a+1) ∧ 0<(p+1).factorization 3)) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro size count W hmul ht hth hstep
  let H : ((∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y) ∧
    (∀ b, W b 2 = if b=2 then 1 else 0) ∧
    (∀ b, W b 3 = if b=3 then 1 else 0) ∧
    (∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0)) := ⟨hmul,ht,hth,hstep⟩
  obtain ⟨J,hJ⟩ := size W H
  obtain ⟨K,hK⟩ := count W H
  refine ⟨(fun b : ℕ => 4+(2*b+3)*3^b) (2+K*J),?_⟩
  intro e a c ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18 ha19 ha20 ha21 ha22
  have hx := CofactorTree.bound_sources H ha4 ha20
    (fun p hp hgt => by have := ha22 p hp hgt; omega)
    (hJ e a c ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18 ha19 ha20 ha21 ha22) (hK e a c ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18 ha19 ha20 ha21 ha22)
  exact (CofactorTree.exponent_of_weight H ha13 ha18 ha19).trans (CofactorTree.bound_mono hx)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1
