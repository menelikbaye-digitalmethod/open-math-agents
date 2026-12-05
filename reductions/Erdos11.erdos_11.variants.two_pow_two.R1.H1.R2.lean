import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1
import Mathlib.Tactic

/-!
# Small prime squares and distinct squarefree cofactors in the one-power problem

For exponents at least three, every remainder is one modulo eight. In a short
window one squarefree cofactor cannot occur at two different shifts. At the
threshold 17 this leaves a single possible exceptional prime square. At 65
there are five possible cofactors subject to divisibility and residue tests.

The finite certificate sieves odd square divisors in the progression 8t+1
and inspects eight shifts. Below 1025 it marks progressions using repeated shifts. Above 1024
it enumerates the possible cofactors and roots in the block. The bit-shift
argument and small-prime prefilter adapt the finite-bound proof by @LordMike.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2
open Finset


private lemma one_mod_eight {r c : ℕ} (h : (r^2*c)%8 = 1) : r%2 = 1 ∧ c%8 = 1 := by
  rw [Nat.mul_mod,Nat.pow_mod] at h
  have b := Nat.mod_lt r (by decide : 0 < 8)
  have d := Nat.mod_lt c (by decide : 0 < 8)
  have table : ∀ x y : Fin 8, ((x.val^2%8)*y.val)%8 = 1 → x.val%2 = 1 ∧ y.val = 1 := by
    decide +kernel
  obtain ⟨x,y⟩ := table ⟨r%8,b⟩ ⟨c%8,d⟩ h
  exact ⟨by change (r%8)%2 = 1 at x; omega,y⟩

/-- In a window shorter than four square roots of its lower endpoint,
two odd numbers with the same squarefree part cannot occur. -/
private lemma separated {n B c r s u v : ℕ} (gap : B^2+16*B < 16*n)
    (hu : u ≤ B) (hv : v ≤ B) (hc : 0 < c) (hr : r%2 = 1) (hs : s%2 = 1)
    (er : r^2*c+u = n) (es : s^2*c+v = n) : u = v := by
  have side (x y a b : ℕ) (hx : x%2 = 1) (hy : y%2 = 1) (lt : x < y)
      (ea : x^2*c+a = n) (eb : y^2*c+b = n) (le : a ≤ B) : False := by
    have xy : x+2 ≤ y := by omega
    have inc := Nat.mul_le_mul_right c (Nat.pow_le_pow_left xy 2)
    have small : 4*(x*c) ≤ B := by nlinarith only [ea,eb,inc,le,Nat.zero_le b,Nat.zero_le c]
    have large := Nat.pow_le_pow_left small 2
    have extra : 0 ≤ (x:ℤ)^2 * c * (c-1) := by
      have : (1:ℤ) ≤ c := by exact_mod_cast hc
      positivity
    zify at ea le gap large
    nlinarith
  rcases lt_trichotomy r s with h|e|h
  · exact (side r s u v hr hs h er es hu).elim
  · subst s; omega
  · exact (side s r v u hs hr h es er hv).elim

/-- Every unsuccessful partially sieved exponent has a distinct small
squarefree cofactor. Its quotient is a square modulo any chosen modulus. -/
theorem cofactor_matching {n B M : ℕ} (mod8 : n%8 = 1) (gap : B^2+16*B < 16*n)
    (E : Finset ℕ) (window : ∀ e ∈ E, 3 ≤ e ∧ 2^e ≤ B)
    (sieved : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p^2*M ≤ n → ¬ p^2 ∣ n-2^e)
    (fail : ¬ ∃ k e : ℕ, Squarefree k ∧ n = k+2^e) (W : ℕ) :
    E.card ≤ ((range M).filter (fun c => Squarefree c ∧ c%8 = 1 ∧ c.Coprime n ∧
      ∃ e ∈ E, c ∣ n-2^e ∧ ∃ x : ℕ, x < W ∧ x^2 ≡ (n-2^e)/c [MOD W])).card ∨ W = 0 := by
  classical
  by_cases zero : W = 0
  · exact Or.inr zero
  left
  have bn : B < n := by nlinarith [Nat.zero_le (B^2)]
  have cover (e : ℕ) (he : e ∈ E) : ∃ c r : ℕ, c < M ∧ Squarefree c ∧
      c%8 = 1 ∧ c.Coprime n ∧ r%2 = 1 ∧ r^2*c+2^e = n := by
    obtain ⟨low,up⟩ := window e he
    have ep : 2^e < n := lt_of_le_of_lt up bn
    obtain ⟨c,r,hc,hr,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt ep)
    have useR : r ≠ 1 := by
      rintro rfl
      exact fail ⟨c,e,sf,by simp at eq; omega⟩
    obtain ⟨p,pp,pr⟩ := Nat.exists_prime_and_dvd useR
    have obstruction : p^2 ∣ n-2^e := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pr 2) c
    have bound : n < p^2*M := by by_contra! le; exact sieved e he p pp le obstruction
    have pc := Nat.mul_le_mul_right c (Nat.pow_le_pow_left (Nat.le_of_dvd hr pr) 2)
    have cm : c < M := by
      by_contra! le
      exact (Nat.not_le_of_gt bound) ((Nat.mul_le_mul_left (p^2) le).trans
        (pc.trans (eq.le.trans (Nat.sub_le n _))))
    have s8 : 8 ∣ 2^e := pow_dvd_pow 2 low
    have rc := one_mod_eight (r:=r) (c:=c) (by rw [eq]; omega)
    have dvd : c ∣ n-2^e := eq ▸ dvd_mul_left _ _
    have odd : n.Coprime 2 := Nat.coprime_two_right.mpr (by exact Nat.odd_iff.mpr (by omega))
    have cop := ((Nat.coprime_self_sub_right ep.le).mpr (odd.pow_right e)).coprime_dvd_right dvd
    exact ⟨c,r,cm,sf,rc.2,cop.symm,rc.1,by omega⟩
  choose! f g props using cover
  apply card_le_card_of_injOn f
  · intro e he
    obtain ⟨cm,sf,modc,cop,odd,eq⟩ := props e he
    have hc : 0 < f e := by omega
    have et := (window e he).2
    have fact : n-2^e = (g e)^2*f e := by omega
    have rem : (g e%W)^2 ≡ (n-2^e)/(f e) [MOD W] := by
      rw [fact,Nat.mul_div_cancel _ hc]
      exact (Nat.mod_modEq _ _).pow 2
    exact mem_filter.mpr ⟨mem_range.mpr cm,sf,modc,cop,e,he,fact ▸ dvd_mul_left _ _,
      g e % W,Nat.mod_lt _ (by omega),rem⟩
  · intro e he j hj same
    obtain ⟨_,_,modc,_,odd,eq⟩ := props e he
    obtain ⟨_,_,_,_,odd',eq'⟩ := props j hj
    rw [← same] at eq'
    have := separated gap (window e he).2 (window j hj).2 (by omega) odd odd' eq eq'
    exact Nat.pow_right_injective (by decide : 1 < 2) this

private lemma large_prime_square {n e : ℕ} (mod8 : n%8 = 1) (large : 153 ≤ n) (low : 3 ≤ e)
    (fits : 2^e < n) (bad : ¬Squarefree (n-2^e))
    (clear : ∀ p : ℕ, p.Prime → p^2*17 ≤ n → ¬p^2 ∣ n-2^e) :
    ∃ p : ℕ, p.Prime ∧ p^2*17>n ∧ n = p^2+2^e := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,pp,div⟩ := bad
  have dp : p^2 ∣ n-2^e := by simpa [sq] using div
  have bound : n < p^2*17 := by by_contra! le; exact clear p pp le dp
  obtain ⟨c,eq⟩ := dp
  have s8 : 8 ∣ 2^e := pow_dvd_pow 2 low
  have residue := (one_mod_eight (r:=p) (c:=c) (by rw [← eq]; omega)).2
  have small : c < 17 := by
    by_contra! h
    exact (Nat.not_le_of_gt bound) ((Nat.mul_le_mul_left (p^2) h).trans (eq.ge.trans (Nat.sub_le n _)))
  rcases (show c = 1 ∨ c = 9 by omega) with rfl|rfl
  · exact ⟨p,pp,bound,by simp at eq; omega⟩
  · exact (clear 3 (by decide) (by norm_num; omega) (by rw [eq]; exact dvd_mul_left _ _)).elim

private lemma window_bound {n : ℕ} (large : 4 ≤ n) :
    (4*(Nat.sqrt n-2))^2 + 16*(4*(Nat.sqrt n-2)) < 16*n := by
  have s : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr large
  obtain ⟨a,eq⟩ : ∃ a, Nat.sqrt n = a+2 := ⟨Nat.sqrt n-2,by omega⟩
  have wh := Nat.sqrt_le n
  rw [eq] at wh ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Four inputs whose first squarefree shift from exponent three is exactly ten. -/
theorem exponent_ten_examples :
    (Squarefree (104921657-2^10 : ℕ) ∧
      ∀ e : ℕ, 3 ≤ e → e ≤ 9 → ¬Squarefree (104921657-2^e : ℕ)) ∧
    (Squarefree (136761857-2^10 : ℕ) ∧
      ∀ e : ℕ, 3 ≤ e → e ≤ 9 → ¬Squarefree (136761857-2^e : ℕ)) ∧
    (Squarefree (437534441-2^10 : ℕ) ∧
      ∀ e : ℕ, 3 ≤ e → e ≤ 9 → ¬Squarefree (437534441-2^e : ℕ)) ∧
    (Squarefree (846361889-2^10 : ℕ) ∧
      ∀ e : ℕ, 3 ≤ e → e ≤ 9 → ¬Squarefree (846361889-2^e : ℕ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have sq : Squarefree (104921657-2^10 : ℕ) := by decide +kernel
    refine ⟨sq,?_⟩
    intro e lo hi sf
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    interval_cases e
    · exact sf 3 (by decide) (by decide)
    · exact sf 11 (by decide) (by decide)
    · exact sf 5 (by decide) (by decide)
    · exact sf 7 (by decide) (by decide)
    · exact sf 37 (by decide) (by decide)
    · exact sf 19 (by decide) (by decide)
    · exact sf 3 (by decide) (by decide)
  · have sq : Squarefree (136761857-2^10 : ℕ) := by decide +kernel
    refine ⟨sq,?_⟩
    intro e lo hi sf
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    interval_cases e
    · exact sf 3 (by decide) (by decide)
    · exact sf 23 (by decide) (by decide)
    · exact sf 5 (by decide) (by decide)
    · exact sf 7 (by decide) (by decide)
    · exact sf 13 (by decide) (by decide)
    · exact sf 19 (by decide) (by decide)
    · exact sf 3 (by decide) (by decide)
  · have sq : Squarefree (437534441-2^10 : ℕ) := by decide +kernel
    refine ⟨sq,?_⟩
    intro e lo hi sf
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    interval_cases e
    · exact sf 3 (by decide) (by decide)
    · exact sf 5 (by decide) (by decide)
    · exact sf 13 (by decide) (by decide)
    · exact sf 7 (by decide) (by decide)
    · exact sf 23 (by decide) (by decide)
    · exact sf 11 (by decide) (by decide)
    · exact sf 3 (by decide) (by decide)
  · have sq : Squarefree (846361889-2^10 : ℕ) := by decide +kernel
    refine ⟨sq,?_⟩
    intro e lo hi sf
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    interval_cases e
    · exact sf 3 (by decide) (by decide)
    · exact sf 83 (by decide) (by decide)
    · exact sf 239 (by decide) (by decide)
    · exact sf 5 (by decide) (by decide)
    · exact sf 7 (by decide) (by decide)
    · exact sf 13 (by decide) (by decide)
    · exact sf 3 (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma sieve_certificate_sound
    (good : ℕ → Bool)
    (spread : ℕ → ℕ → ℕ)
    (strike : ℕ → ℕ → ℕ → ℕ)
    (bad : ℕ → ℕ → ℕ)
    (largeRow : ℕ → ℕ → ℕ → ℕ)
    (largeRows : ℕ → ℕ → ℕ)
    (hole : ℕ → ℕ → ℕ → ℕ)
    (block : ℕ → ℕ → Bool)
    (good_eq : ∀ q, good q = (
      q ≤ 23 || (q%3 != 0 && q%5 != 0 && q%7 != 0 && q%11 != 0 &&
        q%13 != 0 && q%17 != 0 && q%19 != 0 && q%23 != 0)))
    (spread_zero : ∀ d, spread d 0 = 1)
    (spread_succ : ∀ d a, spread d (a+1) = spread d a ||| (spread d a <<< (d*2^a)))
    (strike_eq : ∀ start width q, strike start width q = (
      let d := q*q
      let f := ((d-1)/8 + d - start % d) % d
      if f < width then
        let k := (width-1-f)/d+1
        let pat := if k = 1 then 1 else spread d ((k-1).log2+1)
        pat <<< f
      else 0))
    (bad_zero : ∀ s, bad s 0 = (s <<< 1) ||| 1)
    (bad_succ : ∀ s l, bad s (l+1) = ((s <<< 2^(l+1)) ||| (2^(2^(l+1))-1)) &&& bad s l)
    (largeRow_eq : ∀ start width c, largeRow start width c = (
      let lo := max 1025 (Nat.sqrt ((8*start+1)/c))
      let hi := Nat.sqrt ((8*(start+width)+1)/c)
      (List.range (hi+1-lo)).foldl (fun acc a =>
        let q := lo+a
        let v := c*q*q
        acc ||| (if q%2 = 1 && 8*start+1 ≤ v then 1 <<< ((v-1)/8-start) else 0)) 0))
    (largeRows_eq : ∀ start width, largeRows start width = (
      (List.range ((8*(start+width)+1)/1025^2/8+1)).foldl
        (fun acc a => acc ||| largeRow start width (8*a+1)) 0))
    (hole_eq : ∀ start width x, hole start width x = (
      if start ≤ x ∧ x < start+width then 2^(x-start) else 0))
    (block_eq : ∀ w b, block w b = (
      let start := b*w-128
      let width := (b+1)*w-start
      let lo := max 1 (b*w) - start
      let high := Nat.sqrt (8*((b+1)*w)+1)
      let qs := ((List.range (min high 1024/2)).map (fun j => 2*j+3)).filter good
      let s := qs.foldl (fun s q => let row := strike start width q; if row = 0 then s else s ||| row) 0
      let allowed := hole start width 13115207 ||| hole start width 17095232 ||| hole start width 54691805 ||| hole start width 105795236
      ((bad (s ||| largeRows start width) 6 &&& ((2^(width-lo)-1) <<< lo)) ||| allowed) == allowed))
    (table : ∀ (a : Fin 32) (z : Fin 16), block 262144 (a.val*16+z.val) = true) :
    ∀ n : ℕ, n%8 = 1 → 1 < n → n < 1073741824 →
    ∃ k e : ℕ, Squarefree k ∧ 3 ≤ e ∧ e ≤ (if n = 104921657 ∨ n = 136761857 ∨ n = 437534441 ∨ n = 846361889 then 10 else 9) ∧ n = k+2^e := by
  have spread_hit (d : ℕ) : ∀ a j, j < 2^a → (spread d a).testBit (d*j) = true := by
    intro a
    induction a with
    | zero =>
      intro j hj
      have : j = 0 := by simpa using hj
      subst j
      simp [spread_zero]
    | succ a ih =>
      intro j hj
      rw [spread_succ]
      change (spread d a ||| (spread d a <<< (d*2^a))).testBit (d*j) = true
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases h : j < 2^a
      · exact Or.inl (ih j h)
      · apply Or.inr
        have le := Nat.mul_le_mul_left d (Nat.le_of_not_gt h)
        rw [Nat.testBit_shiftLeft]
        simp only [le,decide_true,Bool.true_and,← Nat.mul_sub]
        apply ih
        rw [pow_succ] at hj
        omega

  have fold_mark (f : ℕ → ℕ) (xs : List ℕ) (s i : ℕ)
      (h : s.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true) :
      (xs.foldl (fun acc x => acc ||| f x) s).testBit i = true := by
    induction xs generalizing s with
    | nil => simpa using h
    | cons a xs ih =>
      apply ih
      simpa [Nat.testBit_or,or_assoc] using h

  have large_hit {start width q c r : ℕ} (qbig : 1025 ≤ q) (odd : q%2 = 1)
      (before : start ≤ r) (after_ : r < start+width)
      (eq : 8*r+1 = c*q*q) (res : c%8 = 1) :
      (largeRows start width).testBit (r-start) = true := by
    let N := 8*(start+width)+1
    let lo := max 1025 (Nat.sqrt ((8*start+1)/c))
    let hi := Nat.sqrt (N/c)
    have cp : 0 < c := by omega
    have upper : c*q^2 ≤ N := by dsimp [N]; rw [sq,← Nat.mul_assoc,←eq]; omega
    have lower : 8*start+1 ≤ c*(q*q) := by rw [←Nat.mul_assoc,←eq]; omega
    have fh : q ≤ hi := by
      apply Nat.le_sqrt.mpr
      exact (Nat.le_div_iff_mul_le cp).mpr (by simpa [sq,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using upper)
    have fl : lo ≤ q := by
      apply max_le qbig
      have bound := Nat.div_le_of_le_mul lower
      exact (Nat.sqrt_le_sqrt bound).trans_eq (Nat.sqrt_eq q)
    have cb : c ≤ N/1025^2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left qbig 2)).trans upper
    rw [largeRows_eq]
    apply fold_mark
    refine Or.inr ⟨c/8,List.mem_range.mpr (by dsimp [N] at cb; omega),?_⟩
    have ce : 8*(c/8)+1 = c := by omega
    rw [ce,largeRow_eq]
    let mark := fun a : ℕ =>
      let x := lo+a
      let v := c*x*x
      if x%2 = 1 && 8*start+1 ≤ v then 1 <<< ((v-1)/8-start) else 0
    change (((List.range (hi+1-lo)).foldl (fun acc a => acc ||| mark a) 0).testBit (r-start)) = true
    apply fold_mark
    refine Or.inr ⟨q-lo,List.mem_range.mpr (by omega),?_⟩
    have qa : lo+(q-lo) = q := by omega
    simp [mark,qa,odd,← eq,before,Nat.testBit_shiftLeft]

  have good_of_prime (p : Nat) (hp : p.Prime) : good p = true := by
    by_cases h : p ≤ 23
    · simp [good_eq, h]
    · have h2 : p % 2 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0); omega
      have h3 : p % 3 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
      have h5 : p % 5 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0); omega
      have h7 : p % 7 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0); omega
      have h11 : p % 11 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h0); omega
      have h13 : p % 13 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h0); omega
      have h17 : p % 17 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 17 (Nat.dvd_of_mod_eq_zero h0); omega
      have h19 : p % 19 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 19 (Nat.dvd_of_mod_eq_zero h0); omega
      have h23 : p % 23 ≠ 0 := fun h0 => by have := hp.eq_one_or_self_of_dvd 23 (Nat.dvd_of_mod_eq_zero h0); omega
      rw [good_eq]
      simp [h] <;> omega

  have term_false (S l n : Nat) (h : ((S <<< 2^l) ||| (2^(2^l)-1)).testBit n = false) :
      2^l ≤ n ∧ S.testBit (n - 2^l) = false := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
    by_cases hl : 2^l ≤ n
    · refine ⟨hl, ?_⟩
      have hl' : ¬ n < 2^l := Nat.not_lt.mpr hl
      simpa [hl, hl'] using h
    · have hl' : n < 2^l := Nat.lt_of_not_le hl
      simp [hl, hl'] at h

  have residue_shift (start i d a : ℕ) (hd : 0 < d) (ha : a < d) (hit : (start+i)%d = a) :
      i%d = (a+d-start%d)%d := by
    have h : (start%d+i)%d = a := by simpa only [Nat.mod_add_mod] using hit
    have s := Nat.mod_lt start hd
    have e : i+d = (start%d+i)+(d-start%d) := by omega
    calc
      i%d = (i+d)%d := by simp
      _ = ((start%d+i)+(d-start%d))%d := by rw [e]
      _ = (((start%d+i)%d)+(d-start%d))%d := (Nat.mod_add_mod _ _ _).symm
      _ = (a+(d-start%d))%d := by rw [h]
      _ = (a+d-start%d)%d := by congr 1; omega

  have strike_sound (start width q i : ℕ) (qpos : 1 < q) (iq : i < width)
      (hit : (start+i)%(q*q) = (q*q-1)/8) : (strike start width q).testBit i = true := by
    let d := q*q
    let a := (d-1)/8
    let f := (a+d-start%d)%d
    have hd : 0 < d := by dsimp [d]; positivity
    have hf : i%d = f := residue_shift start i d a hd (by dsimp [a]; omega) hit
    have fi : f ≤ i := hf ▸ Nat.mod_le i d
    have sum := Nat.mod_add_div i d
    rw [hf] at sum
    rw [strike_eq]
    change (if f < width then
        (if (width-1-f)/d+1 = 1 then 1 else spread d (((width-1-f)/d).log2+1)) <<< f
        else 0).testBit i = true
    rw [if_pos (by omega),Nat.testBit_shiftLeft]
    simp only [fi,decide_true,Bool.true_and]
    have bound : i/d ≤ (width-1-f)/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm]
      omega
    split
    · rename_i one
      have zero : (width-1-f)/d = 0 := Nat.succ.inj one
      rw [zero] at bound
      have ez := Nat.eq_zero_of_le_zero bound
      have : i = f := by simpa only [ez,Nat.mul_zero,Nat.add_zero] using sum.symm
      simp [this]
    · have hj := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((width-1-f)/d)
      rw [← Nat.log2_eq_log_two] at hj
      rw [show i-f = d*(i/d) by omega]
      exact spread_hit d _ _ (lt_of_le_of_lt bound hj)

  have prime_residue {q r : ℕ} (qp : Nat.Prime q) (dv : q*q ∣ 8*r+1) :
      q%2 = 1 ∧ r%(q*q) = (q*q-1)/8 := by
    obtain ⟨z,zval⟩ := dv
    have qo : q%2 = 1 := by
      rcases qp.eq_two_or_odd with e|h
      · subst q; omega
      · exact h
    have q8 : q*q%8 = 1 := by
      rw [Nat.mul_mod]
      have b := Nat.mod_lt q (by decide : 0 < 8)
      interval_cases h : q%8 <;> norm_num <;> omega
    have eq8 := congrArg (fun t : ℕ => t%8) zval
    have zr : z%8 = 1 := by
      change (8*r+1)%8 = (q*q*z)%8 at eq8
      rw [Nat.mul_mod (q*q),q8,one_mul,Nat.mod_mod] at eq8
      omega
    have qpos := qp.pos
    have dpos : 0 < q*q := Nat.mul_pos qpos qpos
    let d := q*q
    have dq : d = 8*((d-1)/8)+1 := by change d%8 = 1 at q8; omega
    have zz : z = 8*(z/8)+1 := by omega
    have rr : r = d*(z/8)+(d-1)/8 := by
      change 8*r+1 = d*z at zval
      conv_rhs at zval => rw [zz]
      nlinarith only [zval,dq]
    refine ⟨qo,?_⟩
    change r%d = (d-1)/8
    conv_lhs => rw [rr]
    simp [Nat.mod_eq_of_lt (show (d-1)/8 < d by dsimp [d]; omega)]

  have fold_hit (start width i : ℕ) (qs : List ℕ) (seed : ℕ)
      (src : seed.testBit i = true ∨ ∃ q ∈ qs, (strike start width q).testBit i = true) :
      (qs.foldl (fun s q => let row := strike start width q; if row = 0 then s else s ||| row) seed).testBit i = true := by
    induction qs generalizing seed with
    | nil => simpa using src
    | cons a qs ih =>
      apply ih
      by_cases zero : strike start width a = 0
      · simpa [zero] using src
      · simpa [zero,Nat.testBit_or,or_assoc] using src

  have block_sound {w b t : ℕ} (wpos : 0 < w) (tpos : 0 < t)
      (beginning : b*w ≤ t) (stop : t < (b+1)*w) (outside : t ≠ 13115207 ∧ t ≠ 17095232 ∧ t ≠ 54691805 ∧ t ≠ 105795236) (ok : block w b = true) :
      ∃ k e : ℕ, Squarefree k ∧ 3 ≤ e ∧ e ≤ 9 ∧ 8*t+1 = k+2^e := by
    let start := b*w-128
    let width := (b+1)*w-start
    let lo := max 1 (b*w)-start
    let i := t-start
    let high := Nat.sqrt (8*((b+1)*w)+1)
    let qs := ((List.range (min high 1024/2)).map (fun j => 2*j+3)).filter good
    let s := qs.foldl (fun s q => let row := strike start width q; if row = 0 then s else s ||| row) 0
    let marked := s ||| largeRows start width
    have il : lo ≤ i := by dsimp [i,lo,start]; omega
    have iw : i < width := by dsimp [i,width,start]; omega
    let allowed := hole start width 13115207 ||| hole start width 17095232 ||| hole start width 54691805 ||| hole start width 105795236
    have off (x : ℕ) (hx : t ≠ x) : (hole start width x).testBit i = false := by
      rw [hole_eq]
      split
      · apply Nat.testBit_two_pow_of_ne
        dsimp [i]
        omega
      · simp
    have absent : allowed.testBit i = false := by
      obtain ⟨ha,hb,hc,hd⟩ := outside
      simp only [allowed,Nat.testBit_or,off _ ha,off _ hb,off _ hc,off _ hd,Bool.or_self]
    rw [block_eq] at ok
    change (((bad marked 6 &&& ((2^(width-lo)-1) <<< lo)) ||| allowed) == allowed) = true at ok
    have bits := congrArg (fun z : ℕ => z.testBit i) (beq_iff_eq.mp ok)
    have badBit : (bad marked 6).testBit i = false := by
      simpa [Nat.testBit_or,absent,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,il,
        show i-lo < width-lo by omega] using bits
    have pick : ∀ L : ℕ, (bad marked L).testBit i = false →
        ∃ j, j ≤ L ∧ 2^j ≤ i ∧ marked.testBit (i-2^j) = false := by
      intro L
      induction L with
      | zero =>
        intro h
        refine ⟨0,by omega,?_⟩
        rw [bad_zero] at h
        exact term_false marked 0 i h
      | succ L ih =>
        intro h
        rw [bad_succ] at h
        change ((((marked <<< 2^(L+1)) ||| (2^(2^(L+1))-1)) &&& bad marked L).testBit i) = false at h
        rw [Nat.testBit_and,Bool.and_eq_false_iff] at h
        rcases h with x|x
        · have z := term_false marked (L+1) i x
          exact ⟨L+1,le_rfl,z⟩
        · obtain ⟨j,le,hj,bt⟩ := ih x
          exact ⟨j,by omega,hj,bt⟩
    obtain ⟨j,jl,ji,bt⟩ := pick 6 badBit
    let r := t-2^j
    have tr : t = start+i := by dsimp [i,start]; omega
    have rem : r = start+(i-2^j) := by dsimp [r]; omega
    refine ⟨8*r+1,j+3,?_,by omega,by omega,?_⟩
    · by_contra ns
      rw [Nat.squarefree_iff_prime_squarefree] at ns
      push Not at ns
      obtain ⟨q,qp,qd⟩ := ns
      obtain ⟨qo,qr⟩ := prime_residue qp qd
      have small := Nat.le_of_dvd (Nat.zero_lt_succ (8*r)) qd
      have upper : r ≤ (b+1)*w := (Nat.sub_le t _).trans stop.le
      have sqBound : q*q ≤ 8*((b+1)*w)+1 := small.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 upper) 1)
      have qh : q ≤ high := Nat.le_sqrt.mpr sqBound
      have q3 : 3 ≤ q := by have := qp.two_le; omega
      have h : marked.testBit (i-2^j) = true := by
        rw [show marked = s ||| largeRows start width by rfl,Nat.testBit_or,Bool.or_eq_true]
        by_cases low : q ≤ 1024
        · left
          have qm := le_min qh low
          have member : q ∈ qs := by
            refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(q-3)/2,List.mem_range.mpr (by omega),by omega⟩,good_of_prime q qp⟩
          have hit := strike_sound start width q (i-2^j) qp.one_lt ((Nat.sub_le i _).trans_lt iw) (by simpa [← rem] using qr)
          exact fold_hit start width (i-2^j) qs 0 (Or.inr ⟨q,member,hit⟩)
        · right
          obtain ⟨c,eq⟩ := qd
          have fact : 8*r+1 = c*q*q := by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using eq
          have cres := (one_mod_eight (r:=q) (c:=c) (by rw [sq,← eq]; omega)).2
          have before : start ≤ r := by omega
          have after_ : r < start+width := rem.trans_lt (Nat.add_lt_add_left ((Nat.sub_le i _).trans_lt iw) start)
          have hit := large_hit (by omega : 1025 ≤ q) qo before after_ fact cres
          simpa only [show r-start = i-2^j by omega] using hit
      exact Bool.false_ne_true (bt.symm.trans h)
    · rw [pow_add]; norm_num
      dsimp [r]
      omega

  have checked (b : Fin 512) : block 262144 b.val = true := by
    have h := table ⟨b.val/16,by omega⟩ ⟨b.val%16,by omega⟩
    change block 262144 (b.val/16*16+b.val%16) = true at h
    have eq : b.val/16*16+b.val%16 = b.val := by omega
    simpa only [eq] using h
  intro n res two small
  by_cases exceptional : n = 104921657 ∨ n = 136761857 ∨ n = 437534441 ∨ n = 846361889
  · have sf : Squarefree (n-2^10) := by
      rcases exceptional with rfl|rfl|rfl|rfl
      · exact exponent_ten_examples.1.1
      · exact exponent_ten_examples.2.1.1
      · exact exponent_ten_examples.2.2.1.1
      · exact exponent_ten_examples.2.2.2.1
    have fit : 2^10 ≤ n := by rcases exceptional with rfl|rfl|rfl|rfl <;> decide
    exact ⟨n-2^10,10,sf,by decide,by simp [exceptional],(Nat.sub_add_cancel fit).symm⟩
  rw [if_neg exceptional]
  let t := n/8
  let b := t/262144
  have nt : 8*t+1 = n := by
    have := Nat.mod_add_div n 8
    dsimp [t]; omega
  have tb : b < 512 := by dsimp [b,t]; omega
  have lo : b*262144 ≤ t := Nat.div_mul_le_self t _
  have hi : t < (b+1)*262144 := by
    have h := Nat.lt_mul_div_succ t (by decide : 0 < 262144)
    simpa [b,Nat.mul_comm] using h
  obtain ⟨k,e,sf,el,eu,eq⟩ := block_sound (by decide : 0 < 262144) (by omega) lo hi (by omega) (checked ⟨b,tb⟩)
  exact ⟨k,e,sf,el,eu,nt.symm.trans eq⟩




set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma certified_blocks (a : Fin 32) (b : Fin 16) : (
    let good (q : ℕ) : Bool :=
      q ≤ 23 || (q%3 != 0 && q%5 != 0 && q%7 != 0 && q%11 != 0 &&
        q%13 != 0 && q%17 != 0 && q%19 != 0 && q%23 != 0)

    let spread (d a : ℕ) : ℕ :=
      Nat.rec 1 (fun h prev => prev ||| (prev <<< (d*2^h))) a

    let strike (start width q : ℕ) : ℕ :=
      let d := q*q
      let f := ((d-1)/8 + d - start % d) % d
      if f < width then
        let k := (width-1-f)/d+1
        let pat := if k = 1 then 1 else spread d ((k-1).log2+1)
        pat <<< f
      else 0

    let bad (s L : ℕ) : ℕ := Nat.rec ((s <<< 1) ||| 1)
      (fun l prev => ((s <<< 2^(l+1)) ||| (2^(2^(l+1))-1)) &&& prev) L

    let largeRow (start width c : ℕ) : ℕ :=
      let lo := max 1025 (Nat.sqrt ((8*start+1)/c))
      let hi := Nat.sqrt ((8*(start+width)+1)/c)
      (List.range (hi+1-lo)).foldl (fun acc a =>
        let q := lo+a
        let v := c*q*q
        acc ||| (if q%2 = 1 && 8*start+1 ≤ v then 1 <<< ((v-1)/8-start) else 0)) 0

    let largeRows (start width : ℕ) : ℕ :=
      (List.range ((8*(start+width)+1)/1025^2/8+1)).foldl
        (fun acc a => acc ||| largeRow start width (8*a+1)) 0

    let hole (start width x : ℕ) : ℕ :=
      if start ≤ x ∧ x < start+width then 2^(x-start) else 0
    let block (w b : ℕ) : Bool :=
      let start := b*w-128
      let width := (b+1)*w-start
      let lo := max 1 (b*w) - start
      let high := Nat.sqrt (8*((b+1)*w)+1)
      let qs := ((List.range (min high 1024/2)).map (fun j => 2*j+3)).filter good
      let s := qs.foldl (fun s q => let row := strike start width q; if row = 0 then s else s ||| row) 0
      let allowed := hole start width 13115207 ||| hole start width 17095232 ||| hole start width 54691805 ||| hole start width 105795236
      ((bad (s ||| largeRows start width) 6 &&& ((2^(width-lo)-1) <<< lo)) ||| allowed) == allowed
    block 262144 (a.val*16+b.val)) = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bounded_exponents : ∀ n : ℕ, n%8 = 1 → 1 < n → n < 1073741824 →
    ∃ k e : ℕ, Squarefree k ∧ 3 ≤ e ∧ e ≤ (if n = 104921657 ∨ n = 136761857 ∨ n = 437534441 ∨ n = 846361889 then 10 else 9) ∧ n = k+2^e := by
  let good (q : ℕ) : Bool :=
    q ≤ 23 || (q%3 != 0 && q%5 != 0 && q%7 != 0 && q%11 != 0 &&
      q%13 != 0 && q%17 != 0 && q%19 != 0 && q%23 != 0)

  let spread (d a : ℕ) : ℕ :=
    Nat.rec 1 (fun h prev => prev ||| (prev <<< (d*2^h))) a

  let strike (start width q : ℕ) : ℕ :=
    let d := q*q
    let f := ((d-1)/8 + d - start % d) % d
    if f < width then
      let k := (width-1-f)/d+1
      let pat := if k = 1 then 1 else spread d ((k-1).log2+1)
      pat <<< f
    else 0

  let bad (s L : ℕ) : ℕ := Nat.rec ((s <<< 1) ||| 1)
    (fun l prev => ((s <<< 2^(l+1)) ||| (2^(2^(l+1))-1)) &&& prev) L

  let largeRow (start width c : ℕ) : ℕ :=
    let lo := max 1025 (Nat.sqrt ((8*start+1)/c))
    let hi := Nat.sqrt ((8*(start+width)+1)/c)
    (List.range (hi+1-lo)).foldl (fun acc a =>
      let q := lo+a
      let v := c*q*q
      acc ||| (if q%2 = 1 && 8*start+1 ≤ v then 1 <<< ((v-1)/8-start) else 0)) 0

  let largeRows (start width : ℕ) : ℕ :=
    (List.range ((8*(start+width)+1)/1025^2/8+1)).foldl
      (fun acc a => acc ||| largeRow start width (8*a+1)) 0

  let hole (start width x : ℕ) : ℕ :=
    if start ≤ x ∧ x < start+width then 2^(x-start) else 0
  let block (w b : ℕ) : Bool :=
    let start := b*w-128
    let width := (b+1)*w-start
    let lo := max 1 (b*w) - start
    let high := Nat.sqrt (8*((b+1)*w)+1)
    let qs := ((List.range (min high 1024/2)).map (fun j => 2*j+3)).filter good
    let s := qs.foldl (fun s q => let row := strike start width q; if row = 0 then s else s ||| row) 0
    let allowed := hole start width 13115207 ||| hole start width 17095232 ||| hole start width 54691805 ||| hole start width 105795236
    ((bad (s ||| largeRows start width) 6 &&& ((2^(width-lo)-1) <<< lo)) ||| allowed) == allowed
  exact sieve_certificate_sound good spread strike bad largeRow largeRows hole block
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl)
    certified_blocks

private lemma five_values {c : ℕ} (le : c < 65) (sf : Squarefree c) (res : c%8 = 1) :
    c ∈ ({1,17,33,41,57} : Finset ℕ) := by
  have table : ∀ i : Fin 65, Squarefree i.val → i.val%8 = 1 →
      i.val ∈ ({1,17,33,41,57} : Finset ℕ) := by decide +kernel
  exact table ⟨c,le⟩ sf res

/-- The branch in which every tested shift has a small prime-square divisor.
Initial segments may also be sieved at the smaller prime threshold 65p² ≤ n.
Any surviving subset must then fit into five possible squarefree cofactors. -/
def H1 : Prop :=
  ∀ n : ℕ, 1073741824 ≤ n → n%8 = 1 →
    (∀ e : ℕ, 3 ≤ e → 2^e ≤ 4*(Nat.sqrt n-2) →
      ∃ p : ℕ, p.Prime ∧ p^2*17 ≤ n ∧ p^2 ∣ n-2^e) →
    (∀ (E : Finset ℕ) (W : ℕ), 0 < W →
      (∀ e ∈ E, 3 ≤ e ∧ 2^e ≤ 4*(Nat.sqrt n-2)) →
      (∀ e ∈ E, ∀ p : ℕ, p.Prime → p^2*65 ≤ n → ¬p^2 ∣ n-2^e) →
      E.card ≤ (({1,17,33,41,57} : Finset ℕ).filter (fun c => c.Coprime n ∧
        ∃ e ∈ E, c ∣ n-2^e ∧ ∃ x : ℕ, x < W ∧ x^2 ≡ (n-2^e)/c [MOD W])).card) →
    ∃ k l : ℕ, Squarefree k ∧ n = k+2^l

/-- The other branch consists of a prime square plus a single power of two.
Every other exponent in the short window has an explicit small obstruction. -/
def H2 : Prop :=
  ∀ n p j : ℕ, 1073741824 ≤ n → n%8 = 1 → p.Prime → 3 ≤ j →
    2^j ≤ 4*(Nat.sqrt n-2) → n = p^2+2^j → n < p^2*17 →
    (∀ e : ℕ, 3 ≤ e → 2^e ≤ 4*(Nat.sqrt n-2) → e ≠ j →
      ∃ q : ℕ, q.Prime ∧ q^2*17 ≤ n ∧ q^2 ∣ n-2^e) →
    ∃ k l : ℕ, Squarefree k ∧ n = k+2^l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1.H1 := by
  classical
  intro h1 h2 n mod8 two
  by_cases small : n < 1073741824
  · obtain ⟨k,e,sf,_,_,eq⟩ := bounded_exponents n mod8 two small
    exact ⟨k,e,sf,eq⟩
  by_contra fail
  let B := 4*(Nat.sqrt n-2)
  have gap : B^2+16*B < 16*n := window_bound (by omega)
  have bn : B < n := by nlinarith [Nat.zero_le (B^2)]
  have bad (e : ℕ) (up : 2^e ≤ B) : ¬Squarefree (n-2^e) :=
    fun sf => fail ⟨_,e,sf,(Nat.sub_add_cancel (up.trans bn.le)).symm⟩
  by_cases all : ∀ e : ℕ, 3 ≤ e → 2^e ≤ B → ∃ p : ℕ, p.Prime ∧ p^2*17 ≤ n ∧ p^2 ∣ n-2^e
  · apply fail
    refine h1 n (by omega) mod8 all ?_
    intro E W pos fit sieve
    have c := (cofactor_matching mod8 gap E fit sieve fail W).resolve_right (by omega)
    refine c.trans (card_le_card ?_)
    intro v hv
    obtain ⟨range,sf,res,cop,witness⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨five_values (mem_range.mp range) sf res,cop,witness⟩
  · push Not at all
    obtain ⟨j,jl,ju,no⟩ := all
    obtain ⟨p,pp,bound,eq⟩ := large_prime_square mod8 (by omega) jl (ju.trans_lt bn) (bad j ju) no
    have odd {r e : ℕ} (low : 3 ≤ e) (eqn : n = r^2+2^e) : r%2 = 1 := by
      have s8 : 8 ∣ 2^e := pow_dvd_pow 2 low
      exact (one_mod_eight (r:=r) (c:=1) (by rw [mul_one]; omega)).1
    apply fail
    refine h2 n p j (by omega) mod8 pp jl ju eq bound ?_
    intro e el eu other
    by_contra! clear
    obtain ⟨q,_,_,eq'⟩ := large_prime_square mod8 (by omega) el (eu.trans_lt bn) (bad e eu) clear
    have same := separated (c:=1) gap eu ju (by decide) (odd el eq') (odd jl eq)
      (by simpa using eq'.symm) (by simpa using eq.symm)
    exact other (Nat.pow_right_injective (by decide : 1 < 2) same)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2
