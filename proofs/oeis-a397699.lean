import OMAStatements.S_oeis_a397699
import Mathlib

/-!
# Every prime wins a decimal digit insertion

Proof of the conjecture in OEIS A397699 by @samyycX.
Write the input in two decimal blocks. The unchanged block permits a count of simultaneous
congruences. The number of unfavorable inputs is exponentially smaller than the supply.
-/

namespace OMA.DigitInsert

open OMA.S_oeis_a397699

/-- Insert digit `d` at position `j` counting from the units digit. -/
def ins (n j d : ℕ) : ℕ := (10 * (n / 10 ^ j) + d) * 10 ^ j + n % 10 ^ j

theorem mem_cand_ins {n m : ℕ} (hm : m ∈ cand n) :
    ∃ j d : ℕ, j ≤ (Nat.digits 10 n).length ∧ d < 10 ∧ m = ins n j d := by
  obtain ⟨hm, _⟩ := Finset.mem_filter.mp hm
  obtain ⟨⟨j, d⟩, h, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hj, hd⟩ := Finset.mem_product.mp h
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨j, d, hj', Finset.mem_range.mp hd, ?_⟩
  dsimp only
  rw [List.append_assoc, List.singleton_append, Nat.ofDigits_append, Nat.ofDigits_cons,
    List.length_take, Nat.min_eq_left hj', ← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide),
    ← Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)]
  unfold ins
  ring

theorem ten_mul_mem_cand {n : ℕ} (hn : 0 < n) : 10*n ∈ cand n := by
  have hl : Nat.digits 10 (10*n) = 0 :: Nat.digits 10 n := by
    simpa using Nat.digits_add 10 (by decide) 0 n (by decide) (Or.inr hn.ne')
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(0,0), ?_, ?_⟩, by simp [hl]⟩
  · simp
  · simp [Nat.ofDigits_cons, Nat.ofDigits_digits]

theorem ins_eq_add (n j d : ℕ) :
    ins n j d = n + (9 * (n / 10^j) + d) * 10^j := by
  unfold ins
  have he := Nat.div_add_mod n (10 ^ j)
  linear_combination he

theorem ins_injective (j d : ℕ) : Function.Injective (fun n => ins n j d) := by
  apply StrictMono.injective
  intro a b hab
  simp only [ins_eq_add]
  exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right hab.le)) _))

theorem ins_low {A B L j d : ℕ} (hj : j ≤ L) :
    ins (A * 10^L + B) j d = 10*A*10^L + ins B j d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add]
  have h : (A * (10 ^ j * 10 ^ k) + B) / 10 ^ j = A * 10 ^ k + B / 10 ^ j := by
    rw [show A * (10^j * 10^k) + B = B + 10^j * (A * 10^k) by ring,
      Nat.add_mul_div_left _ _ (by positivity)]
    omega
  simp only [ins_eq_add, h]
  ring

theorem ins_high {A B L j d : ℕ} (hj : L ≤ j) (hB : B < 10^L) :
    ins (A * 10^L + B) j d = ins A (j-L) d * 10^L + B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  have h : (A * 10 ^ L + B) / 10 ^ (L + k) = A / 10 ^ k := by
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      show A * 10^L + B = B + 10^L * A by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB, Nat.zero_add]
  simp only [ins_eq_add]
  rw [h, pow_add]
  ring

theorem digitLength_le {n k : ℕ} (hn : n < 10^k) : (Nat.digits 10 n).length ≤ k :=
  (Nat.digits_length_le_iff (by decide) n).mpr hn

theorem ins_lt_pow {n j d k : ℕ} (hn : n < 10^k) (hj : j ≤ k) (hd : d < 10) :
    ins n j d < 10 * 10^k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hc : 0 < 10^j := by positivity
  have hq : n / 10^j < 10^t := (Nat.div_lt_iff_lt_mul hc).mpr (by simpa [pow_add, Nat.mul_comm] using hn)
  have hr := Nat.mod_lt n hc
  calc
    ins n j d < (10*(n / 10^j) + d + 1) * 10^j := by
      unfold ins
      simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_lt_add_left hr ((10 * (n / 10 ^ j) + d) * 10 ^ j)
    _ ≤ (10*10^t) * 10^j := Nat.mul_le_mul_right _ (by omega)
    _ = 10*10^(j+t) := by rw [pow_add]; ring

end OMA.DigitInsert

namespace OMA.DigitInsert
open Finset
def words (H : ℕ) : Finset (ℕ × ℕ) := range H ×ˢ range H
def val (H : ℕ) (v : ℕ × ℕ) := v.1*H+v.2
def bad (H p q t j d : ℕ) :=
  (words H).filter (fun v => p^t ∣ val H v ∧ 0 < ins (val H v) j d ∧ q^t ∣ ins (val H v) j d)
end OMA.DigitInsert

namespace OMA.DigitInsert

private theorem affine_modeq {P c h x y : ℕ} (hh : h.Coprime P)
    (hx : P ∣ c + h*x) (hy : P ∣ c + h*y) : x ≡ y [MOD P] := by
  apply Nat.ModEq.cancel_left_of_coprime hh.symm
  apply Nat.ModEq.add_left_cancel' c
  exact (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm

private theorem card_range_congruent_upper {H M : ℕ} {f : ℕ → Prop} [DecidablePred f]
    (hcon : ∀ x y, f x → f y → x ≡ y [MOD M]) :
    ((Finset.range H).filter f).card ≤ H / M + 1 := by
  rw [← Finset.card_range (H/M+1)]
  apply Finset.card_le_card_of_injOn (fun x => x / M)
  · intro x hx
    obtain ⟨hx, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hx).le))
  · intro x hx y hy hdiv
    have hmod := hcon x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    change x % M = y % M at hmod
    have h1 := Nat.div_add_mod x M
    have h2 := Nat.div_add_mod y M
    dsimp only at hdiv
    rw [hdiv, hmod] at h1
    omega

theorem card_affine_upper {H P c h : ℕ} (_hP : 0 < P) (hh : h.Coprime P) :
    ((Finset.range H).filter (fun x => P ∣ c+h*x)).card ≤ H/P+1 :=
  card_range_congruent_upper (fun _ _ => affine_modeq hh)

theorem card_affine_pair_upper {H P Q c d h k : ℕ} (_hP : 0<P) (_hQ : 0<Q)
    (hpq : P.Coprime Q) (hh : h.Coprime P) (hk : k.Coprime Q) :
    ((Finset.range H).filter (fun x => P ∣ c+h*x ∧ Q ∣ d+k*x)).card ≤ H/(P*Q)+1 := by
  apply card_range_congruent_upper
  intro x y hx hy
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp
    ⟨affine_modeq hh hx.1 hy.1, affine_modeq hk hx.2 hy.2⟩

end OMA.DigitInsert

namespace OMA.DigitInsert

private theorem square_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h := Nat.mul_le_mul_right n hn
    nlinarith

/-- Simultaneously choose the exponent, the decimal digit bound, and a bound
on the base of every competing power in the resulting numerical interval. -/
theorem exists_scale (p : ℕ) : ∃ C t : ℕ, 0 < C ∧ 1 ≤ t ∧ 2*p^2 ≤ 10^C ∧
    1200 * (2*(C*t)+1) * (10^(2*C+1)+1) < 2^t ∧
    p^t*(2*p)^t ≤ 10^(C*t) ∧
    ∀ q : ℕ, q^t ≤ 10*(10^(C*t))^2 → q ≤ 10^(2*C+1) := by
  let C := 2*p^2+1
  let cap := (10:ℕ)^(2*C+1)
  let A := 1200*(2*C+1)*(cap+1)
  let t := A+4
  have hC : 0 < C := by dsimp [C]; omega
  have ht : 4 ≤ t := by dsimp [t]; omega
  have hA : A < t := by dsimp [t]; omega
  have hbase : 2*p^2 ≤ 10^C := by
    calc 2*p^2 ≤ C := by dsimp [C]; omega
      _ ≤ 2^C := (Nat.lt_two_pow_self).le
      _ ≤ 10^C := Nat.pow_le_pow_left (by decide) C
  refine ⟨C, t, hC, by omega, hbase, ?_, ?_, ?_⟩
  · change 1200*(2*(C*t)+1)*(cap+1) < 2^t
    have hlin : 2*(C*t)+1 ≤ (2*C+1)*t := by nlinarith
    calc
      1200*(2*(C*t)+1)*(cap+1) ≤ 1200*((2*C+1)*t)*(cap+1) := by gcongr
      _ = A*t := by dsimp [A]; ring
      _ < t^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hA (by omega : 0<t)
      _ ≤ 2^t := square_le_two_pow ht
  · rw [←mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm] using hbase) t
  · intro q hq
    have hten : 10 ≤ (10:ℕ)^t := by
      calc 10 = (10:ℕ)^1 := by norm_num
           _ ≤ 10^t := Nat.pow_le_pow_right (by decide) (by omega)
    apply le_of_pow_le_pow_left₀ (n:=t) (by omega) (Nat.zero_le _)
    calc
      q^t ≤ 10*(10^(C*t))^2 := hq
      _ ≤ 10^t*(10^(C*t))^2 := Nat.mul_le_mul_right _ hten
      _ = (10^(2*C+1))^t := by
        simp only [←pow_mul, ←pow_add]
        congr 1
        ring
end OMA.DigitInsert

namespace OMA.DigitInsert

open Finset OMA.S_oeis_a397699

private theorem val_lt_sq {H : ℕ} {v : ℕ × ℕ} (hv : v ∈ words H) : val H v < H^2 := by
  obtain ⟨a,b⟩ := v
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hv
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have h := Nat.mul_le_mul_right H (show a+1 ≤ H by omega)
  simp only [add_mul, one_mul] at h
  change a*H+b < H^2
  rw [sq]
  omega

private theorem val_injOn_words {H : ℕ} : (words H : Set (ℕ × ℕ)).InjOn (val H) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have hb := mem_range.mp (Finset.mem_product.mp hab).2
  have hd := mem_range.mp (Finset.mem_product.mp hcd).2
  change a*H+b = c*H+d at he
  have hf := congrArg (fun z => z % H) he
  simp [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at hf
  subst d
  have hH : H > 0 := by omega
  have := Nat.eq_of_mul_eq_mul_right hH (Nat.add_right_cancel he)
  subst c
  rfl

theorem bad_large {p q t L j d : ℕ} (hlarge : 2*p ≤ q) (hj : j ≤ 2*L) (hd : d < 10) :
    (bad (10^L) p q t j d).card * (p^t * 2^t) ≤ 10*(10^L)^2 := by
  let H := 10^L
  have hpow : H^2 = 10^(2*L) := by rw [show 2*L = L*2 by omega, pow_mul]
  have hcard : (bad H p q t j d).card ≤ 10*H^2 / q^t := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply Finset.card_le_card_of_injOn (fun v => ins (val H v) j d)
    · intro v hv
      obtain ⟨hw, _, hp, hq⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp, ?_⟩, hq⟩
      have ht := val_lt_sq hw
      rw [hpow] at ht ⊢
      exact (ins_lt_pow ht hj hd).le
    · intro v hv w hw he
      exact val_injOn_words (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
        (ins_injective j d he)
  have hscale : p^t * 2^t ≤ q^t := by rw [← mul_pow, mul_comm]; exact Nat.pow_le_pow_left hlarge _
  exact (Nat.mul_le_mul hcard hscale).trans (Nat.div_mul_le_self _ _)

theorem wins_two : ∃ n : ℕ, 1 ≤ n ∧ ∃ m ∈ cand n, 2 ∈ m.primeFactors ∧
    ∀ m' ∈ cand n, ∀ q ∈ m'.primeFactors,
      m'.factorization q < m.factorization 2 ∨ (m'.factorization q = m.factorization 2 ∧ q ≤ 2) := by
  refine ⟨2, by decide, 32, ?_⟩
  decide +kernel

theorem wins_five : ∃ n : ℕ, 1 ≤ n ∧ ∃ m ∈ cand n, 5 ∈ m.primeFactors ∧
    ∀ m' ∈ cand n, ∀ q ∈ m'.primeFactors,
      m'.factorization q < m.factorization 5 ∨ (m'.factorization q = m.factorization 5 ∧ q ≤ 5) := by
  refine ⟨15, by decide, 125, ?_⟩
  decide +kernel

end OMA.DigitInsert

namespace OMA.DigitInsert
open Finset

private theorem row_bound {s : Finset (ℕ×ℕ)} {u v : (ℕ×ℕ) → ℕ} {H M : ℕ}
    {T : ℕ → Finset ℕ} (hu : ∀ x ∈ s, u x < H)
    (hv : ∀ x ∈ s, v x ∈ T (u x)) (hc : ∀ a, (T a).card ≤ M)
    (hinj : ∀ x y, u x = u y → v x = v y → x=y) : s.card ≤ M*H := by
  have h := card_le_mul_card_image_of_maps_to (s:=s) (f:=u) (t:=range H)
    (fun x hx => mem_range.mpr (hu x hx)) M (fun a _ => by
      apply le_trans _ (hc a)
      apply card_le_card_of_injOn v
      · intro x hx
        obtain ⟨hs,he⟩ := mem_filter.mp hx
        exact he ▸ (hv x hs)
      · intro x hx y hy he
        exact hinj x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
  simpa using h

private theorem ten_coprime {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) : Nat.Coprime 10 p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  have hh : p ∣ 2*5 := h
  rcases hp.dvd_mul.mp hh with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h)
  · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)

private theorem scaled_bound {A H P Q E : ℕ} (hC : A ≤ (H/(P*Q)+1)*H)
    (hH : P*Q ≤ H) (hE : E ≤ Q) : A*(P*E) ≤ 30*H^2 := by
  have hu : (H/(P*Q)+1)*(P*Q) ≤ 2*H := by
    have := Nat.div_mul_le_self H (P*Q)
    rw [Nat.add_mul,one_mul]
    omega
  calc
    A*(P*E) ≤ A*(P*Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
    _ ≤ ((H/(P*Q)+1)*H)*(P*Q) := Nat.mul_le_mul_right _ hC
    _ = ((H/(P*Q)+1)*(P*Q))*H := by ring
    _ ≤ (2*H)*H := Nat.mul_le_mul_right _ hu
    _ ≤ 30*H^2 := by nlinarith

theorem bad_regular {p q t L j d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (hp2 : p≠2) (hp5 : p≠5)
    (hH : p^t*(2*p)^t ≤ 10^L) (hqle : q ≤ 2*p)
    (hcase : L≤j ∨ (j≤L ∧ q≠2 ∧ q≠5)) :
    (bad (10^L) p q t j d).card * (p^t*2^t) ≤ 30*(10^L)^2 := by
  let H := 10^L
  let P := p^t
  let Q := q^t
  have hP : 0<P := pow_pos hp.pos _
  have hQ : 0<Q := pow_pos hq.pos _
  have hcop : P.Coprime Q := (Nat.coprime_primes hp hq).mpr hne |>.pow t t
  have hPQ : P*Q ≤ H := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqle t)).trans hH
  apply scaled_bound (P:=P) (Q:=Q) (H:=H) _ hPQ (Nat.pow_le_pow_left hq.two_le t)
  rcases hcase with hj | ⟨hj,h2,h5⟩
  · let T (a : ℕ) := (range H).filter (fun b => P ∣ a*H+1*b ∧ Q ∣ ins a (j-L) d*H+1*b)
    apply row_bound (u:=Prod.fst) (v:=Prod.snd) (T:=T)
    · intro x hx
      exact mem_range.mp (mem_product.mp (mem_filter.mp hx).1).1
    · rintro ⟨a,b⟩ hx
      obtain ⟨hw,ha,_,hb⟩ := mem_filter.mp hx
      have hbr := (mem_product.mp hw).2
      apply mem_filter.mpr
      refine ⟨hbr, by simpa [val] using ha, ?_⟩
      change q^t ∣ ins (a*10^L+b) j d at hb
      rw [ins_high hj (mem_range.mp hbr)] at hb
      simpa only [one_mul] using hb
    · intro a
      exact card_affine_pair_upper hP hQ hcop (by simp) (by simp)
    · intro x y ha hb; exact Prod.ext ha hb
  · let T (b : ℕ) := (range H).filter (fun a => P ∣ b+H*a ∧ Q ∣ ins b j d+(10*H)*a)
    apply row_bound (u:=Prod.snd) (v:=Prod.fst) (T:=T)
    · intro x hx
      exact mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2
    · rintro ⟨a,b⟩ hx
      obtain ⟨hw,ha,_,hb⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨(mem_product.mp hw).1, ?_, ?_⟩
      · simpa only [val,add_comm,mul_comm] using ha
      · change q^t ∣ ins (a*10^L+b) j d at hb
        rw [ins_low hj] at hb
        convert hb using 1
        dsimp [Q,H]
        ring
    · intro b
      apply card_affine_pair_upper hP hQ hcop
      · exact (ten_coprime hp hp2 hp5).pow L t
      · exact ((ten_coprime hq h2 h5).mul_left ((ten_coprime hq h2 h5).pow_left L)).pow_right t
    · intro x y hb ha; exact Prod.ext ha hb

end OMA.DigitInsert

namespace OMA.DigitInsert

open Finset

theorem bad_exception {p q t L j d : ℕ} (hp : p.Prime) (hq : q.Prime) (_hne : p ≠ q)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (_ht : 1 ≤ t) (hL : t ≤ L)
    (hH : p^t*(2*p)^t ≤ 10^L) (hjlo : j ≤ L) (hd : d<10) (hqsmall : q=2 ∨ q=5) :
    (bad (10^L) p q t j d).card * (p^t * 2^t) ≤ 30*(10^L)^2 := by
  let H := 10^L
  let P := p^t
  let Q := q^t
  have hQdvd : Q ∣ H := pow_dvd_pow_of_dvd_of_le (by rcases hqsmall with rfl|rfl <;> decide) hL
  have hQle : Q ≤ H := Nat.le_of_dvd (by dsimp [H]; positivity) hQdvd
  have hPle : P ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos (by have := hp.pos; omega) t)).trans hH
  have hc : H.Coprime P := by
    have c : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (by
      intro hh
      rcases hp.dvd_mul.mp (show p ∣ 2*5 from hh) with h2|h5
      · exact ((Nat.dvd_prime Nat.prime_two).mp h2).elim hp.ne_one hp2
      · exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).elim hp.ne_one hp5)
    exact (c.symm.pow_left L).pow_right t
  have hdata {v : ℕ × ℕ} (hv : v ∈ bad H p q t j d) :
      v.1 < H ∧ v.2 < H ∧ P ∣ v.2+H*v.1 ∧ Q ∣ ins v.2 j d := by
    obtain ⟨hw,hpv,_,hqv⟩ := mem_filter.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    refine ⟨mem_range.mp ha, mem_range.mp hb, ?_, ?_⟩
    · simpa [val, Nat.mul_comm, Nat.add_comm] using hpv
    · change Q ∣ ins (v.1 * 10^L + v.2) j d at hqv
      rw [ins_low hjlo] at hqv
      exact (Nat.dvd_add_right (hQdvd.trans (dvd_mul_left H (10*v.1)))).mp hqv
  have hcbound : (bad H p q t j d).card ≤ (H/P+1)*(10*H/Q+1) := by
    rw [←card_range (H/P+1), ←card_range (10*H/Q+1), ←card_product]
    apply card_le_card_of_injOn (fun v : ℕ × ℕ => (v.1/P,ins v.2 j d/Q))
    · intro v hv
      obtain ⟨ha,hb,_,_⟩ := hdata hv
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ha.le)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ins_lt_pow hb hjlo hd).le))⟩
    · rintro ⟨a,b⟩ hv ⟨a',b'⟩ hv' he
      obtain ⟨_,_,ha,hb⟩ := hdata hv
      obtain ⟨_,_,ha',hb'⟩ := hdata hv'
      obtain ⟨hdiv,hdiv'⟩ := Prod.mk.inj he
      have heqb : b=b' := ins_injective j d (by
        simpa only [Nat.div_mul_cancel hb, Nat.div_mul_cancel hb'] using congrArg (·*Q) hdiv')
      subst b'
      have heqmod : a ≡ a' [MOD P] := by
        apply Nat.ModEq.cancel_left_of_coprime hc.symm
        apply Nat.ModEq.add_left_cancel' b
        exact (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr ha').symm
      change a % P = a' % P at heqmod
      change a / P = a' / P at hdiv
      have h := Nat.div_add_mod a P
      rw [hdiv, heqmod, Nat.div_add_mod] at h
      simp [h]
  have hx : (H/P+1)*P ≤ 2*H := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self H P
    omega
  have hy : (10*H/Q+1)*2^t ≤ 11*H := by
    calc
      (10*H/Q+1)*2^t ≤ (10*H/Q+1)*Q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq.two_le t)
      _ ≤ 11*H := by rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self (10*H) Q; omega
  change (bad H p q t j d).card*(P*2^t) ≤ 30*H^2
  calc
    _ ≤ ((H/P+1)*(10*H/Q+1))*(P*2^t) := Nat.mul_le_mul_right _ hcbound
    _ = ((H/P+1)*P)*((10*H/Q+1)*2^t) := by ring
    _ ≤ (2*H)*(11*H) := Nat.mul_le_mul hx hy
    _ ≤ 30*H^2 := by nlinarith

end OMA.DigitInsert

namespace OMA.DigitInsert

open Finset OMA.S_oeis_a397699

/-- At least half the available scale, measured in multiples of `P`, is positive. -/
private theorem many_words {P H : ℕ} (hP : 0 < P) (hH : 2*P ≤ H) :
    H^2 ≤ 2*P*((words H).filter (fun v => 0 < val H v ∧ P ∣ val H v)).card := by
  classical
  let R := (H^2-1)/P
  have hH' : 0 < H := by omega
  have hH2 : H ≤ H^2 := by nlinarith
  have hR : 1 ≤ R := (Nat.le_div_iff_mul_le hP).mpr (by omega)
  let f (k : ℕ) := ((P*(k+1))/H, (P*(k+1))%H)
  have hf (k : ℕ) : val H (f k) = P*(k+1) := by
    simpa [val, f, Nat.mul_comm] using Nat.div_add_mod (P*(k+1)) H
  have hcard : R ≤ ((words H).filter (fun v => 0 < val H v ∧ P ∣ val H v)).card := by
    rw [← Finset.card_range R]
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have hmul : (k+1)*P ≤ H^2-1 := (Nat.le_div_iff_mul_le hP).mp (Finset.mem_range.mp hk)
      have hlt : P*(k+1) < H*H := by rw [Nat.mul_comm]; rw [pow_two] at hmul hH2; omega
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hH').mpr hlt),
        Finset.mem_range.mpr (Nat.mod_lt _ hH')⟩, by rw [hf]; exact ⟨by positivity, dvd_mul_right ..⟩⟩
    · intro x hx y hy hxy
      have h := congrArg (val H) hxy
      rw [hf,hf] at h
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hP h)
  have hlt : H^2-1 < (R+1)*P := (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self R)
  calc
    H^2 ≤ (R+1)*P := by omega
    _ ≤ (2*R)*P := Nat.mul_le_mul_right P (by omega)
    _ = 2*P*R := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem select_input {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (_hp5 : p ≠ 5)
    (hbad : ∀ {q t L j d : ℕ}, q.Prime → p ≠ q → 1 ≤ t → t ≤ L →
      p^t*(2*p)^t ≤ 10^L → j ≤ 2*L → d < 10 →
      (bad (10^L) p q t j d).card*(p^t*2^t) ≤ 30*(10^L)^2) :
    ∃ n t : ℕ, 0 < n ∧ 1 ≤ t ∧ p^t ∣ n ∧
      ∀ m ∈ cand n, ∀ q : ℕ, q.Prime → p ≠ q → ¬ q^t ∣ m := by
  classical
  obtain ⟨C,t,hC,ht,_,hscale,hH,hcap⟩ := exists_scale p
  let L := C*t
  let H := 10^L
  let P := p^t
  let cap := 10^(2*C+1)
  have hL : t ≤ L := by simpa [L] using Nat.mul_le_mul_right t hC
  have hP : 0 < P := pow_pos hp.pos _
  have hH2 : 2*P ≤ H := by
    have hk : 2 ≤ (2*p)^t := by
      calc 2 ≤ 2*p := by have := hp.pos; omega
           _ = (2*p)^1 := by simp
           _ ≤ (2*p)^t := Nat.pow_le_pow_right (by have := hp.pos; omega) ht
    exact (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left P hk : 2*P ≤ P*(2*p)^t).trans hH
  let Q := (range (cap+1)).filter (fun q => q.Prime ∧ p ≠ q)
  let I := Q ×ˢ (range (2*L+1) ×ˢ range 10)
  let F (u : ℕ × ℕ × ℕ) := bad H p u.1 t u.2.1 u.2.2
  let U := I.biUnion F
  let G := (words H).filter (fun v => 0 < val H v ∧ P ∣ val H v)
  have hi : I.card ≤ (cap+1)*(2*L+1)*10 := by
    simp only [I, card_product, card_range, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))
  have hU : U.card * (P*2^t) ≤ (cap+1)*(2*L+1)*10*(30*H^2) := by
    calc
      U.card * (P*2^t) ≤ (∑ u ∈ I, (F u).card) * (P*2^t) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ u ∈ I, (F u).card*(P*2^t) := Finset.sum_mul ..
      _ ≤ ∑ _u ∈ I, 30*H^2 := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨hq, hrest⟩ := Finset.mem_product.mp hu
        obtain ⟨_,hq,hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hj,hd⟩ := Finset.mem_product.mp hrest
        exact hbad hq hne ht hL hH (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (Finset.mem_range.mp hd)
      _ = I.card*(30*H^2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have hlt : U.card < G.card := by
    by_contra! hc
    have hg : H^2 ≤ 2*P*U.card := (many_words hP hH2).trans (Nat.mul_le_mul_left _ hc)
    have ha : H^2 * 2^t ≤ 2*((cap+1)*(2*L+1)*10*(30*H^2)) := by
      calc
        _ ≤ (2*P*U.card) * 2^t := Nat.mul_le_mul_right _ hg
        _ = 2*(U.card*(P*2^t)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hU
    have hsmall : 600*(2*L+1)*(cap+1) < 2^t := by
      change 1200*(2*L+1)*(cap+1) < 2^t at hscale
      exact lt_of_le_of_lt (by gcongr; decide) hscale
    have hpos : 0 < H^2 := by dsimp [H]; positivity
    have hfalse := Nat.mul_lt_mul_of_pos_left hsmall hpos
    nlinarith only [ha,hfalse]
  obtain ⟨v,hv,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hw,hvpos,hdiv⟩ := Finset.mem_filter.mp hv
  refine ⟨val H v,t,hvpos,ht,hdiv,?_⟩
  intro m hm q hq hne hdvd
  obtain ⟨j,d,hj,hd,rfl⟩ := mem_cand_ins hm
  have hn : val H v < H^2 := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hw
    have h1 := Finset.mem_range.mp ha
    have h2 := Finset.mem_range.mp hb
    change v.1*H+v.2 < H^2
    calc _ < (v.1+1)*H := by simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_lt_add_left h2 (v.1*H)
         _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
  have he : H^2 = 10^(2*L) := by dsimp [H]; rw [←pow_mul, Nat.mul_comm L 2]
  have hn' := hn.trans_eq he
  have hj' := hj.trans (digitLength_le hn')
  have hmpos : 0 < ins (val H v) j d := by rw [ins_eq_add]; omega
  have hqcap : q ≤ cap := hcap q ((Nat.le_of_dvd hmpos hdvd).trans (by
    simpa only [he] using (ins_lt_pow hn' hj' hd).le : ins (val H v) j d ≤ 10*H^2))
  apply hu
  apply Finset.mem_biUnion.mpr
  refine ⟨(q,j,d), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqcap), hq, hne⟩,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), Finset.mem_range.mpr hd⟩⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨hw, hdiv, hmpos, hdvd⟩

end OMA.DigitInsert

namespace OMA.DigitInsert
open OMA.S_oeis_a397699

theorem wins_of_avoidance {p n t : ℕ} (hp : p.Prime) (hn : 0<n) (ht : 1≤t)
    (hdiv : p^t ∣ n)
    (avoid : ∀ m ∈ cand n, ∀ q : ℕ, q.Prime → q ≠ p → ¬q^t ∣ m) :
    ∃ m ∈ cand n, p ∈ m.primeFactors ∧
      ∀ m' ∈ cand n, ∀ q ∈ m'.primeFactors,
        m'.factorization q < m.factorization p ∨
        (m'.factorization q = m.factorization p ∧ q ≤ p) := by
  have h0 : 10*n ∈ cand n := ten_mul_mem_cand hn
  obtain ⟨m,hm,hmax⟩ := (cand n).exists_max_image (fun a => a.factorization p) ⟨_,h0⟩
  have hpow : t ≤ (10*n).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by positivity : 10*n ≠ 0)).mp (hdiv.trans (dvd_mul_left _ _))
  have hmval : 0 < m.factorization p := lt_of_lt_of_le (by omega : 0 < (10*n).factorization p) (hmax _ h0)
  have hpm : p ∈ m.primeFactors := by
    rw [←Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  refine ⟨m,hm,hpm,?_⟩
  intro m' hm' q hq
  by_cases heq : q=p
  · subst q
    rcases (hmax m' hm').lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · have hq' := Nat.prime_of_mem_primeFactors hq
    have hzero := (Nat.mem_primeFactors.mp hq).2.2
    have hlt := not_le.mp (fun h => avoid m' hm' q hq' heq ((hq'.pow_dvd_iff_le_factorization hzero).mpr h))
    exact Or.inl (lt_of_lt_of_le hlt (hpow.trans (hmax _ h0)))

end OMA.DigitInsert

namespace OMA.DigitInsert

private theorem bad_bound {p q t L j d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (hp2 : p≠2) (hp5 : p≠5) (ht : 1≤t) (hL : t≤L)
    (hH : p^t*(2*p)^t ≤ 10^L) (hj : j≤2*L) (hd : d<10) :
    (bad (10^L) p q t j d).card*(p^t*2^t) ≤ 30*(10^L)^2 := by
  by_cases hb : 2*p ≤ q
  · exact (bad_large (t:=t) hb hj hd).trans (by gcongr; decide)
  by_cases hpos : L≤j
  · exact bad_regular hp hq hne hp2 hp5 hH (by omega) (Or.inl hpos)
  by_cases he : q=2 ∨ q=5
  · exact bad_exception hp hq hne hp2 hp5 ht hL hH (by omega) hd he
  · exact bad_regular hp hq hne hp2 hp5 hH (by omega) (Or.inr ⟨by omega,by tauto,by tauto⟩)

end OMA.DigitInsert

open OMA.DigitInsert in
theorem OMA.solution : type_of% @OMA.S_oeis_a397699.main := by
  intro p hp
  by_cases h2 : p=2
  · subst p; exact wins_two
  by_cases h5 : p=5
  · subst p; exact wins_five
  obtain ⟨n,t,hn,ht,hd,ha⟩ := select_input hp h2 h5
    (fun hq hne ht hL hH hj hd => bad_bound hp hq hne h2 h5 ht hL hH hj hd)
  exact ⟨n,hn,wins_of_avoidance hp hn ht hd (fun m hm q hq hne => ha m hm q hq hne.symm)⟩

