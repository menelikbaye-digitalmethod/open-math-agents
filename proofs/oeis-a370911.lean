import OMAStatements.S_oeis_a370911
import Mathlib
namespace OMA.S_oeis_a370911

theorem strip_zero {n k : ℕ} (hn : n%10≠0) (h : Admissible n (10*k)) : Admissible n k := by
  have hp : 0 < k := by by_contra! hz; simp [show k=0 by omega,Admissible] at h
  have hn' : 0 < n := by omega
  obtain ⟨_,no,one,sub,perm⟩ := h
  change 1 ∈ Nat.digits 10 (10*k) at one
  rw [Nat.digits_base_mul (by decide) hp] at one
  have he : n*(10*k)=10*(n*k) := by ring
  change (Nat.digits 10 n).Sublist (Nat.digits 10 (n*(10*k))) at sub
  rw [he,Nat.digits_base_mul (by decide) (Nat.mul_pos hn' hp),Nat.digits_eq_cons_digits_div (by decide) hn'.ne'] at sub
  change (1::Nat.digits 10 (n*(10*k))).Perm (Nat.digits 10 (10*k) ++ _) at perm
  rw [he,Nat.digits_base_mul (by decide) (Nat.mul_pos hn' hp),Nat.digits_base_mul (by decide) hp,List.cons_append] at perm
  refine ⟨hp,?_,by simpa using one,?_,?_⟩
  · intro e hpow; apply no (e+1); rw [hpow,pow_succ'];
  · rw [digits,Nat.digits_eq_cons_digits_div (by decide) hn'.ne']
    have drop {d : ℕ} {xs L : List ℕ} (hd : d ≠ 0) (hs : (d::xs).Sublist (0::L)) : (d::xs).Sublist L := by
      cases hs with
      | cons _ h' => exact h'
      | cons_cons => contradiction
    exact drop hn sub
  · exact ((List.Perm.swap _ _ _).trans perm).cons_inv

end OMA.S_oeis_a370911

/- Fixed-width decimal arithmetic in little-endian order, for the first family. -/
namespace FirstDigits

def pad : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w+1, n => n % 10 :: pad w (n / 10)

@[simp] theorem pad_len (w n : ℕ) : (pad w n).length = w := by
  induction w generalizing n <;> simp_all [pad]

theorem pad_bdd (w n : ℕ) : ∀ d ∈ pad w n, d < 10 := by
  induction w generalizing n with
  | zero => simp [pad]
  | succ w ih =>
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact ih _ _ h

theorem pad_val {w n : ℕ} (hn : n < 10^w) : Nat.ofDigits 10 (pad w n) = n := by
  induction w generalizing n with
  | zero => simp_all [pad]
  | succ w ih =>
    rw [pad, Nat.ofDigits_cons, ih]
    · omega
    · rw [pow_succ] at hn
      omega

theorem pad_zero (w : ℕ) : pad w 0 = List.replicate w 0 := by
  induction w <;> simp_all [pad,List.replicate_succ]

theorem pad_comp {w n : ℕ} (hn : n < 10^w) :
    pad w (10^w - 1 - n) = (pad w n).map (fun d => 9-d) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [pow_succ] at hn ⊢
    have hbase : 0 < 10^w := by positivity
    have hlt : n/10 < 10^w := by omega
    have hrem : (10^w*10-1-n)%10 = 9 - n%10 := by omega
    have hdiv : (10^w*10-1-n)/10 = 10^w-1-n/10 := by omega
    simp only [pad, List.map_cons, hrem, hdiv, ih hlt]

theorem pad_zeros_complement {w n : ℕ} (hn : n < 10^w) :
    (pad w (10^w-1-n)).count 0 = (pad w n).count 9 := by
  rw [pad_comp hn]
  have aux (L : List ℕ) (h : ∀ d ∈ L, d < 10) :
      (L.map (fun d => 9-d)).count 0 = L.count 9 := by
    induction L with
    | nil => rfl
    | cons a xs ih =>
      have ha := h a (by simp)
      have ht := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
      by_cases he : a=9
      · simp [he, ht]
      · have hz : 9-a ≠ 0 := by omega
        simp [List.count_cons, he, hz, ht, beq_iff_eq, Ne.symm he, Ne.symm hz]
  exact aux _ (pad_bdd _ _)

theorem pad_zero_plus_nine (w n : ℕ) :
    (pad w n).count 0 + (pad w n).count 9 ≤ w := by
  induction w generalizing n with
  | zero => simp [pad]
  | succ w ih =>
    specialize ih (n/10)
    simp only [pad,List.count_cons]
    split <;> split <;> simp_all <;> omega

theorem zeros_sub_small {m s w : ℕ} (hs : s ≤ 9) (hm : s ≤ m) :
    (pad w (m-s)).count 0 ≤ (pad w m).count 0 + 1 := by
  induction w generalizing m s with
  | zero => simp [pad]
  | succ w ih =>
    by_cases h : s ≤ m%10
    · have hdiv : (m-s)/10=m/10 := by omega
      simp only [pad, List.count_cons, hdiv]
      split <;> split <;> omega
    · have hdiv : (m-s)/10=m/10-1 := by omega
      have hrem : (m-s)%10 ≠ 0 := by omega
      have hi := ih (m:=m/10) (s:=1) (by decide) (by omega)
      simp only [pad,List.count_cons,hdiv]
      simp only [beq_iff_eq, hrem, ↓reduceIte]
      split <;> omega

end FirstDigits

namespace FirstDigits

theorem nines_value (w : ℕ) :
    Nat.ofDigits 10 (List.replicate w 9) + 1 = 10^w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

theorem high_digits {hi w lo : ℕ} (hh : 0 < hi) (hl : lo < 10^w) :
    Nat.digits 10 (lo + 10^w * hi) = pad w lo ++ Nat.digits 10 hi := by
  let H := Nat.digits 10 hi
  have hn : H ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hval : Nat.ofDigits 10 (pad w lo ++ H) = lo + 10^w * hi := by
    simp [Nat.ofDigits_append, H, pad_val hl, Nat.ofDigits_digits]
  rw [← hval]
  apply Nat.digits_ofDigits _ (by decide)
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact pad_bdd _ _ _ h
    · exact Nat.digits_lt_base (by decide) h
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ hn]
    exact Nat.getLast_digit_ne_zero _ (by omega)

theorem digits_nines (r : ℕ) :
    Nat.digits 10 (10^(r+1)-1) = List.replicate (r+1) 9 := by
  have R := nines_value (r+1)
  rw [show 10^(r+1)-1 = Nat.ofDigits 10 (List.replicate (r+1) 9) by omega]
  apply Nat.digits_ofDigits _ (by decide)
  · intro a ha
    have ha' := List.eq_of_mem_replicate ha
    omega
  · intro h
    have ha' := List.eq_of_mem_replicate (List.getLast_mem h)
    omega

end FirstDigits

namespace OMA.S_oeis_a370911

open FirstDigits

theorem first_admissible (r : ℕ) :
    Admissible (10^(r+1)-1) (10^(2*(r+1)+1)+5*10^(r+1)-5) := by
  let z := List.replicate (r+1) 0
  let v := List.replicate r 9
  let n := List.replicate (r+1) 9
  let K := [5] ++ v ++ [4] ++ z ++ [1]
  let P := [5] ++ z ++ v ++ [4] ++ n
  have hy : 0 < 10^r := by positivity
  have p1 : 10^(r+1) = 10^r * 10 := pow_succ _ _
  have p2 : 10^(2*(r+1)+1) = 10^(r+1)*10^(r+1)*10 := by
    rw [pow_succ, two_mul, pow_add]
  have vval := nines_value r
  have nval := nines_value (r+1)
  have nk : Nat.ofDigits 10 K = 10^(2*(r+1)+1)+5*10^(r+1)-5 := by
    apply Nat.eq_sub_of_add_eq
    rw [p2]
    simp only [K,z,v,Nat.ofDigits_append,Nat.ofDigits_singleton,Nat.ofDigits_replicate_zero,
      List.length_append,List.length_singleton,List.length_replicate,pow_add,pow_one]
    rw [← vval]
    ring
  have np : Nat.ofDigits 10 P = (10^(r+1)-1)*(10^(2*(r+1)+1)+5*10^(r+1)-5) := by
    rw [← nk, ← nval, Nat.add_sub_cancel]
    simp only [P,K,z,v,n,Nat.ofDigits_append,Nat.ofDigits_singleton,Nat.ofDigits_replicate_zero,
      List.length_append,List.length_singleton,List.length_replicate,pow_add,pow_one]
    rw [List.replicate_succ, Nat.ofDigits_cons, ← vval]
    ring
  have dK : Nat.digits 10 (10^(2*(r+1)+1)+5*10^(r+1)-5) = K := by
    rw [← nk]
    apply Nat.digits_ofDigits _ (by decide)
    · intro a ha
      simp [K,v,z] at ha
      omega
    · simp [K]
  have dP : Nat.digits 10 ((10^(r+1)-1)*(10^(2*(r+1)+1)+5*10^(r+1)-5)) = P := by
    rw [← np]
    apply Nat.digits_ofDigits _ (by decide)
    · intro a ha
      simp [P,v,z,n] at ha
      omega
    · intro h
      have hn : n ≠ [] := by simp [n]
      change (([5] ++ z ++ v ++ [4]) ++ n).getLast _ ≠ 0
      rw [List.getLast_append_of_right_ne_nil _ _ hn]
      exact ne_of_eq_of_ne (List.eq_of_mem_replicate (List.getLast_mem hn)) (by decide)
  have dN := digits_nines r
  change Nat.digits 10 (10^(r+1)-1) = n at dN
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro e he
    have hpow := Nat.digits_base_pow_mul (b:=10) (k:=e) (m:=1) (by decide) (by decide)
    simp only [mul_one] at hpow
    rw [he,hpow] at dK
    have h5 : 5 ∈ K := by simp [K]
    rw [← dK] at h5
    simp [Nat.digits_of_lt, List.eq_of_mem_replicate] at h5
  · simp [digits,dK,K]
  · simp only [digits,dN,dP]
    exact List.sublist_append_right _ _
  · simp only [digits,dN,dP,dK]
    apply List.perm_iff_count.mpr
    intro d
    simp [K,P,List.count_cons,add_comm,add_left_comm,add_assoc]

end OMA.S_oeis_a370911

namespace OMA.S_oeis_a370911

theorem first_mod9 {r k : ℕ} (ha : Admissible (10^(r+1)-1) k) : k % 9 = 1 := by
  let n := 10^(r+1)-1
  change Admissible n k at ha
  have hp : 10^(r+1) % 9 = 1 := by rw [Nat.pow_mod]; simp
  have hpow : 0 < 10^(r+1) := by positivity
  have hn : n%9 = 0 := by dsimp [n]; omega
  have hnk : (n*k)%9=0 := by rw [Nat.mul_mod,hn]; simp
  have h := ha.2.2.2.2.sum_eq
  have h1 := Nat.modEq_digits_sum 9 10 (by decide) (n*k)
  have h2 := Nat.modEq_digits_sum 9 10 (by decide) n
  have h3 := Nat.modEq_digits_sum 9 10 (by decide) k
  simp only [Nat.ModEq] at h1 h2 h3
  change 1+(Nat.digits 10 (n*k)).sum = _ at h
  rw [List.sum_append] at h
  change 1+(Nat.digits 10 (n*k)).sum = (Nat.digits 10 k).sum+(Nat.digits 10 n).sum at h
  omega

theorem first_length {r h k : ℕ} (ha : Admissible (10^(r+1)-1) k)
    (hl : (digits k).length = h+1) :
    10^h < k ∧ (10^(r+1)-1)*(k-10^h) < 10^h := by
  change (Nat.digits 10 k).length = h+1 at hl
  have H : 10^h ≤ k := (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (by omega)
  have hk : 10^h < k := lt_of_le_of_ne H (Ne.symm (ha.2.1 h))
  refine ⟨hk, ?_⟩
  have hlen := ha.2.2.2.2.length_eq
  simp only [List.length_cons, List.length_append, digits, hl, FirstDigits.digits_nines,
    List.length_replicate] at hlen
  have hbound := Nat.lt_base_pow_length_digits (b:=10) (m:=(10^(r+1)-1)*k) (by decide)
  rw [show (Nat.digits 10 ((10^(r+1)-1)*k)).length = h+(r+1) by omega, pow_add 10 h (r+1)] at hbound
  have ht : 0 < 10^(r+1) := by positivity
  have hh := Nat.sub_add_cancel H
  have ht' := Nat.sub_add_cancel (show 1 ≤ 10^(r+1) by omega)
  nlinarith only [hbound, congrArg (fun x => (10^(r+1)-1)*x) hh,
    congrArg (fun x => 10^h*x) ht']

end OMA.S_oeis_a370911

namespace FirstDigits

theorem pad_extend {d c : ℕ} (hc : c < 10^d) (e : ℕ) :
    pad (d+e) c = pad d c ++ List.replicate e 0 := by
  induction d generalizing c with
  | zero =>
    have : c=0 := by simpa using hc
    simp [this,pad,pad_zero]
  | succ d ih =>
    rw [Nat.succ_add]
    simp only [pad,List.cons_append,List.cons.injEq,true_and]
    apply ih
    rw [pow_succ] at hc
    omega

theorem zero_nine {L : List ℕ} :
    L.count 0 + L.count 9 ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons]
    split <;> split <;> simp_all <;> omega

theorem zero_nine_div {L : List ℕ} (h : L.length ≤ L.count 0 + L.count 9) :
    9 ∣ Nat.ofDigits 10 L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hb := zero_nine (L:=t)
    by_cases h0 : a=0
    · subst a
      simp [List.count_cons] at h
      simpa [Nat.ofDigits_cons] using dvd_mul_of_dvd_right (ih (by omega)) 10
    · by_cases h9 : a=9
      · subst a
        simp [List.count_cons] at h
        exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (ih (by omega)) 10)
      · simp [List.count_cons,h0,h9] at h
        omega

theorem dec_power (j : ℕ) :
    Nat.digits 10 (10^j) = List.replicate j 0 ++ [1] := by
  simpa using Nat.digits_base_pow_mul (b:=10) (k:=j) (m:=1) (by decide) (by decide)

end FirstDigits

namespace OMA.S_oeis_a370911
open FirstDigits

theorem first_short_impossible {j d c : ℕ} (hj : 0<j) (hd : d≤j)
    (hc0 : 0<c) (hc : c<10^d) :
    ¬ Admissible (10^j-1) (10^(j+d)+c) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  let j := r+1
  change d ≤ j at hd
  intro ha
  have hjp : 1 < 10^j := by exact Nat.one_lt_pow (by omega) (by decide)
  have hcp : c < 10^j := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hd)
  let lo := c-1
  have hl : lo < 10^d := by dsimp [lo]; omega
  have ht : lo < 10^j := by dsimp [lo]; omega
  have hk : Nat.digits 10 (10^(j+d)+c) =
      pad d c ++ (List.replicate j 0 ++ [1]) := by
    rw [← dec_power, ← high_digits (by positivity) hc, pow_add]
    congr 1
    ring
  have hprod : (10^j-1)*(10^(j+d)+c) =
      (10^j-1-lo)+10^j*(lo+10^d*(10^j-1)) := by
    rw [pow_add 10 j d]
    have haux (T D C : ℕ) (hT : 1<T) (hC : C+1<T) :
        (T-1)*(T*D+(C+1)) = (T-1-C)+T*(C+D*(T-1)) := by
      zify [show 1≤T by omega, show C≤T-1 by omega]
      ring
    have hlo : lo+1=c := by dsimp [lo]; omega
    simpa only [hlo] using haux (10^j) (10^d) lo hjp (by omega)
  have hpn : Nat.digits 10 ((10^j-1)*(10^(j+d)+c)) =
      pad j (10^j-1-lo) ++ (pad d lo ++ List.replicate j 9) := by
    have hn := digits_nines r
    change Nat.digits 10 (10^j-1) = _ at hn
    have hpos : 0 < 10^j-1 := by omega
    rw [hprod, high_digits (Nat.add_pos_right _ (Nat.mul_pos (by positivity) hpos)) (by omega), high_digits hpos hl, hn]
  have hcount := ha.2.2.2.2.count_eq 0
  change ((1::Nat.digits 10 ((10^j-1)*(10^(j+d)+c))).count 0) =
      ((Nat.digits 10 (10^(j+d)+c) ++ Nat.digits 10 (10^j-1)).count 0) at hcount
  have hn := digits_nines r
  change Nat.digits 10 (10^j-1) = List.replicate j 9 at hn
  rw [hk,hpn,hn] at hcount
  simp only [List.count_cons,List.count_append,List.count_replicate,List.count_nil] at hcount
  simp at hcount
  rw [pad_zeros_complement ht] at hcount
  have htpad : pad j lo = pad d lo ++ List.replicate (j-d) 0 := by
    convert pad_extend hl (j-d) using 1
    congr 1
    omega
  rw [htpad] at hcount
  simp [List.count_replicate] at hcount
  have hdiv := zero_nine_div (L:=pad d lo) (by rw [pad_len]; omega)
  rw [pad_val hl] at hdiv
  have hm := first_mod9 ha
  change (10^(j+d)+c)%9=1 at hm
  have h10 : 10^(j+d)%9=1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_mod,h10] at hm
  dsimp [lo] at hdiv
  omega
end OMA.S_oeis_a370911

namespace FirstDigits

theorem low_block_small {r q : ℕ} (hq : q < 10^(r+1)) (hu : q%10≠0)
    (hz : r ≤ (pad (r+1) q).count 0) : q < 10 := by
  have cnt := List.count_le_length (l:=pad r (q/10)) (a:=0)
  rw [pad_len] at cnt
  simp [pad,List.count_cons,hu] at hz
  have he : (pad r (q/10)).count 0 = (pad r (q/10)).length := by rw [pad_len]; omega
  have hall := List.replicate_count_eq_of_count_eq_length he
  have hh : (pad r (q/10)).count 0 = r := by simpa using he
  rw [hh] at hall
  have ht := pad_val (w:=r) (n:=q/10) (by rw [pow_succ] at hq; omega)
  rw [← hall, Nat.ofDigits_replicate_zero] at ht
  omega

theorem no_zero_gain {r c s : ℕ} (hs : s < c%10) :
    (pad (r+1) (c-s)).count 0 = (pad (r+1) c).count 0 := by
  have hd : (c-s)/10=c/10 := by omega
  have hn : (c-s)%10≠0 := by omega
  have hc : c%10≠0 := by omega
  simp [pad, List.count_cons,hd,hn,hc]

end FirstDigits

namespace OMA.S_oeis_a370911
open FirstDigits

theorem first_long_impossible {r c : ℕ} (hnz : c%10≠0)
    (hc : c < 5*10^(r+1)-5) :
    ¬ Admissible (10^(r+1)-1) (10^(2*(r+1)+1)+c) := by
  let j := r+1
  let T := 10^j
  let a := c/T
  let b := c%T
  let q := T-b
  let hi := c-(a+1)
  have hT : 10≤T := by
    change 10≤10^(r+1)
    have hp : 0<10^r := by positivity
    rw [pow_succ]
    omega
  have T0 : T%10=0 := by dsimp [T,j]; rw [pow_succ]; omega
  have T9 : T%9=1 := by change 10^j%9=1; rw [Nat.pow_mod]; simp
  have hTC : c<5*T-5 := hc
  have hab : b+T*a=c := Nat.mod_add_div _ _
  have hb : b<T := Nat.mod_lt _ (by omega)
  have ha : a≤4 := by
    change c/T≤4
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  have hcb : c%10 = b%10 := by
    rw [← hab,Nat.add_mod,Nat.mul_mod,T0]
    simp
  have hbpos : 0<b := by omega
  have hq : q+b=T := Nat.sub_add_cancel (by omega)
  have huq : q%10≠0 := by omega
  have hqpos : 0<q := by omega
  have hsub : a+1≤c := by nlinarith only [hab,hbpos,ha, Nat.mul_le_mul_right a (show 1≤T by omega)]
  have hhi : hi+(a+1)=c := Nat.sub_add_cancel hsub
  have hqT : q<10^j := by change q<T; omega
  have hpow : 10^(j+1)=10*T := pow_succ' 10 j
  have hhiT : hi<10^(j+1) := by
    rw [hpow]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega : c<10*T)
  have hcT : c<10^(j+1) := by rw [hpow]; omega
  have hK : 10^(2*j+1)=10^(j+1)*T := by
    rw [← pow_add]; congr 1; omega
  have hN : Nat.digits 10 (T-1)=List.replicate j 9 := digits_nines r
  have nd : Nat.digits 10 (10^(2*j+1)+c) =
      pad (j+1) c ++ (List.replicate j 0 ++ [1]) := by
    rw [← dec_power, ← high_digits (by positivity) hcT,hK, Nat.add_comm]
  have hpr : (T-1)*(10^(2*j+1)+c)=q+T*(hi+10^(j+1)*(T-1)) := by
    rw [hK]
    have haux (v D c a b q h : ℕ) (hp : 1≤v) (h1 : b+v*a=c)
        (h2 : q+b=v) (h3 : h+(a+1)=c) :
        (v-1)*(D*v+c)=q+v*(h+D*(v-1)) := by
      zify [hp] at *
      linear_combination -h2 - (v:ℤ)*h3 + h1
    exact haux _ _ _ _ _ _ _ (by omega) hab hq hhi
  have hprod : Nat.digits 10 ((T-1)*(10^(2*j+1)+c)) =
      pad j q ++ (pad (j+1) hi ++ List.replicate j 9) := by
    have hp : 0<T-1 := by omega
    rw [hpr, high_digits (Nat.add_pos_right _ (Nat.mul_pos (by positivity) hp)) hqT,
      high_digits hp hhiT, hN]
  intro h
  have hz := h.2.2.2.2.count_eq 0
  change (1::Nat.digits 10 ((T-1)*(10^(2*j+1)+c))).count 0 =
      (Nat.digits 10 (10^(2*j+1)+c) ++ Nat.digits 10 (T-1)).count 0 at hz
  rw [hprod,nd,hN] at hz
  simp [List.count_replicate] at hz
  have zlim : (pad (j+1) hi).count 0 ≤ (pad (j+1) c).count 0+1 :=
    zeros_sub_small (by omega) hsub
  have hcnt : j ≤ (pad j q).count 0+1 := by omega
  have qsmall := low_block_small (r:=r) hqT huq (by exact Nat.le_of_succ_le_succ hcnt)
  have hmod := first_mod9 h
  change (10^(2*j+1)+c)%9=1 at hmod
  have p9 : 10^(2*j+1)%9=1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_mod,p9] at hmod
  have hc9 : c%9=0 := by omega
  have hqa : q=a+1 := by
    have num : c+q=(a+1)*T := by nlinarith only [hab,hq]
    have nm : (c+q)%9=((a+1)*T)%9 := congrArg (·%9) num
    simp only [Nat.add_mod c q 9,Nat.mul_mod (a+1) T 9,hc9,T9,zero_add,mul_one,
      Nat.mod_mod] at nm
    have aq : a+1<9 := by omega
    rw [Nat.mod_eq_of_lt aq] at nm
    rcases lt_or_eq_of_le (show q≤9 by omega) with lt | eq
    · rwa [Nat.mod_eq_of_lt lt] at nm
    · simp [eq] at nm
  have hmul : (T*a)%10=0 := by rw [Nat.mul_mod,T0]; simp
  have h4 : a<4 := by
    by_contra! hf
    have he : a=4 := by omega
    rw [he] at hab hqa
    omega
  have unitEq : (q+b)%10=0 := hq ▸ T0
  rw [Nat.add_mod, Nat.mod_eq_of_lt qsmall, ← hcb] at unitEq
  have units : a+1 < c%10 := by
    have aux (w l : ℕ) (hw : 0 < w) (h4 : w ≤ 4) (hl : l < 10)
        (hz : (w+l)%10=0) : w<l := by omega
    rw [← hqa]
    exact aux q (c%10) hqpos (by omega) (Nat.mod_lt _ (by decide)) unitEq
  have hsame : (pad (j+1) hi).count 0 = (pad (j+1) c).count 0 :=
    no_zero_gain units
  have upper := List.count_le_length (l:=pad r (q/10)) (a:=0)
  rw [pad_len] at upper
  have qupper : (pad j q).count 0 ≤ r := by
    change (q%10 :: pad r (q/10)).count 0 ≤ r
    simpa [List.count_cons,huq] using upper
  rw [hsame] at hz
  have hjr : r<j := Nat.lt_succ_self _
  omega

end OMA.S_oeis_a370911

namespace OMA.S_oeis_a370911

theorem first_minimum (r : ℕ) :
    a (10^(r+1)-1) = 10^(2*(r+1)+1)+5*10^(r+1)-5 := by
  let j := r+1
  let T := 10^j
  let U := 10^(2*j+1)
  let K := U+5*T-5
  have valid : Admissible (T-1) K := first_admissible r
  have Tlarge : 10≤T := by
    have hp : 0<10^r := by positivity
    change 10≤10^(r+1)
    rw [pow_succ]
    omega
  have T0 : T%10=0 := by change 10^(r+1)%10=0; rw [pow_succ]; omega
  have fit : ∀ k, Admissible (T-1) k → K≤k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_contra! less
      by_cases hlast : k%10=0
      · have small : k/10<k := Nat.div_lt_self hk.1 (by decide)
        have eq : 10*(k/10)=k := by omega
        have s := strip_zero (n:=T-1) (k:=k/10) (by omega) (by rw [eq]; exact hk)
        have := ih _ small s
        omega
      obtain ⟨h,hl⟩ : ∃ h, (digits k).length = h+1 := by
        have hne : digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by have := hk.1; omega)
        cases he : (digits k).length with
        | zero => exact False.elim (hne (List.length_eq_zero_iff.mp he))
        | succ h => exact ⟨_,rfl⟩
      let H := 10^h
      let c := k-H
      have sides := first_length (r:=r) hk hl
      change H<k ∧ (T-1)*c<H at sides
      have hkEq : H+c=k := by dsimp [c]; omega
      have cp : 0<c := by omega
      have Tj : j≤h := by
        by_contra! e
        have hsmall : 10*H ≤ T := by
          have z := Nat.pow_le_pow_right (by decide : 0<10) (show h+1≤j by omega)
          rwa [pow_succ'] at z
        have hlt := Nat.mul_le_mul_left (T-1) (show 1≤c by omega)
        simp only [mul_one] at hlt
        omega
      have upper : h ≤ 2*j+1 := by
        by_contra! e
        have hu : 10*U ≤ H := by
          have z := Nat.pow_le_pow_right (by decide : 0<10) (show (2*j+1)+1≤h by omega)
          rwa [pow_succ'] at z
        have tU : T≤U := Nat.pow_le_pow_right (by decide) (by omega : j≤2*j+1)
        dsimp only [K] at less
        omega
      have cm : c%9=0 := by
        have hm := first_mod9 (r:=r) hk
        have hmH : H%9=1 := by change 10^h%9=1; rw [Nat.pow_mod]; simp
        rw [← hkEq,Nat.add_mod,hmH] at hm
        omega
      rcases lt_or_eq_of_le upper with hshort | hlong
      · let d := h-j
        have de : j+d=h := by dsimp [d]; omega
        have hd : d≤j := by omega
        let D := 10^d
        have modD : D%9=1 := by change 10^d%9=1; rw [Nat.pow_mod]; simp
        have dsmall : D≤T := Nat.pow_le_pow_right (by decide) hd
        have fact : H=T*D := by change 10^h=10^j*10^d; rw [←pow_add,de]
        have clt : c<D := by
          by_contra! ng
          have cg : D+2≤c := by omega
          have hh := Nat.mul_le_mul_left (T-1) cg
          have hT' : T-1+1=T := by omega
          have calc1 : T*D ≤ (T-1)*(D+2) := by
            zify [show 1≤T by omega] at dsmall Tlarge ⊢
            nlinarith
          omega
        apply first_short_impossible (j:=j) (d:=d) (c:=c) (by omega) hd cp clt
        simpa only [de,hkEq, H] using hk
      · have eqHU : H=U := by unfold H U; rw [hlong]
        have U0 : U%10=0 := by change 10^(2*j+1)%10=0; rw [pow_succ]; omega
        have hcnz : c%10≠0 := by
          rw [← hkEq,eqHU,Nat.add_mod,U0] at hlast
          simpa using hlast
        have hcs : c < 5*T-5 := by dsimp [K] at less; omega
        apply first_long_impossible (r:=r) hcnz hcs
        rw [← hkEq,eqHU] at hk
        exact hk
  exact le_antisymm (Nat.sInf_le valid) (le_csInf (by exact ⟨K,valid⟩) (by intro k hk; exact fit k hk))

end OMA.S_oeis_a370911

namespace OMA.S_oeis_a370911

theorem second_range {j k : ℕ} (hj : 2 ≤ j) (ha : Admissible (10^j-9) k)
    (hne : k%10≠0) (hub : k≤10^(2*j)+(10^j-1)/9) :
    ∃ d c : ℕ, d≤j ∧ k=10^j*10^d+c ∧ 0<c ∧ c<10*10^d ∧ c<10^j ∧ c%10≠0 ∧
        (10^j-9)*c < 9*10^j*10^d ∧ (d=j → 9*c<10^j) := by
  let T := 10^j
  have h100 : 100 ≤ T := Nat.pow_le_pow_right (by decide : 0<10) hj
  have h10 : 10 * 10^(j-1) = T := by
    change 10*10^(j-1)=10^j
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤j)]
  have dl : (digits (T-9)).length=j := by
    have lo : j-1 < (digits (T-9)).length :=
      (Nat.lt_digits_length_iff (by decide) _).mpr (by omega)
    have hi : (digits (T-9)).length ≤ j :=
      (Nat.digits_length_le_iff (by decide) _).mpr (show T-9<T by omega)
    omega
  obtain ⟨h,hl⟩ : ∃ h, (digits k).length=h+1 := by
    have hne' : digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by have := ha.1; omega)
    cases he : (digits k).length with
    | zero => exact False.elim (hne' (List.length_eq_zero_iff.mp he))
    | succ h => exact ⟨_,rfl⟩
  let H := 10^h
  let c := k-H
  have hH : H≤k := (Nat.lt_digits_length_iff (by decide) _).mp
      (show h < (digits k).length by omega)
  have hk : H<k := lt_of_le_of_ne hH (Ne.symm (ha.2.1 h))
  have kc : H+c=k := by dsimp [c]; omega
  have cp : 0<c := by omega
  have pl := ha.2.2.2.2.length_eq
  change (1::digits ((T-9)*k)).length=(digits k ++ digits (T-9)).length at pl
  simp only [List.length_cons, List.length_append, dl, hl] at pl
  have pbound := Nat.lt_base_pow_length_digits (b:=10) (m:=(T-9)*k) (by decide)
  change (T-9)*k < 10^(digits ((T-9)*k)).length at pbound
  rw [show (digits ((T-9)*k)).length=h+j by omega, pow_add 10 h j] at pbound
  change (T-9)*k < H*T at pbound
  have bound : (T-9)*c<9*H := by
    have ht : T-9+9=T := by omega
    nlinarith only [pbound,congrArg (fun u => (T-9)*u) kc,congrArg (fun u => H*u) ht]
  have hlow : j≤h := by
    by_contra! small
    have hHsmall : 10*H≤T := by
      have z := Nat.pow_le_pow_right (by decide : 0<10) (show h+1≤j by omega)
      rwa [pow_succ'] at z
    have hc1 := Nat.mul_le_mul_left (T-9) (show 1≤c by omega)
    simp only [mul_one] at hc1
    omega
  have pow2 : 10^(2*j)=T*T := by rw [two_mul,pow_add]
  rw [pow2] at hub
  have hhigh : h≤2*j := by
    by_contra! large
    have big : 10*(T*T)≤H := by
      have z := Nat.pow_le_pow_right (by decide : 0<10) (show 2*j+1≤h by omega)
      rwa [pow_succ',pow2] at z
    have ts : T≤T*T := by nlinarith only [h100,Nat.mul_le_mul_left T (show 1≤T by omega)]
    omega
  let d := h-j
  let D := 10^d
  have de : j+d=h := by dsimp [d]; omega
  have dj : d≤j := by omega
  have dh : T*D=H := by change 10^j*10^d=10^h; rw [←pow_add,de]
  have smallc : c<10*D := by
    by_contra! big
    have le := Nat.mul_le_mul_left (T-9) big
    have a1 : 9*T ≤ (T-9)*10 := by omega
    have a2 := Nat.mul_le_mul_right D a1
    rw [← dh] at bound
    nlinarith only [a2,le,bound]
  have last (e : d=j) : 9*c<T := by
    have DT : D=T := by change 10^d=10^j; rw [e]
    rw [DT] at dh
    change k ≤ T*T+(T-1)/9 at hub
    omega
  have smallT : c<T := by
    rcases lt_or_eq_of_le dj with ed | ed
    · have z := Nat.pow_le_pow_right (by decide : 0<10) (show d+1≤j by omega)
      rw [pow_succ'] at z
      exact lt_of_lt_of_le smallc z
    · have := last ed
      omega
  have t0 : T%10=0 := by rw [← h10, Nat.mul_mod]; simp
  have h0 : H%10=0 := by rw [← dh,Nat.mul_mod,t0]; simp
  have c0 : c%10≠0 := by rw [← kc,Nat.add_mod,h0] at hne; simpa using hne
  refine ⟨d,c,dj,?_,cp,smallc,smallT,c0,?_,last⟩
  · simpa only [show 10^j*10^d=H from dh] using kc.symm
  · change (T-9)*c < 9*T*D
    rwa [mul_assoc, dh]

end OMA.S_oeis_a370911

namespace SecondDigits
open FirstDigits

private theorem pad_top (w z e : ℕ) (hz : z<10^w) (he : e<10) :
    pad (w+1) (z+10^w*e)=pad w z ++ [e] := by
  induction w generalizing z with
  | zero =>
    simp only [pow_zero] at hz
    have hz' : z=0 := by omega
    simp [pad,hz',Nat.mod_eq_of_lt he]
  | succ w ih =>
    have hpow : 10^(w+1)*e=10*(10^w*e) := by ring
    have hz' : z/10<10^w := by rw [pow_succ] at hz; omega
    change (z+10^(w+1)*e)%10 :: pad (w+1) ((z+10^(w+1)*e)/10) = (z%10 :: pad w (z/10)) ++ [e]
    rw [hpow,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<10),ih _ hz']; rfl

private theorem parts {w x : ℕ} (hx : x<10^(w+1)) :
    pad (w+1) x = pad w (x%10^w) ++ [x/10^w] := by
  have he : x/10^w < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [pow_succ,mul_comm] using hx)
  convert ← pad_top w (x%10^w) (x/10^w) (Nat.mod_lt _ (by positivity)) he using 1
  rw [Nat.mod_add_div]

private lemma shift_top (w x : ℕ) (hx : x+10^w<10^(w+1)) :
    pad (w+1) (x+10^w) = pad w (x%10^w) ++ [x/10^w+1] := by
  rw [parts hx,Nat.add_mod_right,Nat.add_div_right _ (by positivity)]

private lemma shift_sub_sum (w c e : ℕ) (he : e+1=c+10^w) (hc : c<10^(w+1))
    (hb : e<10^(w+1)) : (pad (w+1) c).sum ≤ (pad (w+1) e).sum := by
  induction w generalizing c e with
  | zero =>
    simp only [pow_zero] at he
    have : c=e := by omega
    simp [this]
  | succ w ih =>
    rw [pow_succ] at he hc hb
    have he' : e/10 < 10^(w+1) := by omega
    have hc' : c/10 < 10^(w+1) := by omega
    by_cases hr : c%10=0
    · have hq : e/10+1=c/10+10^w := by omega
      have hh := ih (c/10) (e/10) hq hc' he'
      change c%10+(pad (w+1) (c/10)).sum ≤ e%10+(pad (w+1) (e/10)).sum
      omega
    · have hq : e/10=c/10+10^w := by omega
      have hsum : (pad (w+1) (e/10)).sum = (pad (w+1) (c/10)).sum + 1 := by
        rw [hq,shift_top _ _ (hq ▸ he'),parts hc']; simp [Nat.add_assoc]
      change c%10+(pad (w+1) (c/10)).sum ≤ e%10+(pad (w+1) (e/10)).sum
      omega

private theorem pad_sum_zero {w x : ℕ} (hx : x<10^w) (h : (pad w x).sum=0) : x=0 := by
  induction w generalizing x with
  | zero => simp_all
  | succ w ih =>
    have h' : x%10+(pad w (x/10)).sum=0 := h
    have := ih (x:=x/10) (by rw [pow_succ] at hx; omega) (by omega)
    omega

end SecondDigits

namespace SecondDigits
open FirstDigits

/-- Cancel the unchanged prefix and suffix blocks in Huber's second family. -/
theorem collision {r w c E low q : ℕ}
    (hc : c<10^(w+2)) (hE : E<10^(w+2)) (hv : low<10^(r+1))
    (hadd : E+q=c+10^(w+1)) (hq : q≤9) (hl : c%10≠0) (hm : low%10=c%10)
    (hp : (pad (r+1) low ++ pad (w+2) E).Perm
          (pad (w+2) c ++ List.replicate r 0 ++ [1])) :
    low=q ∧ c<10^(w+1) := by
  have hs := hp.sum_eq
  simp only [List.sum_append,List.sum_replicate,List.sum_cons,List.sum_nil,nsmul_eq_mul,mul_zero,add_zero] at hs
  have hL : (pad (r+1) low).sum=low%10+(pad r (low/10)).sum := rfl
  have hC : (pad (w+2) c).sum=c%10+(pad (w+1) (c/10)).sum := rfl
  have hS : (pad (w+2) E).sum=E%10+(pad (w+1) (E/10)).sum := rfl
  have hQ : E/10<10^(w+1) := by rw [show w+2=(w+1)+1 by omega,pow_succ] at hE; omega
  have hP : c/10<10^(w+1) := by rw [show w+2=(w+1)+1 by omega,pow_succ] at hc; omega
  have hnum : E+q=c+10^w*10 := by simpa only [pow_succ] using hadd
  have hnb : q≤c%10 := by
    by_contra! hb
    have hdiv : E/10+1=c/10+10^w := by omega
    have hur := shift_sub_sum w (c/10) (E/10) hdiv hP hQ
    omega
  have hdiv : E/10=c/10+10^w := by omega
  have hur : (pad (w+1) (E/10)).sum=(pad (w+1) (c/10)).sum+1 := by
    rw [hdiv,shift_top _ _ (hdiv ▸ hQ),parts hP]; simp [Nat.add_assoc]
  have hq' : q=c%10 := by omega
  have hz : (pad r (low/10)).sum=0 := by omega
  have lowlt : low/10<10^r := by rw [pow_succ] at hv; omega
  have ld := pad_sum_zero lowlt hz
  have he0 : E%10=0 := by omega
  have loweq : low=q := by omega
  refine ⟨loweq,?_⟩
  let e := c/10/10^w
  have ee : e=0 := by
    by_contra hne
    have hinc : e+1≠1 := by omega
    have hc' := (List.perm_iff_count.mp hp) (e+1)
    have hcw : pad (w+2) c=c%10::(pad w (c/10%10^w) ++ [e]) := by
      change c%10::pad (w+1) (c/10)=_; rw [parts hP]
    have hew : pad (w+2) E=0::(pad w (c/10%10^w) ++ [e+1]) := by
      change E%10::pad (w+1) (E/10)=_; rw [he0,hdiv,shift_top _ _ (hdiv ▸ hQ)]
    have hlw : pad (r+1) low=c%10 :: List.replicate r 0 := by
      change low%10::pad r (low/10)=_; rw [hm,ld,pad_zero]
    rw [hcw,hew,hlw] at hc'
    simp only [List.count_append,List.count_cons,List.count_nil,beq_iff_eq] at hc'
    have h0 : (0:ℕ) ≠ e+1 := Nat.zero_ne_add_one e
    have hee : e ≠ e+1 := Nat.ne_of_lt (Nat.lt_succ_self e)
    simp only [if_neg h0,if_neg hee,if_neg (Ne.symm hinc),if_pos True.intro] at hc'
    linarith only [hc']
  have hd : c/10 < 10^w := (Nat.div_eq_zero_iff_lt (by positivity : 0<10^w)).1 ee
  rw [pow_succ]; omega

end SecondDigits

namespace HuberSecond
open OMA.S_oeis_a370911 FirstDigits

private abbrev rep (j : ℕ) := Nat.ofDigits 10 (List.replicate j 1)

private lemma rep_value (j : ℕ) : 9*rep j+1=10^j := by
  induction j with
  | zero => rfl
  | succ j h => change 9*(1+10*rep j)+1=10^(j+1); rw [pow_succ,←h]; ring

theorem n_digits (r : ℕ) : digits (10^(r+2)-9) = 1 :: List.replicate (r+1) 9 := by
  have ht : 0<10^(r+1) := by positivity
  rw [show 10^(r+2)-9 = 1+10*(10^(r+1)-1) by rw [show r+2=(r+1)+1 by omega,pow_succ]; omega]
  rw [digits,Nat.digits_add _ (by decide) _ _ (by decide) (.inl (by decide)),digits_nines]

 theorem candidate (r : ℕ) : Admissible (10^(r+2)-9) (10^(2*(r+2))+(10^(r+2)-1)/9) := by
  let j := r+2
  let O := List.replicate j 1
  let Z := List.replicate j 0
  let N := List.replicate (r+1) 9
  let K := O ++ Z ++ [1]
  let P := [1] ++ Z ++ O ++ N
  let n := 10^j-9
  let k := 10^(2*j)+(10^j-1)/9
  change Admissible n k
  have hT := rep_value j
  have hR := nines_value (r+1)
  have hj : 10^j=10^(r+1)*10 := pow_succ _ _
  have hdiv : (10^j-1)/9=rep j := by omega
  have kform : k=10^j*10^j+rep j := by
    change 10^(2*j)+(10^j-1)/9=_
    rw [hdiv,two_mul,pow_add]
  have hk : Nat.ofDigits 10 K = k := by
    rw [kform]
    simp only [K,Nat.ofDigits_append,Nat.ofDigits_singleton,Nat.ofDigits_replicate_zero,
      List.length_append,O,Z,List.length_replicate,pow_add,mul_zero,add_zero,mul_one]
    change rep j+10^j*10^j=10^j*10^j+rep j
    ring
  have hn : n+9=10^j := by
    dsimp only [n]
    have hh : 0<10^(r+1) := by positivity
    omega
  have hP : Nat.ofDigits 10 P = n*k := by
    simp only [P,N,Z,O,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,Nat.ofDigits_singleton,
      List.length_append,List.length_replicate,List.length_singleton,pow_add,pow_one,mul_zero,add_zero]
    change 1+10*10^j*rep j+10*10^j*10^j*Nat.ofDigits 10 (List.replicate (r+1) 9) = n*k
    rw [kform]
    nlinarith only [congrArg (fun x : ℕ => x*(10^j*10^j+rep j)) hn,
      congrArg (fun x : ℕ => 10*10^j*10^j*x) hR,congrArg (fun x : ℕ => x*(10^j*10^j)) hj,
      congrArg (fun x : ℕ => x*10^j) hT,hT]
  have dK : digits k=K := by
    rw [←hk]; apply Nat.digits_ofDigits _ (by decide)
    · intro x hx; simp [K,Z,O] at hx; omega
    · simp [K]
  have dP : digits (n*k)=P := by
    rw [←hP]; apply Nat.digits_ofDigits _ (by decide)
    · intro x hx; simp [P,Z,O,N] at hx; omega
    · intro h
      have hN : N≠[] := by simp [N]
      change (([1] ++ Z ++ O) ++ N).getLast _ ≠ 0
      rw [List.getLast_append_of_right_ne_nil _ _ hN]
      exact ne_of_eq_of_ne (List.eq_of_mem_replicate (List.getLast_mem hN)) (by decide)
  have dN : digits n=1::N := n_digits r
  refine ⟨by dsimp [k]; positivity,?_,?_,?_,?_⟩
  · intro e he
    have hh := Nat.digits_base_pow_mul (b:=10) (k:=e) (m:=1) (by decide) (by decide)
    simp only [mul_one] at hh
    have hcount := congrArg (List.count 1) ((he ▸ dK).symm.trans hh)
    simp [K,Z,O,List.count_replicate,j] at hcount
  · simp [dK,K]
  · rw [dN,dP]
    simp [P,List.append_assoc]
  · rw [dN,dP,dK]; apply List.perm_iff_count.mpr; intro a
    simp [P,K,List.count_cons,add_left_comm,add_assoc]

end HuberSecond

namespace HuberSecond
open FirstDigits OMA.S_oeis_a370911

private lemma word_equation {r k d c : ℕ} (ha : Admissible (10^(r+2)-9) k)
    (hk : k=10^(r+2)*10^d+c) (hp : 0<c) (hc : c<10*10^d) (hT : c<10^(r+2))
    (_hl : c%10≠0) (hrange : (10^(r+2)-9)*c<9*10^(r+2)*10^d) :
  ∃ q low E : ℕ, 0<q ∧ q≤9 ∧ low<10^(r+2) ∧ low%10=c%10 ∧
    9*c+low=q*10^(r+2) ∧ E+q=c+10^d ∧ E<10^(d+1) ∧
    (pad (r+2) low ++ pad (d+1) E).Perm (pad (d+1) c ++ List.replicate (r+1) 0 ++ [1]) := by
  let T := 10^(r+2)
  let U := 10^d
  let R := 10^(r+1)-1
  let n := T-9
  have ht : 100≤T := by
    dsimp [T]; rw [pow_add]; norm_num
    exact Nat.one_le_pow _ _ (by decide)
  have hTn : n+9=T := by dsimp [n]; omega
  have hTR : 10*R+10=T := by
    dsimp [T,R]; rw [show r+2=(r+1)+1 by omega,pow_succ]
    have hx : 0<10^(r+1) := by positivity
    omega
  have hRp : 0<R := by omega
  have hu : 0<U := pow_pos (by decide) _
  change Admissible n k at ha
  change k=T*U+c at hk
  change c<10*U at hc
  change c<T at hT
  change n*c<9*T*U at hrange
  let q := (9*c-1)/T+1
  let low := T-1-(9*c-1)%T
  let E := c+U-q
  have hm := Nat.mod_lt (9*c-1) (show 0<T by omega)
  have hsplit := Nat.mod_add_div (9*c-1) T
  have hqpos : 0<q := Nat.succ_pos _
  have hlow : low<T := (Nat.sub_le _ _).trans_lt (show T-1<T by omega)
  have hrel : 9*c+low=q*T := by dsimp [q,low]; rw [Nat.add_mul,one_mul,Nat.mul_comm _ T]; omega
  have hqle : q≤9 := by
    have h9 : q*T<10*T := by nlinarith only [hrel,hlow,hT]
    have he : q<10 := Nat.lt_of_mul_lt_mul_right h9
    omega
  have hqc : q≤c := by
    have : 9*c ≤ T*c := Nat.mul_le_mul_right c (by omega)
    have : (9*c-1)/T < c := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm c T]; omega)
    dsimp [q]; omega
  have hEq : E+q=c+U := by dsimp [E]; omega
  have he : E<10*U := by
    have hmul : E*T<10*U*T := by
      nlinarith only [hrange,congrArg (fun x : ℕ => x*c) hTn,congrArg (fun x : ℕ => x*T) hEq,hrel,Nat.zero_le low]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hm0 : low%10=c%10 := by
    have hmt : q*T=10*(q*10^(r+1)) := by dsimp [T]; rw [show r+2=(r+1)+1 by omega,pow_succ]; ring
    omega
  have he' : E<10^(d+1) := by rw [pow_succ']; exact he
  have hc' : c<10^(d+1) := by rw [pow_succ']; exact hc
  refine ⟨q,low,E,hqpos,hqle,hlow,hm0,hrel,hEq,he',?_⟩
  have hN : digits n=1::List.replicate (r+1) 9 := n_digits r
  have hK : digits k = pad (d+1) c ++ List.replicate (r+1) 0 ++ [1] := by
    have ke : k=c+10^(d+1)*10^(r+1) := by
      rw [hk]; dsimp [T,U]; rw [show r+2=(r+1)+1 by omega,pow_succ' 10 (r+1),pow_succ' 10 d]; ring
    rw [ke,digits,high_digits (by positivity) hc']
    have h := Nat.digits_base_pow_mul (b:=10) (k:=r+1) (m:=1) (by decide) (by decide)
    norm_num at h
    simp [h,List.append_assoc]
  have hP : digits (n*k)=pad (r+2) low ++ pad (d+1) E ++ List.replicate (r+1) 9 := by
    have heq : n*k=low+T*(E+10^(d+1)*R) := by
      rw [hk,pow_succ' 10 d]
      change n*(T*U+c)=low+T*(E+10*U*R)
      nlinarith only [congrArg (fun x : ℕ => x*(T*U+c)) hTn,
        congrArg (fun x : ℕ => x*T*U) hTR,congrArg (fun x : ℕ => x*T) hEq,hrel]
    rw [heq,digits,high_digits (by positivity) hlow,high_digits hRp he',digits_nines]
    simp only [List.append_assoc]
  have H := ha.2.2.2.2
  rw [hP,hK,hN] at H
  apply List.perm_iff_count.mpr
  intro z
  have hh := (List.perm_iff_count.mp H) z
  simp only [List.count_append,List.count_cons,List.count_nil] at hh ⊢
  omega

end HuberSecond

namespace HuberSecond
open OMA.S_oeis_a370911 FirstDigits

theorem minimum (r : ℕ) : a (10^(r+2)-9) = 10^(2*(r+2))+(10^(r+2)-1)/9 := by
  let j := r+2
  let T := 10^j
  let n := T-9
  let K := 10^(2*j)+(T-1)/9
  let k := a n
  have hv : Admissible n K := candidate r
  have hs : Admissible n k := Nat.sInf_mem (⟨K,hv⟩ : {x | Admissible n x}.Nonempty)
  have hub : k≤K := Nat.sInf_le hv
  have hT : 100≤T := by
    change 100≤10^(r+2); rw [pow_add]; norm_num
    have h : 0<10^r := by positivity
    omega
  have hmod : n%10≠0 := by
    change (10^(r+2)-9)%10≠0
    rw [show r+2=(r+1)+1 by omega,pow_succ]
    have h : 0<10^(r+1) := by positivity
    omega
  have hl : k%10≠0 := by
    intro hh
    have he : 10*(k/10)=k := by omega
    have h := strip_zero (n:=n) (k:=k/10) hmod (by rw [he]; exact hs)
    have hle : k≤k/10 := Nat.sInf_le h
    have hge := Nat.div_lt_self hs.1 (by decide : 1<10)
    omega
  obtain ⟨d,c,hd,hk,hc,hcB,hcT,hlc,hR,hend⟩ := second_range (j:=j) (k:=k) (by dsimp [j]; omega) hs hl hub
  obtain ⟨q,low,E,hqpos,hqmax,hlo,hml,heq,hea,heb,hperm⟩ := word_equation hs hk hc hcB hcT hlc hR
  change 9*c+low=q*T at heq
  change low<T at hlo
  have qsmall (h : 9*c<T) : q=1 := by
    have h2 : q*T<2*T := by omega
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  have hexc : low=q ∧ c<10^d := by
    cases d with
    | zero =>
      simp only [pow_zero,mul_one] at hcB hea
      have hq : q=1 := qsmall (by omega)
      have he : E=c := by omega
      have hm := hperm.sum_eq
      rw [he] at hm
      simp [List.sum_append] at hm
      have hp : (pad (r+2) low).sum=low%10+(pad (r+1) (low/10)).sum := rfl
      have h0 : (pad (r+1) (low/10)).sum=0 := by omega
      have hx : low/10<10^(r+1) := by
        change low<10^(r+2) at hlo
        rw [show r+2=(r+1)+1 by omega,pow_succ] at hlo; omega
      have hz := SecondDigits.pad_sum_zero hx h0
      rw [hq,one_mul] at heq
      omega
    | succ w =>
      exact SecondDigits.collision (r:=r+1) (w:=w) (by simpa only [pow_succ' 10 (w+1)] using hcB)
        heb hlo hea hqmax hlc hml hperm
  obtain ⟨hlq,hec⟩ := hexc
  have hq : q=1 := by
    apply qsmall
    by_cases hdj : d=j
    · exact hend hdj
    · have hdu : 10*10^d≤T := by
        rw [←pow_succ']; apply Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hval : 9*c+1=T := by simpa [hlq,hq] using heq
  have hdj : d=j := by
    by_contra h
    have hdu : 10*10^d≤T := by
      rw [←pow_succ']; apply Nat.pow_le_pow_right (by decide) (by omega)
    omega
  change k=K
  unfold K
  rw [hk,hdj,show 10^(2*j)=T*T by change 10^(2*j)=10^j*10^j; rw [two_mul,pow_add]]
  change T*T+c=T*T+(T-1)/9
  omega

end HuberSecond

namespace HuberThird
open OMA.S_oeis_a370911

private def nW (r : ℕ) : List ℕ := [6,9] ++ List.replicate r 9 ++ [9,9] ++ [9,9,3,4]
private def kW (r : ℕ) : List ℕ := [6] ++ List.replicate r 0 ++ [5,2,7,7,0,1]
private def pW (r : ℕ) : List ℕ := [6,7,9] ++ List.replicate r 9 ++ [0,9,6,9,5,2] ++
    List.replicate r 0 ++ [9,9,3,7,4]

private lemma block9 (r : ℕ) : Nat.ofDigits 10 (List.replicate r 9)+1=10^r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ,←ih]; ring

private lemma nValue (r : ℕ) : Nat.ofDigits 10 (nW r)+4=44000000*10^r := by
  simp only [nW,Nat.ofDigits_append,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_succ,pow_zero]
  nlinarith only [block9 r]

private lemma kValue (r : ℕ) : Nat.ofDigits 10 (kW r)=1077250*10^r+6 := by
  simp only [kW,Nat.ofDigits_append,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_succ,pow_zero,Nat.ofDigits_replicate_zero]
  ring

private lemma pValue (r : ℕ) : Nat.ofDigits 10 (pW r)+24=47399000000000*(10^r)^2+259691000*10^r := by
  simp only [pW,Nat.ofDigits_append,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_succ,pow_zero,Nat.ofDigits_replicate_zero]
  nlinarith only [block9 r]

private lemma nDigits (r : ℕ) : digits (Nat.ofDigits 10 (nW r)) = nW r := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx; simp [nW,List.mem_replicate] at hx; omega
  · intro h; simp [nW]

private lemma kDigits (r : ℕ) : digits (Nat.ofDigits 10 (kW r)) = kW r := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx; simp [kW,List.mem_replicate] at hx; omega
  · intro h; simp [kW]

private lemma pDigits (r : ℕ) : digits (Nat.ofDigits 10 (pW r)) = pW r := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx; simp [pW,List.mem_replicate] at hx; omega
  · intro h; simp [pW]

private lemma subword (r : ℕ) : (nW r).Sublist (pW r) := by
  have h₁ : ([6,9] : List ℕ).Sublist [6,7,9] := by decide
  have h₂ : ([9,9] : List ℕ).Sublist [0,9,6,9,5,2] := by decide
  have h₃ : ([9,9,3,4] : List ℕ).Sublist [9,9,3,7,4] := by decide
  simpa [nW,pW,List.append_assoc] using
    ((((h₁.append (.refl (List.replicate r 9))).append h₂).append (List.nil_sublist (List.replicate r 0))).append h₃)

private lemma same (r : ℕ) : (1::pW r).Perm (kW r ++ nW r) := by
  apply List.perm_iff_count.mpr
  intro a
  simp only [pW,kW,nW,List.count_cons,List.count_append,List.count_nil]
  omega

private lemma witness (r : ℕ) : Admissible (Nat.ofDigits 10 (nW r)) (Nat.ofDigits 10 (kW r)) := by
  have hn := nValue r
  have hk := kValue r
  have hprod : Nat.ofDigits 10 (nW r)*Nat.ofDigits 10 (kW r)=Nat.ofDigits 10 (pW r) := by
    rw [hk]
    nlinarith only [congrArg (fun x : ℕ => x*(1077250*10^r+6)) hn,pValue r]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro e he
    cases e with
    | zero => simp at he; omega
    | succ e => rw [pow_succ] at he; omega
  · rw [kDigits]; simp [kW]
  · rw [hprod,nDigits,pDigits]; exact subword r
  · rw [hprod,nDigits,kDigits,pDigits]; exact same r

 theorem bound (j : ℕ) (hj : 6 ≤ j) : let n := 4*(10^(j+1)+10^j-1)
      0 < a n ∧ a n ≤ 107725*10^(j-5)+6 ∧ 107725*10^(j-5)+6 < 10^(j+1)+1 := by
  obtain ⟨r,rfl⟩ : ∃ r, j=r+6 := ⟨j-6,by omega⟩
  let n := Nat.ofDigits 10 (nW r)
  let k := Nat.ofDigits 10 (kW r)
  have hn : 4*(10^(r+6+1)+10^(r+6)-1)=n := by
    have hv := nValue r
    dsimp [n]; rw [show r+6+1=r+7 by omega,pow_add,pow_add]; norm_num; omega
  have hk : 107725*10^(r+6-5)+6=k := by
    dsimp [k]; rw [show r+6-5=r+1 by omega,pow_succ,kValue]; ring
  dsimp only
  rw [hn,hk]
  have hA : Admissible n k := witness r
  have ha : Admissible n (a n) := Nat.sInf_mem (⟨k,hA⟩ : {x | Admissible n x}.Nonempty)
  refine ⟨ha.1,Nat.sInf_le hA,?_⟩
  dsimp [k]; rw [kValue,show r+6+1=r+7 by omega,pow_add]; norm_num
  have hpos : 0 < 10^r := pow_pos (by decide) _
  omega
end HuberThird

theorem OMA.solution : type_of% @OMA.S_oeis_a370911.main := by
  refine ⟨?_,?_,HuberThird.bound,?_⟩
  · intro j hj
    obtain ⟨r,rfl⟩ : ∃ r, j=r+1 := ⟨j-1,by omega⟩
    exact OMA.S_oeis_a370911.first_minimum r
  · intro j hj
    obtain ⟨r,rfl⟩ : ∃ r, j=r+2 := ⟨j-2,by omega⟩
    exact HuberSecond.minimum r
  intro h
  have he := h 6 4 (by decide) (by decide) (by decide)
  have hb := HuberThird.bound 6 (by decide)
  dsimp only at hb
  omega
