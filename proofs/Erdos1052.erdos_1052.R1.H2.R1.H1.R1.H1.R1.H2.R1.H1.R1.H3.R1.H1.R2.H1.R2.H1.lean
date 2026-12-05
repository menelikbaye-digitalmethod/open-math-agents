import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2
import Mathlib

/-!
# Finite exclusion for the closed forest of H1 (reduction PR 59027)

A frontier search over the forest T. The state keeps a level L, the open roots O
(elements up to L with no parent up to L), the remaining ternary budget b and the exact
abundance pn/pd of the elements up to L. The smallest element t of T in (L, 2L] satisfies
t+1 = 2^a 3^j m, with m the product of some open roots, so it is among the computed
candidates; primes pass a ban list, small trial division and a base-2 Fermat test.
A branch closes when the product already exceeds the upper end, or when the lower end
cannot be reached: by the remainder bound multi_remainder of the merged ancestor reduction
(each remaining branch uses one open root or one unit of the budget) and the Mersenne tail
bound tail_bound, the elements above L contribute at most ((L+2)/L)^(|O|+b) (L+2)/(L-2).
The search is checked in the kernel. Reused lemmas: multi_remainder, tail_bound, B_anti,
two_mul_le from the merged ancestor reductions; modPow is from the merged proof of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.
-/

namespace D2F59027

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m

def prods : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | x :: xs, B => prods xs B ++ (if x ≤ B then (prods xs (B / x)).map (fun d => x * d) else [])

def lift : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, w, L => if L+1 < w then w-1 else lift f (2*w) L

def upTo : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (n+1) :: upTo n

def small : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def ban : List ℕ := [3,7,11,17,43,67,83,257,331,661]

def ok (c : ℕ) : Bool :=
  ban.all (fun x => decide (x ≠ c)) && small.all (fun p => decide (p < c → c % p ≠ 0)) &&
    decide (modPow c 2 64 (c-1) = 1)

def cands (O : List ℕ) (b L : ℕ) : List (ℕ × ℕ) :=
  (prods O (2*L+1)).flatMap (fun d => (upTo b).filterMap (fun j =>
    if decide (L < lift 64 (3^j*d) L) && decide (lift 64 (3^j*d) L ≤ 2*L) && ok (lift 64 (3^j*d) L)
    then some (lift 64 (3^j*d) L, j) else none))

def LOn : ℕ := 187353*2^33-1

def HIn : ℕ := 187353*2^33+1

def search : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, O, b, pn, pd, L =>
    decide (5 ≤ L) && decide (L < 2^62) && decide (0 < pd) &&
    (decide (HIn*pd < 2^50*pn) ||
     decide (2^50*pn*(L+2)^(O.length+b+1) < LOn*pd*L^(O.length+b)*(L-2)) ||
     ((cands O b L).all (fun cj => search f (cj.1 :: O.filter (fun x => decide ((cj.1+1) % x ≠ 0)))
        (b - cj.2) (pn*(cj.1+1)) (pd*cj.1) cj.1) &&
      search f O b pn pd (2*L)))


theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm

theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]

theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem prods_mem {s l : List ℕ} (h : s.Sublist l) :
    ∀ B, (∀ x ∈ s, 0 < x) → s.prod ≤ B → s.prod ∈ prods l B := by
  induction h with
  | slnil => intro B _ _; simp [prods]
  | cons x h ih =>
    intro B hp hB
    simp only [prods, List.mem_append]
    exact Or.inl (ih B hp hB)
  | cons_cons x h ih =>
    intro B hp hB
    rename_i s' l'
    have hx : 0 < x := hp x (by simp)
    have hs : ∀ y ∈ s', 0 < y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hpos : 0 < s'.prod := List.prod_pos hs
    rw [List.prod_cons] at hB ⊢
    have hxB : x ≤ B := le_trans (Nat.le_mul_of_pos_right x hpos) hB
    simp only [prods, List.mem_append, if_pos hxB, List.mem_map]
    right
    refine ⟨s'.prod, ih (B / x) hs ?_, rfl⟩
    exact (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hB)

theorem lift_eq : ∀ f w a t L : ℕ, 0 < w → w * 2^a = t+1 → L < t → t ≤ 2*L → a < f →
    lift f w L = t := by
  intro f
  induction f with
  | zero => intro w a t L _ _ _ _ h; omega
  | succ f ih =>
    intro w a t L hw he hL ht ha
    rcases a with _ | a
    · simp only [pow_zero, mul_one] at he
      simp only [lift]
      rw [if_pos (by omega)]
      omega
    · have h2 : w * 2 ≤ w * 2^(a+1) := by
        apply Nat.mul_le_mul_left
        have := Nat.one_le_two_pow (n := a)
        rw [pow_succ]; omega
      simp only [lift]
      rw [if_neg (by omega)]
      exact ih (2*w) a t L (by omega) (by rw [← he, pow_succ]; ring) hL ht (by omega)

theorem mem_upTo : ∀ n j : ℕ, j ≤ n → j ∈ upTo n := by
  intro n
  induction n with
  | zero => intro j hj; simp [upTo]; omega
  | succ n ih =>
    intro j hj
    simp only [upTo, List.mem_cons]
    rcases Nat.lt_or_ge j (n+1) with h | h
    · exact Or.inr (ih j (by omega))
    · exact Or.inl (by omega)

structure Hyp (T : Finset ℕ) : Prop where
  pr : ∀q∈T,q.Prime ∧ q≠2 ∧ q≠3
  dis : Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ)
  cl : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈T
  un : ∀ q ∈ T, ∀ r ∈ T, ∀ t ∈ T, q ∣ r+1 → q ∣ t+1 → r = t
  sq : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1
  lo : 187353/131072-1/(2:ℚ)^50≤(∏q∈T,(((q:ℚ)+1)/q))
  hi : (∏q∈T,(((q:ℚ)+1)/q))≤187353/131072+1/(2:ℚ)^50

structure Valid (T : Finset ℕ) (O : List ℕ) (b pn pd L : ℕ) : Prop where
  opn : ∀ c ∈ T, c ≤ L → (∀ r ∈ T, r ≤ L → ¬ c ∣ r+1) → c ∈ O
  bud : ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 ≤ b
  prd : ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) = (pn:ℚ)/pd

theorem ok_of_mem {T : Finset ℕ} (H : Hyp T) {t : ℕ} (ht : t ∈ T) (h64 : t < 2^64) :
    ok t = true := by
  obtain ⟨hp, h2, h3⟩ := H.pr t ht
  have hnb : t ∉ ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) := Finset.disjoint_left.mp H.dis ht
  have h1 : 1 < t := hp.one_lt
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx hxt
    subst hxt
    simp only [ban, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    omega
  · intro p hp' hpt hmod
    have hp1 : 1 < p := by simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hp'; omega
    rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · rw [modPow_correct _ _ _ _ (by omega) (by omega)]
    have := Fact.mk hp
    have hne : (2 : ZMod t) ≠ 0 := by
      intro h
      have h' : ((2:ℕ) : ZMod t) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      interval_cases t <;> simp_all
    have hf := ZMod.pow_card_sub_one_eq_one hne
    have hf' : ((2^(t-1) : ℕ) : ZMod t) = ((1:ℕ) : ZMod t) := by push_cast; exact hf
    rw [ZMod.natCast_eq_natCast_iff'] at hf'
    rw [hf', Nat.mod_eq_of_lt h1]

theorem split_odd (n : ℕ) (hn : n ≠ 0) :
    ∃ m, (3^(n.factorization 3) * m) * 2^(n.factorization 2) = n ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ m ∣ n := by
  have hu : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  refine ⟨ordCompl[3] (ordCompl[2] n), ?_, ?_, ?_, ?_⟩
  · have e1 := Nat.ordProj_mul_ordCompl_eq_self n 2
    have e2 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] n) 3
    have hf : (ordCompl[2] n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_ordCompl]
      exact Finsupp.erase_ne (by norm_num)
    rw [← hf, e2, mul_comm]
    exact e1
  · intro h2
    exact Nat.not_dvd_ordCompl Nat.prime_two hn (dvd_trans h2 (Nat.ordCompl_dvd _ _))
  · exact Nat.not_dvd_ordCompl Nat.prime_three hu
  · exact dvd_trans (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _)

theorem mem_cands {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t : ℕ} (V : Valid T O b pn pd L)
    (ht : t ∈ T) (hL : L < t) (h2L : t ≤ 2*L) (h62 : L < 2^62)
    (hmin : ∀ q ∈ T, L < q → t ≤ q) : (t, (t+1).factorization 3) ∈ cands O b L := by
  classical
  obtain ⟨hp, ht2, ht3⟩ := H.pr t ht
  obtain ⟨m, hm, m2, m3, mdvd⟩ := split_odd (t+1) (by omega)
  have hjb : (t+1).factorization 3 ≤ b := by
    have : (t+1).factorization 3 ≤ ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨ht, hL⟩)
    exact this.trans V.bud
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos mdvd (by omega)
  have hsf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxm : x ∣ m := dvd_trans (Dvd.intro x rfl) hxx
    have hx2 : x ≠ 2 := by rintro rfl; exact m2 hxm
    have hx3 : x ≠ 3 := by rintro rfl; exact m3 hxm
    exact H.sq t ht x hx hx2 hx3 (dvd_trans hxm mdvd) (by rw [pow_two]; exact dvd_trans hxx mdvd)
  have hO : ∀ q ∈ m.primeFactors, q ∈ O := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by rintro rfl; exact m2 hqm
    have hq3 : q ≠ 3 := by rintro rfl; exact m3 hqm
    have hqt : q ∣ t+1 := dvd_trans hqm mdvd
    have hqT := H.cl t ht q hqp hq2 hq3 hqt
    have hlt : 2*q ≤ t+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hqp hq2 hp ht2 hqt
    have hqL : q ≤ L := by
      by_contra hc
      have := hmin q hqT (by omega)
      have := hqp.two_le
      omega
    refine V.opn q hqT hqL ?_
    intro r hr hrL hdiv
    have := H.un q hqT t ht r hr hqt hdiv
    omega
  let s := O.dedup.filter (fun x => decide (x ∈ m.primeFactors))
  have hsub : s.Sublist O := List.Sublist.trans (List.filter_sublist) (List.dedup_sublist O)
  have hnd : s.Nodup := (List.nodup_dedup O).filter _
  have hsf' : s.toFinset = m.primeFactors := by
    ext x
    simp only [s, List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hO x h, h⟩⟩
  have hprod : s.prod = m := by
    have h1 := List.prod_toFinset (fun x : ℕ => x) hnd
    simp only [List.map_id'] at h1
    rw [← h1, hsf']
    exact Nat.prod_primeFactors_of_squarefree hsf
  have hmem : m ∈ prods O (2*L+1) := by
    rw [← hprod]
    refine prods_mem hsub _ ?_ ?_
    · intro x hx
      have : x ∈ s.toFinset := List.mem_toFinset.mpr hx
      rw [hsf'] at this
      exact (Nat.prime_of_mem_primeFactors this).pos
    · rw [hprod]; have := Nat.le_of_dvd (by omega) mdvd; omega
  have hlift : lift 64 (3^((t+1).factorization 3)*m) L = t := by
    refine lift_eq 64 _ ((t+1).factorization 2) t L (by positivity) hm hL h2L ?_
    by_contra hc
    have h1 : 2^64 ≤ 2^((t+1).factorization 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2^((t+1).factorization 2) ≤ t+1 := Nat.le_of_dvd (by omega) (Dvd.intro_left _ hm)
    omega
  have hok : ok t = true := ok_of_mem H ht (by omega)
  simp only [cands, List.mem_flatMap, List.mem_filterMap]
  refine ⟨m, hmem, (t+1).factorization 3, mem_upTo b _ hjb, ?_⟩
  rw [hlift]
  simp [hL, h2L, hok]

theorem inc_valid {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t : ℕ} (V : Valid T O b pn pd L)
    (ht : t ∈ T) (hL : L < t) (hmin : ∀ q ∈ T, L < q → t ≤ q) :
    Valid T (t :: O.filter (fun x => decide ((t+1) % x ≠ 0))) (b - (t+1).factorization 3)
      (pn*(t+1)) (pd*t) t := by
  have ht0 : t ≠ 0 := (H.pr t ht).1.ne_zero
  have e1 : T.filter (fun q => L < q) = insert t (T.filter (fun q => t < q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hLq⟩
      have := hmin q hq hLq
      rcases Nat.eq_or_lt_of_le this with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, hL⟩
      · exact ⟨hq, by omega⟩
  have e2 : T.filter (fun q => q ≤ t) = insert t (T.filter (fun q => q ≤ L)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqt⟩
      by_cases h : q = t
      · exact Or.inl h
      · right
        refine ⟨hq, ?_⟩
        by_contra hc
        have := hmin q hq (by omega)
        omega
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hq, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hct hno
    by_cases h : c = t
    · subst h; exact List.mem_cons_self
    · have hcL : c ≤ L := by
        by_contra hh
        have := hmin c hc (by omega)
        omega
      have hcO := V.opn c hc hcL (fun r hr hrL => hno r hr (by omega))
      have hnd : ¬ c ∣ t+1 := hno t ht le_rfl
      apply List.mem_cons_of_mem
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hcO, fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)⟩
  · have hb := V.bud
    rw [e1, Finset.sum_insert (by simp)] at hb
    omega
  · rw [e2, Finset.prod_insert (by simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hL), V.prd]
    push_cast
    ring

theorem skip_valid {T : Finset ℕ} {O : List ℕ} {b pn pd L : ℕ} (V : Valid T O b pn pd L)
    (hno : ∀ q ∈ T, L < q → 2*L < q) : Valid T O b pn pd (2*L) := by
  have e1 : T.filter (fun q => 2*L < q) = T.filter (fun q => L < q) := by
    apply Finset.filter_congr
    intro q hq
    constructor
    · intro h; omega
    · exact hno q hq
  have e2 : T.filter (fun q => q ≤ 2*L) = T.filter (fun q => q ≤ L) := by
    apply Finset.filter_congr
    intro q hq
    constructor
    · intro h; by_contra hc; have := hno q hq (by omega); omega
    · intro h; omega
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hcL hno'
    have hcL' : c ≤ L := by by_contra hh; have := hno c hc (by omega); omega
    exact V.opn c hc hcL' (fun r hr hrL => hno' r hr (by omega))
  · rw [e1]; exact V.bud
  · rw [e2]; exact V.prd

theorem prod_ge {T : Finset ℕ} (H : Hyp T) (L : ℕ) :
    ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) ≤ ∏ q ∈ T, (((q:ℚ)+1)/q) := by
  have hpos : ∀ q ∈ T, (0:ℚ) ≤ ((q:ℚ)+1)/q := fun q _ => by positivity
  have hone : ∀ q ∈ T, (1:ℚ) ≤ ((q:ℚ)+1)/q := by
    intro q hq
    have : (0:ℚ) < q := by exact_mod_cast (H.pr q hq).1.pos
    rw [le_div_iff₀ this]; linarith
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q ≤ L)]
  have h1 : (1:ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q ≤ L), (((q:ℚ)+1)/q) := by
    have := Finset.prod_le_prod (s := T.filter (fun q : ℕ => ¬ q ≤ L)) (f := fun _ : ℕ => (1:ℚ))
      (g := fun q : ℕ => ((q:ℚ)+1)/q) (fun _ _ => zero_le_one)
      (fun q hq => hone q (Finset.mem_filter.mp hq).1)
    simpa using this
  have h0 : (0:ℚ) ≤ ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) :=
    Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
  exact le_mul_of_one_le_right h0 h1

theorem prod_le {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L : ℕ} (V : Valid T O b pn pd L)
    (hL : 5 ≤ L) :
    ∏ q ∈ T, (((q:ℚ)+1)/q) ≤ (pn:ℚ)/pd * ((((L:ℚ)+2)/L)^(O.length+b) * (((L:ℚ)+2)/((L:ℚ)-2))) := by
  classical
  obtain ⟨Hs, M, hH, hM, hHp, hMp, hHu, hHo, hle⟩ :=
    E11EightMod48.E5RemainderLeaves.multi_remainder (Q := T) (K := T.filter (fun q => q ≤ L)) (Finset.filter_subset _ _) H.pr H.cl H.un
  beta_reduce at hle
  rw [V.prd] at hle
  have hLq : (5:ℚ) ≤ L := by exact_mod_cast hL
  have hbig : ∀ p ∈ T \ T.filter (fun q => q ≤ L), L+1 ≤ p ∧ p ∈ T := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hp
    exact ⟨hp.2 hp.1, hp.1⟩
  have Bnn : ∀ p : ℕ, 2 ≤ p → (0:ℚ) ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    intro p hp
    have : (2:ℚ) ≤ p := by exact_mod_cast hp
    apply div_nonneg <;> linarith
  have hc1 : (1:ℚ) ≤ ((L:ℚ)+2)/L := by rw [le_div_iff₀ (by linarith)]; linarith
  have hBc : ∀ p ∈ Hs, ((p:ℚ)+1)/((p:ℚ)-1) ≤ ((L:ℚ)+2)/L := by
    intro p hp
    obtain ⟨h1, _⟩ := hbig p (hH hp)
    calc ((p:ℚ)+1)/((p:ℚ)-1) ≤ (((L+1:ℕ):ℚ)+1)/(((L+1:ℕ):ℚ)-1) :=
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (by omega) h1
      _ = ((L:ℚ)+2)/L := by push_cast; congr 1 <;> ring
  have hcard : Hs.card ≤ O.length + b := by
    have hsplit : Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card +
        (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
      calc Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) ∪
            Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
            apply Finset.card_le_card
            intro p hp
            by_cases h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hA : (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ O.length := by
      let f : ℕ → ℕ := fun p => if h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1 then h.choose else 0
      have hf : ∀ p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
          f p ∈ T.filter (fun q => q ≤ L) ∧ f p ∣ p+1 := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [f, dif_pos h]
        exact h.choose_spec
      calc _ ≤ O.toFinset.card := by
            apply Finset.card_le_card_of_injOn f
            · intro p hp
              have hp' : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              obtain ⟨hK, hd⟩ := hf p hp'
              have hpH := (Finset.mem_filter.mp hp').1
              have hK' := Finset.mem_filter.mp hK
              have := List.mem_toFinset.mpr (V.opn (f p) hK'.1 hK'.2 (fun r hr hrL =>
                hHo p hpH (f p) hK hd r (Finset.mem_filter.mpr ⟨hr, hrL⟩)))
              simpa using this
            · intro p hp p' hp' he
              have hp1 : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              have hp2 : p' ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp'
              obtain ⟨hK, hd⟩ := hf p hp1
              obtain ⟨hK', hd'⟩ := hf p' hp2
              rw [← he] at hd'
              exact hHu p (Finset.mem_filter.mp hp1).1 p' (Finset.mem_filter.mp hp2).1 (f p) hK hd hd'
        _ ≤ O.length := List.toFinset_card_le O
    have hB : (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ b := by
      calc _ = ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1), 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
              (p+1).factorization 3 := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hpH, hno⟩ := Finset.mem_filter.mp hp
            obtain ⟨⟨q, hq, hqd⟩, _⟩ := hHp p hpH
            rw [Finset.mem_insert] at hq
            rcases hq with rfl | hq
            · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hqd
            · exact absurd ⟨q, hq, hqd⟩ hno
        _ ≤ ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 := by
            apply Finset.sum_le_sum_of_subset
            intro p hp
            obtain ⟨h1, h2⟩ := hbig p (hH (Finset.mem_filter.mp hp).1)
            exact Finset.mem_filter.mpr ⟨h2, by omega⟩
        _ ≤ b := V.bud
    omega
  have hHnn : 0 ≤ ∏ p ∈ Hs, ((p:ℚ)+1)/((p:ℚ)-1) :=
    Finset.prod_nonneg (fun p hp => Bnn p (by have := (hbig p (hH hp)).1; omega))
  have hMnn : 0 ≤ ∏ p ∈ M, ((p:ℚ)+1)/((p:ℚ)-1) :=
    Finset.prod_nonneg (fun p hp => Bnn p (by have := (hbig p (hM hp)).1; omega))
  have hHB : ∏ p ∈ Hs, ((p:ℚ)+1)/((p:ℚ)-1) ≤ (((L:ℚ)+2)/L)^(O.length+b) := by
    calc _ ≤ ∏ p ∈ Hs, (((L:ℚ)+2)/L) :=
          Finset.prod_le_prod (fun p hp => Bnn p (by have := (hbig p (hH hp)).1; omega)) hBc
      _ = (((L:ℚ)+2)/L)^Hs.card := Finset.prod_const _
      _ ≤ (((L:ℚ)+2)/L)^(O.length+b) := pow_le_pow_right₀ hc1 hcard
  have hMB : ∏ p ∈ M, ((p:ℚ)+1)/((p:ℚ)-1) ≤ ((L:ℚ)+2)/((L:ℚ)-2) := by
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound M.card M (L+1) rfl (by omega)
      (fun q hq => (hbig q (hM hq)).1) ?_
    · push_cast at this
      calc _ ≤ _ := this
        _ = _ := by congr 1 <;> ring
    · intro q hq q' hq' hlt
      obtain ⟨e, he⟩ := hMp q hq
      obtain ⟨e', he'⟩ := hMp q' hq'
      have h1 : 2^e < 2^e' := by omega
      have h2 : e < e' := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
      have h3 : 2^(e+1) ≤ 2^e' := Nat.pow_le_pow_right (by norm_num) h2
      rw [pow_succ] at h3
      omega
  have hP : (0:ℚ) ≤ (pn:ℚ)/pd := by positivity
  calc _ ≤ _ := hle
    _ ≤ (pn:ℚ)/pd * ((((L:ℚ)+2)/L)^(O.length+b) * (((L:ℚ)+2)/((L:ℚ)-2))) := by
        apply mul_le_mul_of_nonneg_left _ hP
        exact mul_le_mul hHB hMB hMnn (pow_nonneg (by linarith) _)

theorem sound : ∀ f (O : List ℕ) (b pn pd L : ℕ), search f O b pn pd L = true →
    ∀ T, Hyp T → Valid T O b pn pd L → False := by
  intro f
  induction f with
  | zero => intro O b pn pd L h; simp [search] at h
  | succ f ih =>
    intro O b pn pd L h T H V
    simp only [search, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h5, h62⟩, hpd⟩, (hup | hlow) | ⟨hc, hskip⟩⟩ := h
    · have h1 := (prod_ge H L).trans H.hi
      rw [V.prd] at h1
      have h2 : ((HIn * pd : ℕ) : ℚ) < ((2^50 * pn : ℕ) : ℚ) := by exact_mod_cast hup
      have hpd' : (0:ℚ) < pd := by exact_mod_cast hpd
      rw [div_le_iff₀ hpd'] at h1
      simp only [HIn] at h2
      push_cast at h2
      linarith
    · have h1 := H.lo.trans (prod_le H V h5)
      have h2 : ((2^50*pn*(L+2)^(O.length+b+1) : ℕ) : ℚ) <
          ((LOn*pd*L^(O.length+b)*(L-2) : ℕ) : ℚ) := by exact_mod_cast hlow
      simp only [LOn] at h2
      push_cast [Nat.cast_sub (show 2 ≤ L by omega)] at h2
      have hpd' : (0:ℚ) < pd := by exact_mod_cast hpd
      have hL' : (5:ℚ) ≤ L := by exact_mod_cast h5
      have hL2 : (0:ℚ) < (L:ℚ) - 2 := by linarith
      have hLp : (0:ℚ) < (L:ℚ) := by linarith
      have hLne : (L:ℚ) ≠ 0 := hLp.ne'
      have hL2ne : (L:ℚ) - 2 ≠ 0 := hL2.ne'
      have hpdne : (pd:ℚ) ≠ 0 := hpd'.ne'
      rw [show (pn:ℚ)/pd * ((((L:ℚ)+2)/L)^(O.length+b) * (((L:ℚ)+2)/((L:ℚ)-2))) =
          (pn * ((L:ℚ)+2)^(O.length+b+1)) / (pd * (L:ℚ)^(O.length+b) * ((L:ℚ)-2)) by
          rw [div_pow]; field_simp; ring] at h1
      rw [le_div_iff₀ (mul_pos (mul_pos hpd' (pow_pos hLp _)) hL2)] at h1
      norm_num at h1 h2
      linarith
    · by_cases hex : ∃ t ∈ T, L < t ∧ t ≤ 2*L
      · classical
        have hne : (T.filter (fun q => L < q ∧ q ≤ 2*L)).Nonempty := by
          obtain ⟨t, ht, h1, h2⟩ := hex
          exact ⟨t, Finset.mem_filter.mpr ⟨ht, h1, h2⟩⟩
        set t := (T.filter (fun q => L < q ∧ q ≤ 2*L)).min' hne with htdef
        have htm := Finset.min'_mem _ hne
        rw [← htdef] at htm
        obtain ⟨ht, htL, ht2⟩ := Finset.mem_filter.mp htm
        have hmin : ∀ q ∈ T, L < q → t ≤ q := by
          intro q hq hLq
          by_cases hq2 : q ≤ 2*L
          · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hq, hLq, hq2⟩)
          · omega
        have hmem := mem_cands H V ht htL ht2 h62 hmin
        have := hc _ hmem
        exact ih _ _ _ _ _ this T H (inc_valid H V ht htL hmin)
      · exact ih _ _ _ _ _ hskip T H (skip_valid V (fun q hq hLq => by
          by_contra hh
          exact hex ⟨q, hq, hLq, by omega⟩))

theorem search_ok : search 100 [5] 1 6 5 5 = true := by decide +kernel

end D2F59027

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2.H1 := by
  intro T hpr hdis h5 hcl hun hsq hbud hlo hhi
  have H : D2F59027.Hyp T := ⟨hpr, hdis, hcl, hun, hsq, hlo, hhi⟩
  refine D2F59027.sound 100 [5] 1 6 5 5 D2F59027.search_ok T H ⟨?_, ?_, ?_⟩
  · intro c hc hc5 _
    obtain ⟨hp, h2, h3⟩ := hpr c hc
    have : c = 5 := by
      interval_cases c <;> first | rfl | omega | (norm_num at hp)
    simp [this]
  · have h6 : 1 ≤ (5+1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by norm_num) (by norm_num)
    have hs := Finset.sum_filter_add_sum_filter_not T (fun q => 5 < q) (fun q => (q+1).factorization 3)
    have hle : (5+1).factorization 3 ≤ ∑ q ∈ T.filter (fun q => ¬ 5 < q), (q+1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨h5, by norm_num⟩)
    omega
  · have e : T.filter (fun q => q ≤ 5) = {5} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hq5⟩
        obtain ⟨hp, h2, h3⟩ := hpr q hq
        interval_cases q <;> first | rfl | omega | (norm_num at hp)
      · rintro rfl
        exact ⟨h5, le_rfl⟩
    rw [e, Finset.prod_singleton]
    norm_num
