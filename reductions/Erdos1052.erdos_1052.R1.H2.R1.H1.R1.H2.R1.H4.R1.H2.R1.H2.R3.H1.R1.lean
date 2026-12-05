import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
import Mathlib

-- Credit: @Dolcruz
/-! The 223 branch forces 241 and 967. Four small primes already have
their unique suppliers, so they contribute no endpoints to the tail.
Additional finite checks bound the primes supplying 127, 241 and 967.
The prefix sieve and disjoint-path estimate are from @AlfredMelson's
reduction in PR #42452. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3

theorem exclude_prefix {P : Finset ℕ} {m e : ℕ} (V : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 14 ≤ m) (he : 6 ≤ e)
    (hm4 : m%4=2) (he4 : e%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (cl : ∀ p ∈ P, p<43999 → p ∈ V)
    (mem : ∀ q ∈ ([3,5,31,61]:List ℕ), q ∈ V)
    (num : (1+1/(2:ℚ)^14)*(1+1/(11:ℚ)^6) *
      ((∏ p ∈ V.toFinset,(1+1/(p:ℚ))) *
       (((44000:ℚ)/43998)^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
         (((44000:ℚ)/43996)^5*(11^5/(11^5-5))))) < 2) : False := by
  classical
  let D : List ℕ := [3,5,31,61]
  let Q := P.filter (fun p => p ∉ D)
  let X := V.filter (fun p => p ∉ D)
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have rul := source_rules hP E hm4 he4
  obtain ⟨_,_,uniq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have sub {p : ℕ} (hp : p ∈ Q) : p ∈ P := (Finset.mem_filter.mp hp).1
  have noD {p : ℕ} (hp : p ∈ Q) : p ∉ D := (Finset.mem_filter.mp hp).2
  have clQ : ∀ p ∈ Q, p<43999 → p ∈ X := fun p hp h =>
    List.mem_filter.mpr ⟨cl p (sub hp) h, by simpa using noD hp⟩
  have tail := upper_tail (P:=Q) (X:=X) (N:=43999) (J:=5) (by decide) (by decide)
    (fun _ hp => hP _ (sub hp)) (by
      intro q hq h2 h11 p hp hd
      obtain ⟨hmem,⟨a,b,c,d⟩,_⟩ := rul p (sub hp) q hq h2 h11 hd
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      intro h
      simp only [D,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h
      · exact noD hp (by rw [a h]; decide)
      · exact c h
      · exact noD hp (by rw [b h]; decide)
      · exact d h)
    (fun q hq h2 h11 p hp t ht => uniq q hq h2 (by simpa using h11) p (sub hp) t (sub ht)) clQ
  have ident : P.filter (fun p => p ∉ V) = Q.filter (fun p => p ∉ X) := by
    ext p
    by_cases hd : p ∈ D
    · have hv := mem p hd
      simp [Q,hd,hv]
    · simp [Q,X,hd]
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have outside : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      ((44000:ℚ)/43998)^X.length * (((44000:ℚ)/43996)^5*(11^5/(11^5-5))) := by
    rw [ident]
    convert tail using 1 <;> norm_num [W]
  have a : 1/(2:ℚ)^m ≤ 1/2^14 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm)
  have b : 1/(11:ℚ)^e ≤ 1/11^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he)
  have seed := mul_le_mul (add_le_add_right a 1) (add_le_add_right b 1)
    (by positivity : (0:ℚ) ≤ 1+1/11^e) (by norm_num : (0:ℚ) ≤ 1+1/2^14)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have bal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at bal
  have tot := mul_le_mul seed
    (mul_le_mul small outside (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at tot
  exact (not_lt_of_ge tot) num

theorem narrow {P : Finset ℕ} {U V B : List ℕ}
    (primeU : ∀ q ∈ U,q.Prime) (cl : ∀ p ∈ P,p<43999 → p ∈ U)
    (closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P,q ∣ p+1 → q ∈ P)
    (ban : ∀ p ∈ P,p ∉ B)
    (check : U.all (fun p => V.contains p || B.contains p ||
      U.any (fun q => decide (q ∣ p+1 ∧ q<p ∧ q ∉ V ∧ q ≠ 2 ∧ q ≠ 11))) = true) :
    ∀ p ∈ P,p<43999 → p ∈ V := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hn
    have row := List.all_eq_true.mp check p (cl p hp hn)
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at row
    rcases row with (v|b)|⟨q,qu,hd,lt,nv,h2,h11⟩
    · exact v
    · exact (ban p hp b).elim
    · exact (nv (ih q lt (closed q (primeU q qu) h2 h11 p hp hd) (by omega))).elim

theorem shortlist {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) (h223 : 223 ∈ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    ∀ p ∈ P,p<43999 → p ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ) := by
  have rul := source_rules hP E hm4 he4
  have cl := global_candidates hP no11 no13 rul
  obtain ⟨_,_,unq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have primeU : ∀ q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]:List ℕ), q.Prime := by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact shrink_quick (U:=[3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]) (y:=223) (b:=true) primeU cl
    (fun q hq h2 h11 p hp hd => (rul p hp q hq h2 h11 hd).1)
    (fun p hp _ hd => unq 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide))
    (fun _ => rfl) (by
      apply List.all_eq_true.mpr
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

theorem forced_pair {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) (h223 : 223 ∈ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) : 241 ∈ P ∧ 967 ∈ P := by
  have rul := source_rules hP E hm4 he4
  have cl := shortlist hP no11 no13 hm he hm4 he4 h223 E
  have closed := fun q hq h2 h11 p hp hd => (rul p hp q hq h2 h11 hd).1
  obtain ⟨_,_,unq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have primeC : ∀ q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ), q.Prime := by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have cut (V B : List ℕ) (ban : ∀ p ∈ P, p ∉ B)
      (test : ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ).all (fun p => V.contains p || B.contains p ||
        ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ).any (fun q => decide (q ∣ p+1 ∧ q<p ∧ q ∉ V ∧ q ≠ 2 ∧ q ≠ 11))) = true)
      (mem : ([3,5,31,61]:List ℕ).all (fun p => V.contains p)=true)
      (num : (1+1/(2:ℚ)^14)*(1+1/(11:ℚ)^6) *
        ((∏ p ∈ V.toFinset,(1+1/(p:ℚ))) *
         (((44000:ℚ)/43998)^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
           (((44000:ℚ)/43996)^5*(11^5/(11^5-5))))) < 2) : False := by
    exact exclude_prefix V hP hm he hm4 he4 E (narrow primeC cl closed ban test)
      (fun q hq => List.contains_iff_mem.mp (List.all_eq_true.mp mem q hq)) num
  constructor
  · by_contra n241
    refine cut [3, 5, 7, 31, 43, 61, 127, 223, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] [241] ?_ ?_ ?_ ?_
    · intro p hp hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      subst p
      exact n241 hp
    · decide
    · decide
    · decide +kernel
  · by_contra n967
    by_cases h1783 : 1783 ∈ P
    · have n9811 : 9811 ∉ P := fun hp => (by decide : 9811 ≠ 1783)
        (unq 223 (by norm_num) (by decide) (by decide) 9811 hp 1783 h1783 (by decide) (by decide))
      by_cases h5503 : 5503 ∈ P
      · have n30271 : 30271 ∉ P := fun hp => (by decide : 30271 ≠ 5503)
          (unq 43 (by decide) (by decide) (by decide) 30271 hp 5503 h5503 (by decide) (by decide))
        refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 5503, 8191, 16381] [967, 9811, 30271] ?_ ?_ ?_ ?_
        · intro p hp hb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact n967 hp
          · exact n9811 hp
          · exact n30271 hp
        · decide
        · decide
        · decide +kernel
      ·
        refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 8191, 16381, 30271] [967, 9811, 5503] ?_ ?_ ?_ ?_
        · intro p hp hb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact n967 hp
          · exact n9811 hp
          · exact h5503 hp
        · decide
        · decide
        · decide +kernel
    ·
      refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 5323, 5503, 8191, 9811, 16381, 30271] [967, 1783] ?_ ?_ ?_ ?_
      · intro p hp hb
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl | rfl
        · exact n967 hp
        · exact h1783 hp
      · decide
      · decide
      · decide +kernel

theorem seed_period {b t L : ℕ} (hL : 0<L) (h4L : 4 ∣ L) (ht : t%4=2)
    (period : (b : ZMod 241)^L=1)
    (avoid : (List.range L).all (fun i => decide (i%4 ≠ 2 ∨ (b:ZMod 241)^i+1 ≠ 0))=true) :
    ¬241 ∣ b^t+1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hit := List.all_eq_true.mp avoid (t%L) (List.mem_range.mpr (Nat.mod_lt _ hL))
  rw [decide_eq_true_eq] at hit
  have remain : t%L%4=2 := by rwa [Nat.mod_mod_of_dvd _ h4L]
  have peq : (b:ZMod 241)^t=(b:ZMod 241)^(t%L) := by
    calc
      _ = (b:ZMod 241)^(t%L+L*(t/L)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  exact (hit.resolve_left (not_not.mpr remain)) (by rwa [peq] at hz)

theorem seed967 (b t : ℕ) (ht : t%4=2) : ¬967 ∣ b^t+1 := by
  let _ : Fact (Nat.Prime 967) := ⟨by norm_num⟩
  intro hd
  have eq : t=t/2*2 := by omega
  rw [eq,pow_mul] at hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz) (by decide)

theorem supplier {P : Finset ℕ} {m e q : ℕ} (hq : q.Prime) (hmem : q ∈ P)
    (b : ¬q ∣ 2^m+1) (z : ¬q ∣ 11^e+1)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    ∃ p ∈ P,q ∣ p+1 := by
  have h : q ∣ (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) := E ▸
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem).mul_left _
  rcases hq.dvd_mul.mp h with seed|tail
  · exact ((hq.dvd_mul.mp seed).elim b (by simpa [add_comm] using z)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp tail

theorem multiplier_gap {p q L M : ℕ} (hp : p.Prime) (hd : q ∣ p+1)
    (hq : 0<q) (hM : q*M=L+1)
    (allowed : ∀ t : ℕ, t.Prime → t ∣ p+1 → t<M → t ∈ ([2,11,43,127,223,241,967,1783]:List ℕ))
    (exc : ℕ) (test : ∀ k : ℕ, k<M → ∃ w : ℕ,
      q*k ≤ 1 ∨ q*k-1=exc ∨ (1<w ∧ w<q*k-1 ∧ w ∣ q*k-1) ∨
      (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1)) :
    p=exc ∨ L ≤ p := by
  obtain ⟨k,hk⟩ := hd
  by_cases large : L ≤ p
  · exact Or.inr large
  have km : k<M := by
    by_contra h
    have := Nat.mul_le_mul_left q (show M ≤ k by omega)
    omega
  have pos : 1<q*k := by have := hp.two_le; omega
  have sub : q*k-1=p := by omega
  obtain ⟨w,small|eq|⟨hw,low,div⟩|⟨hw,dwk,cop⟩⟩ := test k km
  · omega
  · exact Or.inl (sub.symm.trans eq)
  · rw [sub] at low div
    rcases (Nat.dvd_prime hp).mp div with h|h <;> omega
  · let t := w.minFac
    have pr : t.Prime := Nat.minFac_prime (by omega)
    have dt : t ∣ w := Nat.minFac_dvd _
    have dvd := dt.trans dwk
    have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at pos
    have htp : t ∣ p+1 := hk ▸ dvd.trans (dvd_mul_left _ _)
    have ht := allowed t pr htp (lt_of_le_of_lt (Nat.le_of_dvd kp dvd) km)
    have fixed (a : ℕ) (ha : a ∈ ([2,11,43,127,223,241,967,1783]:List ℕ)) :
        a ∣ 11132548099776466 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hbad := Nat.dvd_gcd dt (fixed t ht)
    rw [cop] at hbad
    exact (pr.ne_one (Nat.dvd_one.mp hbad)).elim

theorem scan241 : ∀ k : ℕ, k<242 → ∃ w : ℕ,
    241*k ≤ 1 ∨ 241*k-1=0 ∨ (1<w ∧ w<241*k-1 ∧ w ∣ 241*k-1) ∨
      (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1) := by
  let T := fun k w : ℕ => 241*k ≤ 1 ∨ 241*k-1=0 ∨
    (1<w ∧ w<241*k-1 ∧ w ∣ 241*k-1) ∨ (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1)
  let _ : DecidableRel T := fun k w => by dsimp [T]; infer_instance
  intro k hk
  by_cases h121 : k<121
  ·
    by_cases h60 : k<60
    ·
      exact check_block T [0, 2, 13, 3, 3, 5, 3, 7, 41, 3, 5, 2, 3, 13, 7, 3, 3, 17, 3, 19, 5, 3, 3, 23, 3, 5, 13, 3, 7, 29, 3, 31, 11, 3, 17, 5, 3, 37, 19, 3, 5, 41, 3, 2, 23, 3, 23, 47, 3, 7, 5, 3, 13, 53, 3, 5, 7, 3, 29, 59] 0 k (by decide +kernel) (by omega) (by change k<60; omega)
    ·
      exact check_block T [3, 61, 31, 3, 3, 5, 3, 67, 17, 3, 5, 71, 3, 73, 37, 3, 19, 7, 3, 79, 5, 3, 41, 83, 3, 5, 5, 3, 3, 89, 3, 7, 23, 3, 47, 5, 3, 97, 7, 3, 5, 101, 3, 103, 13, 3, 53, 107, 3, 109, 5, 3, 7, 113, 3, 5, 29, 3, 59, 7, 3] 60 k (by decide +kernel) (by omega) (by change k<121; omega)
  ·
    by_cases h181 : k<181
    ·
      exact check_block T [2, 61, 3, 31, 5, 3, 2, 109, 3, 5, 131, 3, 7, 67, 3, 17, 137, 3, 139, 5, 3, 71, 13, 3, 5, 73, 3, 37, 149, 3, 151, 19, 3, 7, 5, 3, 157, 79, 3, 5, 7, 3, 163, 41, 3, 83, 167, 3, 13, 5, 3, 3, 173, 3, 5, 5, 3, 89, 179, 3] 121 k (by decide +kernel) (by omega) (by change k<181; omega)
    ·
      exact check_block T [181, 7, 3, 23, 5, 3, 17, 47, 3, 5, 191, 3, 193, 97, 3, 7, 197, 3, 199, 5, 3, 101, 7, 3, 5, 103, 3, 13, 19, 3, 211, 53, 3, 107, 5, 3, 7, 109, 3, 5, 13, 3, 2, 7, 3, 113, 227, 3, 229, 5, 3, 29, 233, 3, 5, 59, 3, 7, 239, 3, 2] 181 k (by decide +kernel) (by omega) (by change k<242; omega)

theorem scan967 : ∀ k : ℕ, k<704 → ∃ w : ℕ,
    967*k ≤ 1 ∨ 967*k-1=1933 ∨ (1<w ∧ w<967*k-1 ∧ w ∣ 967*k-1) ∨
      (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1) := by
  let T := fun k w : ℕ => 967*k ≤ 1 ∨ 967*k-1=1933 ∨
    (1<w ∧ w<967*k-1 ∧ w ∣ 967*k-1) ∨ (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1)
  let _ : DecidableRel T := fun k w => by dsimp [T]; infer_instance
  intro k hk
  by_cases h352 : k<352
  ·
    by_cases h176 : k<176
    ·
      by_cases h88 : k<88
      ·
        exact check_block T [0, 2, 0, 3, 3, 5, 3, 7, 5, 3, 5, 2, 3, 13, 7, 3, 3, 17, 3, 19, 5, 3, 3, 23, 3, 5, 13, 3, 7, 29, 3, 31, 11, 3, 17, 5, 3, 37, 19, 3, 5, 41, 3, 2, 157, 3, 23, 47, 3, 7, 5, 3, 13, 53, 3, 5, 7, 3, 29, 59, 3, 61, 31, 3, 3, 5, 3, 67, 17, 3, 5, 71, 3, 73, 37, 3, 19, 7, 3, 79, 5, 3, 41, 83, 3, 5, 13, 3] 0 k (by decide +kernel) (by omega) (by change k<88; omega)
      ·
        exact check_block T [3, 89, 3, 7, 23, 3, 47, 5, 3, 97, 7, 3, 5, 101, 3, 103, 13, 3, 53, 107, 3, 109, 5, 3, 7, 113, 3, 5, 29, 3, 59, 7, 3, 2, 61, 3, 31, 5, 3, 2, 5, 3, 5, 131, 3, 7, 67, 3, 17, 137, 3, 139, 5, 3, 71, 13, 3, 5, 73, 3, 37, 149, 3, 151, 19, 3, 7, 5, 3, 157, 79, 3, 5, 7, 3, 163, 41, 3, 83, 167, 3, 13, 5, 3, 3, 173, 3, 5] 88 k (by decide +kernel) (by omega) (by change k<176; omega)
    ·
      by_cases h264 : k<264
      ·
        exact check_block T [7, 3, 89, 179, 3, 181, 7, 3, 23, 5, 3, 17, 47, 3, 5, 191, 3, 193, 97, 3, 7, 197, 3, 199, 5, 3, 101, 7, 3, 5, 103, 3, 13, 19, 3, 211, 53, 3, 107, 5, 3, 7, 109, 3, 5, 13, 3, 2, 7, 3, 113, 227, 3, 229, 5, 3, 29, 233, 3, 5, 59, 3, 7, 239, 3, 2, 13, 3, 61, 5, 3, 13, 31, 3, 5, 251, 3, 23, 23, 3, 3, 257, 3, 7, 5, 3, 131, 263] 176 k (by decide +kernel) (by omega) (by change k<264; omega)
      ·
        exact check_block T [3, 5, 7, 3, 67, 269, 3, 271, 17, 3, 137, 5, 3, 277, 139, 3, 5, 281, 3, 283, 71, 3, 13, 7, 3, 17, 5, 3, 73, 293, 3, 5, 37, 3, 149, 13, 3, 7, 151, 3, 19, 5, 3, 307, 7, 3, 5, 311, 3, 313, 157, 3, 79, 317, 3, 29, 5, 3, 7, 17, 3, 5, 163, 3, 41, 7, 3, 331, 83, 3, 167, 5, 3, 337, 13, 3, 5, 31, 3, 7, 7, 3, 173, 347, 3, 349, 5, 3] 264 k (by decide +kernel) (by omega) (by change k<352; omega)
  ·
    by_cases h528 : k<528
    ·
      by_cases h440 : k<440
      ·
        exact check_block T [3, 353, 3, 5, 89, 3, 179, 359, 3, 19, 181, 3, 7, 5, 3, 367, 23, 3, 5, 7, 3, 373, 17, 3, 47, 13, 3, 379, 5, 3, 191, 383, 3, 5, 193, 3, 97, 389, 3, 17, 7, 3, 197, 5, 3, 397, 199, 3, 5, 401, 3, 13, 101, 3, 7, 37, 3, 409, 5, 3, 103, 7, 3, 5, 13, 3, 19, 419, 3, 421, 211, 3, 53, 5, 3, 7, 107, 3, 5, 431, 3, 433, 7, 3, 109, 19, 3, 439] 352 k (by decide +kernel) (by omega) (by change k<440; omega)
      ·
        exact check_block T [5, 3, 13, 443, 3, 5, 19, 3, 7, 449, 3, 41, 113, 3, 227, 5, 3, 457, 229, 3, 5, 461, 3, 463, 29, 3, 233, 467, 3, 7, 5, 3, 59, 2, 3, 5, 7, 3, 239, 479, 3, 13, 89, 3, 3, 5, 3, 487, 61, 3, 5, 491, 3, 17, 13, 3, 31, 7, 3, 499, 5, 3, 251, 503, 3, 5, 23, 3, 3, 509, 3, 7, 7, 3, 257, 5, 3, 47, 7, 3, 5, 521, 3, 523, 131, 3, 263, 17] 440 k (by decide +kernel) (by omega) (by change k<528; omega)
    ·
      by_cases h616 : k<616
      ·
        exact check_block T [3, 23, 5, 3, 7, 13, 3, 5, 67, 3, 269, 7, 3, 541, 271, 3, 17, 5, 3, 547, 137, 3, 5, 19, 3, 7, 277, 3, 139, 557, 3, 13, 5, 3, 281, 563, 3, 5, 283, 3, 71, 569, 3, 571, 13, 3, 7, 5, 3, 577, 17, 3, 5, 7, 3, 53, 73, 3, 293, 587, 3, 19, 5, 3, 37, 593, 3, 5, 149, 3, 13, 599, 3, 601, 7, 3, 151, 5, 3, 607, 19, 3, 5, 13, 3, 613, 307, 3] 528 k (by decide +kernel) (by omega) (by change k<616; omega)
      ·
        exact check_block T [7, 617, 3, 619, 5, 3, 311, 7, 3, 5, 313, 3, 157, 17, 3, 631, 79, 3, 317, 5, 3, 7, 29, 3, 5, 641, 3, 643, 7, 3, 17, 647, 3, 59, 5, 3, 163, 653, 3, 5, 41, 3, 7, 659, 3, 661, 331, 3, 83, 5, 3, 23, 167, 3, 5, 61, 3, 673, 337, 3, 13, 677, 3, 7, 5, 3, 31, 683, 3, 5, 7, 3, 3, 13, 3, 691, 173, 3, 347, 5, 3, 17, 349, 3, 5, 701, 3, 19] 616 k (by decide +kernel) (by omega) (by change k<704; omega)

theorem scan127 : ∀ k : ℕ, k<1892 → ∃ w : ℕ,
    127*k ≤ 1 ∨ 127*k-1=32257 ∨ (1<w ∧ w<127*k-1 ∧ w ∣ 127*k-1) ∨
      (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1) := by
  let T := fun k w : ℕ => 127*k ≤ 1 ∨ 127*k-1=32257 ∨
    (1<w ∧ w<127*k-1 ∧ w ∣ 127*k-1) ∨ (1<w ∧ w ∣ k ∧ Nat.gcd w 11132548099776466=1)
  let _ : DecidableRel T := fun k w => by dsimp [T]; infer_instance
  intro k hk
  by_cases h946 : k<946
  ·
    by_cases h473 : k<473
    ·
      by_cases h236 : k<236
      ·
        by_cases h118 : k<118
        ·
          by_cases h59 : k<59
          ·
            exact check_block T [0, 2, 11, 3, 3, 5, 3, 7, 5, 3, 5, 2, 3, 13, 7, 3, 3, 17, 3, 19, 5, 3, 3, 23, 3, 5, 13, 3, 7, 29, 3, 31, 17, 3, 17, 5, 3, 37, 19, 3, 5, 41, 3, 2, 37, 3, 23, 47, 3, 7, 5, 3, 13, 53, 3, 5, 7, 3, 29] 0 k (by decide +kernel) (by omega) (by change k<59; omega)
          ·
            exact check_block T [59, 3, 61, 31, 3, 3, 5, 3, 67, 17, 3, 5, 71, 3, 73, 37, 3, 19, 7, 3, 79, 5, 3, 41, 83, 3, 5, 67, 3, 3, 89, 3, 7, 23, 3, 47, 5, 3, 97, 7, 3, 5, 101, 3, 103, 13, 3, 53, 107, 3, 109, 5, 3, 7, 113, 3, 5, 29, 3] 59 k (by decide +kernel) (by omega) (by change k<118; omega)
        ·
          by_cases h177 : k<177
          ·
            exact check_block T [59, 7, 3, 2, 61, 3, 31, 5, 3, 2, 5, 3, 5, 131, 3, 7, 67, 3, 17, 137, 3, 139, 5, 3, 71, 13, 3, 5, 73, 3, 37, 149, 3, 151, 19, 3, 7, 5, 3, 157, 79, 3, 5, 7, 3, 163, 41, 3, 83, 167, 3, 13, 5, 3, 3, 173, 3, 5, 7] 118 k (by decide +kernel) (by omega) (by change k<177; omega)
          ·
            exact check_block T [3, 89, 179, 3, 181, 7, 3, 23, 5, 3, 17, 47, 3, 5, 191, 3, 193, 97, 3, 7, 197, 3, 199, 5, 3, 101, 7, 3, 5, 103, 3, 13, 19, 3, 211, 53, 3, 107, 5, 3, 7, 109, 3, 5, 13, 3, 2, 7, 3, 113, 227, 3, 229, 5, 3, 29, 233, 3, 5] 177 k (by decide +kernel) (by omega) (by change k<236; omega)
      ·
        by_cases h354 : k<354
        ·
          by_cases h295 : k<295
          ·
            exact check_block T [59, 3, 7, 239, 3, 2, 73, 3, 61, 5, 3, 13, 31, 3, 5, 251, 3, 23, 0, 3, 3, 257, 3, 7, 5, 3, 131, 263, 3, 5, 7, 3, 67, 269, 3, 271, 17, 3, 137, 5, 3, 277, 139, 3, 5, 281, 3, 283, 71, 3, 13, 7, 3, 17, 5, 3, 73, 293, 3] 236 k (by decide +kernel) (by omega) (by change k<295; omega)
          ·
            exact check_block T [5, 37, 3, 149, 13, 3, 7, 151, 3, 19, 5, 3, 307, 7, 3, 5, 311, 3, 313, 157, 3, 79, 317, 3, 29, 5, 3, 7, 17, 3, 5, 163, 3, 41, 7, 3, 331, 83, 3, 167, 5, 3, 337, 13, 3, 5, 31, 3, 7, 7, 3, 173, 347, 3, 349, 5, 3, 3, 353] 295 k (by decide +kernel) (by omega) (by change k<354; omega)
        ·
          by_cases h413 : k<413
          ·
            exact check_block T [3, 5, 89, 3, 179, 359, 3, 19, 181, 3, 7, 5, 3, 367, 23, 3, 5, 7, 3, 373, 17, 3, 47, 13, 3, 379, 5, 3, 191, 383, 3, 5, 193, 3, 97, 389, 3, 17, 7, 3, 197, 5, 3, 397, 199, 3, 5, 401, 3, 13, 101, 3, 7, 37, 3, 409, 5, 3, 103] 354 k (by decide +kernel) (by omega) (by change k<413; omega)
          ·
            exact check_block T [7, 3, 5, 13, 3, 19, 419, 3, 421, 211, 3, 53, 5, 3, 7, 107, 3, 5, 431, 3, 433, 7, 3, 109, 19, 3, 439, 5, 3, 13, 443, 3, 5, 13, 3, 7, 449, 3, 41, 113, 3, 227, 5, 3, 457, 229, 3, 5, 461, 3, 463, 29, 3, 233, 467, 3, 7, 5, 3, 59] 413 k (by decide +kernel) (by omega) (by change k<473; omega)
    ·
      by_cases h709 : k<709
      ·
        by_cases h591 : k<591
        ·
          by_cases h532 : k<532
          ·
            exact check_block T [2, 3, 5, 7, 3, 239, 479, 3, 13, 41, 3, 3, 5, 3, 487, 61, 3, 5, 491, 3, 17, 13, 3, 31, 7, 3, 499, 5, 3, 251, 503, 3, 5, 23, 3, 3, 509, 3, 7, 7, 3, 257, 5, 3, 47, 7, 3, 5, 521, 3, 523, 131, 3, 263, 17, 3, 23, 5, 3] 473 k (by decide +kernel) (by omega) (by change k<532; omega)
          ·
            exact check_block T [7, 13, 3, 5, 67, 3, 269, 7, 3, 541, 271, 3, 17, 5, 3, 547, 137, 3, 5, 19, 3, 7, 277, 3, 139, 557, 3, 13, 5, 3, 281, 563, 3, 5, 283, 3, 71, 569, 3, 571, 13, 3, 7, 5, 3, 577, 17, 3, 5, 7, 3, 53, 73, 3, 293, 587, 3, 19, 5] 532 k (by decide +kernel) (by omega) (by change k<591; omega)
        ·
          by_cases h650 : k<650
          ·
            exact check_block T [3, 37, 593, 3, 5, 149, 3, 13, 599, 3, 601, 7, 3, 151, 5, 3, 607, 19, 3, 5, 13, 3, 613, 307, 3, 7, 617, 3, 619, 5, 3, 311, 7, 3, 5, 313, 3, 157, 17, 3, 631, 79, 3, 317, 5, 3, 7, 29, 3, 5, 641, 3, 643, 7, 3, 17, 647, 3, 59] 591 k (by decide +kernel) (by omega) (by change k<650; omega)
          ·
            exact check_block T [5, 3, 163, 653, 3, 5, 41, 3, 7, 659, 3, 661, 331, 3, 83, 5, 3, 23, 167, 3, 5, 61, 3, 673, 337, 3, 13, 677, 3, 7, 5, 3, 31, 683, 3, 5, 7, 3, 3, 13, 3, 691, 173, 3, 347, 5, 3, 17, 349, 3, 5, 701, 3, 19, 29, 3, 353, 7, 3] 650 k (by decide +kernel) (by omega) (by change k<709; omega)
      ·
        by_cases h827 : k<827
        ·
          by_cases h768 : k<768
          ·
            exact check_block T [709, 5, 3, 89, 23, 3, 5, 179, 3, 359, 719, 3, 7, 19, 3, 181, 5, 3, 727, 7, 3, 5, 17, 3, 733, 367, 3, 23, 67, 3, 739, 5, 3, 7, 743, 3, 5, 373, 3, 17, 7, 3, 751, 47, 3, 13, 5, 3, 757, 379, 3, 5, 761, 3, 7, 191, 3, 383, 13] 709 k (by decide +kernel) (by omega) (by change k<768; omega)
          ·
            exact check_block T [3, 769, 5, 3, 193, 773, 3, 5, 97, 3, 389, 19, 3, 71, 17, 3, 7, 5, 3, 787, 197, 3, 5, 7, 3, 13, 397, 3, 199, 797, 3, 17, 5, 3, 401, 73, 3, 5, 13, 3, 101, 809, 3, 811, 7, 3, 37, 5, 3, 19, 409, 3, 5, 821, 3, 823, 103, 3, 7] 768 k (by decide +kernel) (by omega) (by change k<827; omega)
        ·
          by_cases h886 : k<886
          ·
            exact check_block T [827, 3, 829, 5, 3, 13, 7, 3, 5, 19, 3, 419, 839, 3, 29, 421, 3, 211, 5, 3, 7, 53, 3, 5, 23, 3, 853, 7, 3, 107, 857, 3, 859, 5, 3, 431, 863, 3, 5, 433, 3, 7, 79, 3, 13, 109, 3, 19, 5, 3, 877, 439, 3, 5, 881, 3, 883, 13, 3] 827 k (by decide +kernel) (by omega) (by change k<886; omega)
          ·
            exact check_block T [443, 887, 3, 7, 5, 3, 3, 19, 3, 5, 7, 3, 449, 29, 3, 17, 41, 3, 113, 5, 3, 907, 227, 3, 5, 911, 3, 83, 457, 3, 229, 7, 3, 919, 5, 3, 461, 13, 3, 5, 463, 3, 29, 929, 3, 7, 233, 3, 467, 5, 3, 937, 7, 3, 5, 941, 3, 23, 59, 3] 886 k (by decide +kernel) (by omega) (by change k<946; omega)
  ·
    by_cases h1419 : k<1419
    ·
      by_cases h1182 : k<1182
      ·
        by_cases h1064 : k<1064
        ·
          by_cases h1005 : k<1005
          ·
            exact check_block T [3, 947, 3, 13, 5, 3, 7, 953, 3, 5, 239, 3, 479, 7, 3, 31, 13, 3, 3, 5, 3, 2, 5, 3, 5, 971, 3, 7, 487, 3, 61, 977, 3, 89, 5, 3, 491, 983, 3, 5, 17, 3, 13, 23, 3, 991, 31, 3, 7, 5, 3, 997, 499, 3, 5, 7, 3, 17, 251] 946 k (by decide +kernel) (by omega) (by change k<1005; omega)
          ·
            exact check_block T [3, 503, 19, 3, 1009, 5, 3, 23, 1013, 3, 5, 7, 3, 509, 1019, 3, 1021, 7, 3, 3, 5, 3, 13, 257, 3, 5, 1031, 3, 1033, 47, 3, 7, 17, 3, 1039, 5, 3, 521, 7, 3, 5, 523, 3, 131, 1049, 3, 1051, 263, 3, 17, 5, 3, 7, 23, 3, 5, 1061, 3, 1063] 1005 k (by decide +kernel) (by omega) (by change k<1064; omega)
        ·
          by_cases h1123 : k<1123
          ·
            exact check_block T [7, 3, 13, 97, 3, 1069, 5, 3, 67, 29, 3, 5, 269, 3, 7, 13, 3, 23, 541, 3, 271, 5, 3, 1087, 17, 3, 5, 1091, 3, 1093, 547, 3, 137, 1097, 3, 7, 5, 3, 19, 1103, 3, 5, 7, 3, 277, 1109, 3, 101, 139, 3, 557, 5, 3, 1117, 13, 3, 5, 19, 3] 1064 k (by decide +kernel) (by omega) (by change k<1123; omega)
          ·
            exact check_block T [1123, 281, 3, 563, 7, 3, 1129, 5, 3, 283, 103, 3, 5, 71, 3, 569, 17, 3, 7, 571, 3, 13, 5, 3, 31, 7, 3, 5, 1151, 3, 1153, 577, 3, 17, 13, 3, 19, 5, 3, 7, 1163, 3, 5, 53, 3, 73, 7, 3, 1171, 293, 3, 587, 5, 3, 107, 19, 3, 5, 1181] 1123 k (by decide +kernel) (by omega) (by change k<1182; omega)
      ·
        by_cases h1300 : k<1300
        ·
          by_cases h1241 : k<1241
          ·
            exact check_block T [3, 7, 37, 3, 593, 1187, 3, 29, 5, 3, 149, 1193, 3, 5, 13, 3, 599, 109, 3, 1201, 601, 3, 7, 5, 3, 17, 151, 3, 5, 7, 3, 1213, 607, 3, 19, 1217, 3, 23, 5, 3, 13, 1223, 3, 5, 613, 3, 307, 1229, 3, 1231, 7, 3, 617, 5, 3, 1237, 619, 3, 5] 1182 k (by decide +kernel) (by omega) (by change k<1241; omega)
          ·
            exact check_block T [17, 3, 113, 311, 3, 7, 29, 3, 1249, 5, 3, 313, 7, 3, 5, 157, 3, 17, 1259, 3, 13, 631, 3, 79, 5, 3, 7, 317, 3, 5, 31, 3, 19, 7, 3, 29, 1277, 3, 1279, 5, 3, 641, 1283, 3, 5, 643, 3, 7, 1289, 3, 1291, 17, 3, 647, 5, 3, 1297, 59, 3] 1241 k (by decide +kernel) (by omega) (by change k<1300; omega)
        ·
          by_cases h1359 : k<1359
          ·
            exact check_block T [5, 1301, 3, 1303, 163, 3, 653, 1307, 3, 7, 5, 3, 41, 13, 3, 5, 7, 3, 659, 1319, 3, 1321, 661, 3, 331, 5, 3, 1327, 83, 3, 5, 2, 3, 31, 23, 3, 167, 7, 3, 13, 5, 3, 61, 17, 3, 5, 673, 3, 337, 19, 3, 7, 13, 3, 677, 5, 3, 23, 7] 1300 k (by decide +kernel) (by omega) (by change k<1359; omega)
          ·
            exact check_block T [3, 5, 1361, 3, 29, 31, 3, 683, 1367, 3, 37, 5, 3, 7, 1373, 3, 5, 37, 3, 13, 7, 3, 1381, 691, 3, 173, 5, 3, 19, 347, 3, 5, 13, 3, 7, 17, 3, 349, 2, 3, 1399, 5, 3, 701, 23, 3, 5, 19, 3, 3, 1409, 3, 17, 353, 3, 7, 5, 3, 13, 709] 1359 k (by decide +kernel) (by omega) (by change k<1419; omega)
    ·
      by_cases h1655 : k<1655
      ·
        by_cases h1537 : k<1537
        ·
          by_cases h1478 : k<1478
          ·
            exact check_block T [3, 5, 7, 3, 1423, 89, 3, 23, 1427, 3, 1429, 5, 3, 179, 1433, 3, 5, 359, 3, 719, 1439, 3, 131, 7, 3, 19, 5, 3, 1447, 181, 3, 5, 1451, 3, 1453, 727, 3, 7, 31, 3, 1459, 5, 3, 17, 7, 3, 5, 733, 3, 367, 13, 3, 1471, 23, 3, 67, 5, 3, 7] 1419 k (by decide +kernel) (by omega) (by change k<1478; omega)
          ·
            exact check_block T [739, 3, 5, 1481, 3, 1483, 7, 3, 743, 1487, 3, 1489, 5, 3, 373, 1493, 3, 5, 17, 3, 7, 1499, 3, 19, 751, 3, 47, 5, 3, 137, 13, 3, 5, 1511, 3, 17, 757, 3, 379, 37, 3, 7, 5, 3, 761, 1523, 3, 5, 7, 3, 191, 139, 3, 1531, 383, 3, 13, 5, 3] 1478 k (by decide +kernel) (by omega) (by change k<1537; omega)
        ·
          by_cases h1596 : k<1596
          ·
            exact check_block T [29, 769, 3, 5, 23, 3, 1543, 193, 3, 773, 7, 3, 1549, 5, 3, 97, 1553, 3, 5, 389, 3, 19, 1559, 3, 7, 71, 3, 17, 5, 3, 1567, 7, 3, 5, 1571, 3, 13, 787, 3, 197, 19, 3, 1579, 5, 3, 7, 1583, 3, 5, 13, 3, 397, 7, 3, 37, 199, 3, 797, 5] 1537 k (by decide +kernel) (by omega) (by change k<1596; omega)
          ·
            exact check_block T [3, 1597, 17, 3, 5, 1601, 3, 7, 401, 3, 73, 1607, 3, 1609, 5, 3, 13, 1613, 3, 5, 101, 3, 809, 1619, 3, 1621, 811, 3, 7, 5, 3, 1627, 37, 3, 5, 7, 3, 23, 19, 3, 409, 1637, 3, 149, 5, 3, 821, 31, 3, 5, 823, 3, 103, 17, 3, 13, 7, 3, 827] 1596 k (by decide +kernel) (by omega) (by change k<1655; omega)
      ·
        by_cases h1773 : k<1773
        ·
          by_cases h1714 : k<1714
          ·
            exact check_block T [5, 3, 1657, 829, 3, 5, 151, 3, 1663, 13, 3, 7, 1667, 3, 1669, 5, 3, 19, 7, 3, 5, 419, 3, 839, 23, 3, 41, 29, 3, 421, 5, 3, 7, 211, 3, 5, 19, 3, 1693, 7, 3, 53, 1697, 3, 1699, 5, 3, 23, 13, 3, 5, 853, 3, 7, 1709, 3, 29, 107, 3] 1655 k (by decide +kernel) (by omega) (by change k<1714; omega)
          ·
            exact check_block T [857, 5, 3, 17, 859, 3, 5, 1721, 3, 1723, 431, 3, 863, 157, 3, 7, 5, 3, 433, 1733, 3, 5, 7, 3, 79, 37, 3, 1741, 13, 3, 109, 5, 3, 1747, 19, 3, 5, 17, 3, 1753, 877, 3, 439, 7, 3, 1759, 5, 3, 881, 41, 3, 5, 883, 3, 13, 29, 3, 7, 443] 1714 k (by decide +kernel) (by omega) (by change k<1773; omega)
        ·
          by_cases h1832 : k<1832
          ·
            exact check_block T [3, 887, 5, 3, 1777, 7, 3, 5, 13, 3, 2, 11, 3, 19, 1787, 3, 1789, 5, 3, 7, 163, 3, 5, 449, 3, 29, 7, 3, 1801, 17, 3, 41, 5, 3, 13, 113, 3, 5, 1811, 3, 7, 907, 3, 227, 23, 3, 17, 5, 3, 911, 1823, 3, 5, 83, 3, 457, 31, 3, 1831] 1773 k (by decide +kernel) (by omega) (by change k<1832; omega)
          ·
            exact check_block T [229, 3, 7, 5, 3, 167, 919, 3, 5, 7, 3, 19, 461, 3, 13, 1847, 3, 2, 5, 3, 463, 17, 3, 5, 29, 3, 929, 13, 3, 1861, 7, 3, 233, 5, 3, 1867, 467, 3, 5, 1871, 3, 1873, 937, 3, 7, 1877, 3, 1879, 5, 3, 941, 7, 3, 5, 23, 3, 59, 1889, 3, 31] 1832 k (by decide +kernel) (by omega) (by change k<1892; omega)

theorem supplier_bounds {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) (h223 : 223 ∈ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) {p : ℕ} (hp : p ∈ P) (large : 223<p) :
    (241 ∣ p+1 → 58321 ≤ p) ∧ (967 ∣ p+1 → p=1933 ∨ 680767 ≤ p) ∧
    (127 ∣ p+1 → 77977 ≤ p → 240283 ≤ p) := by
  have rul := source_rules hP E hm4 he4
  have cl := shortlist hP no11 no13 hm he hm4 he4 h223 E
  obtain ⟨_,_,unq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have allowed : ∀ t : ℕ, t.Prime → t ∣ p+1 → t<1892 → t ∈ ([2,11,43,127,223,241,967,1783]:List ℕ) := by
    intro t pr hd ht
    by_cases h2 : t=2
    · subst t; decide
    by_cases h11 : t=11
    · subst t; decide
    obtain ⟨hq,⟨a,b,c,d⟩,_⟩ := rul p hp t pr h2 h11 hd
    have h3 : t ≠ 3 := fun e => by have := a e; omega
    have h31 : t ≠ 31 := fun e => by have := b e; omega
    have h7 : t ≠ 7 := by
      rintro rfl
      have := unq 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      omega
    have short := cl t hq (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at short ⊢
    omega
  constructor
  · intro h
    have gap := multiplier_gap (q:=241) (L:=58321) (M:=242) (hP p hp).1 h (by decide)
      (by decide) (fun t pr dv ht => allowed t pr dv (by omega)) 0 scan241
    omega
  constructor
  · intro h
    exact multiplier_gap (q:=967) (L:=680767) (M:=704) (hP p hp).1 h (by decide)
      (by decide) (fun t pr dv ht => allowed t pr dv (by omega)) 1933 scan967
  · intro h lo
    have gap := multiplier_gap (q:=127) (L:=240283) (M:=1892) (hP p hp).1 h (by decide)
      (by decide) allowed 32257 scan127
    omega

theorem arithmetic {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (h14 : 14 ≤ padicValNat 2 n) (h13 : ¬13 ∣ n)
    (h223n : 223 ∣ n) (prev : (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 77977 ≤ p)) :
    241 ∣ n ∧ 967 ∣ n ∧ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) ∧ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) ∧ (1933 ∣ n ∨ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 967 ∣ p+1 ∧ 680767 ≤ p)) := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({11}:Finset ℕ))
  have hzn : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr11 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have mem {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have no13 : 13 ∉ P := fun hp => h13 (Nat.dvd_of_mem_primeFactors (mem hp))
  have h223 : 223 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by norm_num,h223n,h.2.ne'⟩⟩,by decide⟩
  obtain ⟨a,b⟩ := forced_pair hP no11 no13 h14 h6 h4 he4 h223 E
  obtain ⟨p,hp,dp⟩ := supplier (by norm_num : Nat.Prime 241) a
    (seed_period (L:=24) (by decide) (by decide) h4 (by decide) (by decide))
    (seed_period (L:=48) (by decide) (by decide) he4 (by decide) (by decide)) E
  obtain ⟨t,ht,dt⟩ := supplier (by norm_num : Nat.Prime 967) b (seed967 2 m h4) (seed967 11 e he4) E
  have largeP : 223<p := by have := Nat.le_of_dvd (by omega : 0<p+1) dp; omega
  have largeT : 223<t := by have := Nat.le_of_dvd (by omega : 0<t+1) dt; omega
  obtain ⟨r,pr,rd,_,dr,old⟩ := prev
  have hr : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by omega,Nat.mem_primeFactors.mpr ⟨pr,rd,h.2.ne'⟩⟩,by simpa using (show r ≠ 11 by omega)⟩
  have bounds := fun {s : ℕ} (hs : s ∈ P) (hl : 223<s) => supplier_bounds hP no11 no13 h14 h6 h4 he4 h223 E hs hl
  have get {s : ℕ} (hsP : s ∈ P) : s.Prime ∧ s ∣ n ∧ n.factorization s=1 := by
    refine ⟨(hP s hsP).1,Nat.dvd_of_mem_primeFactors (mem hsP),hs s (mem hsP) (hP s hsP).2 ?_⟩
    rintro rfl
    exact no11 hsP
  obtain ⟨pp,pn,pe⟩ := get hp
  obtain ⟨tp,tn,te⟩ := get ht
  exact ⟨(get a).2.1,(get b).2.1,
    ⟨r,pr,rd,(get hr).2.2,dr,(bounds hr (by omega)).2.2 dr old⟩,
    ⟨p,pp,pn,pe,dp,(bounds hp largeP).1 dp⟩,
    ((bounds ht largeT).2.1 dt).imp (fun eq : t=1933 => by simpa only [eq] using tn)
      (fun hi => ⟨t,tp,tn,te,dt,hi⟩)⟩


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → 1933 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 967 ∣ p+1 ∧ 680767 ≤ p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 prev h223
  have lift (x : ℕ) (h : 12 ≤ x) (r : x%4=2) : 14 ≤ x := by omega
  have hi := lift (padicValNat 2 n) h12 h4
  obtain ⟨h241,h967,d127,d241,small|large⟩ := arithmetic hn hs h6 he4 h4 hi h13 h223 prev
  · exact le_trans (hA n hn hs h6 he4 h4 h20 h28 h7 h13 hi h127 h223 h241 h967 d127 d241 small) (le_max_left A B)
  · exact le_trans (hB n hn hs h6 he4 h4 h20 h28 h7 h13 hi h127 h223 h241 h967 d127 d241 large) (le_max_right A B)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1
