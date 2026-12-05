import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! In the 4111 branch an explicit reciprocal-sum bound controls every ordinary prime above one million.
Five finite upper bounds then force precisely one of 8191 and 8221 and constrain its supplying prime. -/

open Finset
open scoped BigOperators

namespace Val257Core

private abbrev base : Finset ℕ := {3,5,7,19,31,223,607}

theorem stripped {m e : ℕ} {P : Finset ℕ}
    (hbase : base ⊆ P)
    (E : (2^m + 1)*(1 + 257^e) * ∏ p ∈ P, (p+1) =
      2^(m+1)*257^e * ∏ p ∈ P, p) :
    (2^m + 1)*(1 + 257^e)*8388608 * ∏ p ∈ P \ base, (p+1) =
      2^(m+1)*257^e*4196191 * ∏ p ∈ P \ base, p := by
  have a : ∏ p ∈ base, p = 8371401045 := by decide +kernel
  have b : ∏ p ∈ base, (p+1) = 16735272960 := by decide +kernel
  rw [← prod_sdiff hbase (f:=fun p : ℕ => p+1),
      ← prod_sdiff hbase (f:=fun p : ℕ => p)] at E
  change (2^m+1)*(1+257^e)*((∏ p ∈ P \ base, (p+1))*(∏ p ∈ base, (p+1))) =
    2^(m+1)*257^e*((∏ p ∈ P \ base, p)*(∏ p ∈ base, p)) at E
  rw [a,b] at E
  apply Nat.eq_of_mul_eq_mul_left (n:=1995) (by decide)
  calc _ = (2^m+1)*(1+257^e)*((∏ p ∈ P \ base, (p+1))*16735272960) := by ring
       _ = _ := E
       _ = _ := by ring

theorem lower {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {p : ℕ} (hp : p ∈ Q) : 2222 < p := by
  have hd : 0 < ∏ r ∈ Q.erase p, r :=
    Finset.prod_pos fun r hr => (hQ r (mem_of_mem_erase hr)).pos
  have hle : ∏ r ∈ Q.erase p, r ≤ ∏ r ∈ Q.erase p, (r+1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  rw [← Finset.prod_erase_mul Q (fun r : ℕ => r+1) hp,
    ← Finset.prod_erase_mul Q (fun r : ℕ => r) hp] at E
  have bin : 0 < 2^m := by positivity
  have seed : 0 < 257^e := by positivity
  rw [pow_succ] at E
  have hnum : 2^m*257^e*8388608 < (2^m+1)*(1+257^e)*8388608 := by nlinarith
  by_contra! hsmall
  have hweight : 2*4196191*p ≤ 8388608*(p+1) := by omega
  have hleft : 2^m*257^e*(2*4196191*p)*(∏ r ∈ Q.erase p, r) <
      (2^m+1)*(1+257^e)*8388608*(p+1)*∏ r ∈ Q.erase p, (r+1) := by
    calc _ ≤ 2^m*257^e*(8388608*(p+1))*(∏ r ∈ Q.erase p, r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hweight)
         _ = (2^m*257^e*8388608)*((p+1)*(∏ r ∈ Q.erase p, r)) := by ring
         _ < ((2^m+1)*(1+257^e)*8388608)*((p+1)*(∏ r ∈ Q.erase p, r)) :=
      Nat.mul_lt_mul_of_pos_right hnum (Nat.mul_pos (by omega) hd)
         _ ≤ ((2^m+1)*(1+257^e)*8388608)*((p+1)*(∏ r ∈ Q.erase p, (r+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
         _ = _ := by ring
  nlinarith only [E,hleft]

theorem extra_residue {m e : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hQ3 : 3 ∉ Q)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {p : ℕ} (hp : p ∈ Q) : p % 3 = 1 := by
  have no : ¬ 3 ∣ ∏ r ∈ Q, r := by
    intro h
    obtain ⟨r,hr,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp h
    exact hQ3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ r hr)).mp hd) ▸ hr)
  have out : ¬ 3 ∣ 2^(m+1)*257^e*4196191*∏ r ∈ Q,r := by
    have h₂ : ¬3 ∣ 2^(m+1) := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have h₂₅₇ : ¬3 ∣ 257^e := fun h => (by decide : ¬3 ∣ 257) (Nat.prime_three.dvd_of_dvd_pow h)
    norm_num [Nat.Prime.dvd_mul Nat.prime_three,h₂,h₂₅₇,no]
  have no_add : ¬ 3 ∣ p+1 := fun h =>
    out (E ▸ dvd_mul_of_dvd_right (h.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp)) _)
  have no_p : ¬3 ∣ p := fun h =>
    hQ3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp)).mp h) ▸ hp)
  omega

theorem donor {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {r p : ℕ} (hr : r.Prime) (hp : p ∈ Q) (hd : r ∣ p+1) :
    r = 2 ∨ r = 257 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ Q := by
  have divis : r ∣ 2^(m+1)*257^e*4196191*∏ q ∈ Q, q := by
    rw [← E]
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp)) _
  rw [show (4196191:ℕ)=31*223*607 by decide] at divis
  simp only [hr.dvd_mul, hr.prime.dvd_finsetProd_iff] at divis
  rcases divis with (((h|h)|((h|h)|h))|⟨q,hq,h⟩)
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hQ q hq)).mp h) ▸ hq)))))

theorem protected_exponent {m e r p : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ q ∈ Q, (q+1) =
      2^(m+1)*257^e*4196191*∏ q ∈ Q, q)
    (hp : p ∈ Q) (hr : r.Prime) (h₂ : ¬r ∣ 2) (h₂₅₇ : ¬r ∣ 257) (hab : r ∉ Q) :
    (p+1).factorization r ≤ (4196191:ℕ).factorization r := by
  have D : p+1 ∣ 2^(m+1)*257^e*4196191*∏ q ∈ Q,q := by
    rw [← E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp) _
  have HQ : 0 < ∏ q ∈ Q,q := Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have no : ¬r ∣ ∏ q ∈ Q,q := by
    intro h
    obtain ⟨q,hq,dq⟩ := (hr.prime.dvd_finsetProd_iff id).mp h
    exact hab (((Nat.prime_dvd_prime_iff_eq hr (hQ q hq)).mp dq) ▸ hq)
  have v := (Nat.factorization_le_iff_dvd (d:=p+1) (by omega)
    (n:=2^(m+1)*257^e*4196191*∏ q ∈ Q,q) (by positivity)).2 D r
  have vn₂ : ¬ r ∣ 2^(m+1) := fun h => h₂ (hr.dvd_of_dvd_pow h)
  have vn₂₅₇ : ¬ r ∣ 257^e := fun h => h₂₅₇ (hr.dvd_of_dvd_pow h)
  simpa only [Nat.factorization_mul (by positivity : 2^(m+1)*257^e*4196191 ≠ 0) HQ.ne',
    Nat.factorization_mul (by positivity : 2^(m+1)*257^e ≠ 0) (by decide : 4196191 ≠ 0),
    Nat.factorization_mul (by positivity : 2^(m+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd vn₂,
    Nat.factorization_eq_zero_of_not_dvd vn₂₅₇,Nat.factorization_eq_zero_of_not_dvd no,
    zero_add, add_zero] using v

end Val257Core

namespace Val257Smooth

/-- Enumerate products by prime-power slots and omit products larger than the cutoff. -/
private def products (U : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,j)::ps => (products U ps).flatMap fun n =>
      ((List.range (j+1)).map fun i => p^i*n).filter (· ≤ U)

theorem mem_products {U n : ℕ} (ps : List (ℕ × ℕ))
    (hn : n ≠ 0) (hU : n ≤ U)
    (sup : ∀ r : ℕ, r.Prime → r ∣ n → ∃ j, (r,j) ∈ ps ∧ n.factorization r ≤ j) :
    n ∈ products U ps := by
  induction ps generalizing n with
  | nil =>
    have eq : n=1 := by
      by_contra h
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨j,hj,_⟩ := sup r hr hd
      simp at hj
    simp [products,eq]
  | cons u ps ih =>
    obtain ⟨p,j⟩ := u
    let v := n.factorization p
    let a := ordCompl[p] n
    have H : p^v*a=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have av : a ≠ 0 := (Nat.ordCompl_pos p hn).ne'
    have div : a ∣ n := Nat.ordCompl_dvd n p
    by_cases pv : v ≤ j
    · have ah : a ∈ products U ps := by
        apply ih av ((Nat.ordCompl_le n p).trans hU)
        intro r hr hd
        obtain ⟨t,ht,he⟩ := sup r hr (hd.trans div)
        have ne : r ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hr hn hd
        exact ⟨t,(List.mem_cons.mp ht).resolve_left (fun h => ne (congrArg Prod.fst h)),
          ((Nat.factorization_le_iff_dvd av hn).2 div r).trans he⟩
      rw [products,List.mem_flatMap]
      refine ⟨a,ah,?_⟩
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),H⟩,by simpa using hU⟩
    · have pos : 0 < v := by omega
      have pp : p.Prime := by
        by_contra nope
        exact (Nat.ne_of_gt pos) (Nat.factorization_eq_zero_of_not_prime n nope)
      have dp : p ∣ n := pp.dvd_iff_one_le_factorization hn |>.2 pos
      obtain ⟨t,ht,htv⟩ := sup p pp dp
      have tmem : (p,t) ∈ ps := (List.mem_cons.mp ht).resolve_left (fun eq => by
        have := congrArg Prod.snd eq
        change t=j at this
        exact pv (this ▸ htv))
      have rest : n ∈ products U ps := by
        apply ih hn hU
        intro r hr hd
        by_cases heq : r=p
        · subst r
          exact ⟨t,tmem,htv⟩
        obtain ⟨s,hs,hsv⟩ := sup r hr hd
        exact ⟨s,(List.mem_cons.mp hs).resolve_left (fun eq => heq (congrArg Prod.fst eq)),hsv⟩
      rw [products,List.mem_flatMap]
      refine ⟨n,rest,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨0,by simp,by simp⟩,by simpa using hU⟩⟩

end Val257Smooth

open Finset
open Val257Core Val257Smooth

namespace Val257Small

private def candidates : List ℕ :=
  [3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
   155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]

private def slots : List (ℕ × ℕ) :=
  [(2,19),(257,2),(31,1),(223,1),(607,1)] ++ candidates.map (fun q => (q,1))

private def factors : List ℕ := [5,7,11,13,17,19,29,41,53,59,107,181,419]

private def ok (n : ℕ) : Bool :=
  if n%2=0 ∧ 2222 < n-1 ∧ (n-1)%3=1 then
    candidates.contains (n-1) || factors.any (fun d => decide (1 < d ∧ d < n-1 ∧ d ∣ n-1))
  else true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem all_ok : (products 1000001 slots).all ok = true := by decide +kernel

private theorem valuation_cap {r n j : ℕ} (hr : r.Prime) (hn : n ≠ 0)
    (h : n < r^(j+1)) : n.factorization r ≤ j := by
  by_contra! bad
  have hd := (hr.pow_dvd_iff_le_factorization hn).mpr bad
  exact (Nat.not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)

theorem in_table {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (absent : ∀ r ∈ ({3,31,223,607} : Finset ℕ), r ∉ Q)
    (E : (2^m+1)*(1+257^e)*8388608*∏ q ∈ Q, (q+1) =
      2^(m+1)*257^e*4196191*∏ q ∈ Q, q)
    {p : ℕ} (hp : p ∈ Q) (bound : p ≤ 1000000) : p ∈ candidates := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have pl := lower hQ E hp
    have pr := hQ p hp
    have pc := extra_residue hQ (absent 3 (by simp)) E hp
    obtain ⟨u,hu⟩ := pr.odd_of_ne_two (by omega)
    have hs : ∀ r : ℕ, r.Prime → r ∣ p+1 → ∃ j, (r,j) ∈ slots ∧ (p+1).factorization r ≤ j := by
      intro r hr hd
      rcases donor hQ E hr hp hd with rfl | rfl | rfl | rfl | rfl | hrQ
      · exact ⟨19,by simp [slots],valuation_cap hr (by omega) (by norm_num; omega)⟩
      · exact ⟨2,by simp [slots],valuation_cap hr (by omega) (by norm_num; omega)⟩
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 31 (by simp))).trans ?_⟩
        decide +kernel
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 223 (by simp))).trans ?_⟩
        decide +kernel
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 607 (by simp))).trans ?_⟩
        decide +kernel
      · have rl := lower hQ E hrQ
        obtain ⟨v,hv⟩ := hr.odd_of_ne_two (by omega)
        have le := Nat.le_of_dvd (by omega : 0<p+1) hd
        have ne : r ≠ p := fun h => hr.not_dvd_one (by simpa only [← h,Nat.dvd_add_self_left] using hd)
        have lt : r < p := by omega
        have mem := ih r lt hrQ (by omega)
        refine ⟨1, List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩),
          valuation_cap hr (by omega) ?_⟩
        have prod := Nat.mul_le_mul rl rl
        rw [show (1+1:ℕ)=2 by decide, pow_two]
        nlinarith
    have mem := mem_products slots (n:=p+1) (U:=1000001)
      (by omega) (by omega) hs
    have step := List.all_eq_true.mp all_ok (p+1) mem
    have ev : (p+1)%2=0 := by omega
    simp only [ok,Nat.add_sub_cancel,if_pos (show (p+1)%2=0 ∧ 2222<p ∧ p%3=1 from ⟨ev,pl,pc⟩),
      Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at step
    rcases step with h | ⟨r,_,hr0,hrp,hd⟩
    · exact h
    · rcases (Nat.dvd_prime pr).mp hd with h | h <;> omega

end Val257Small

namespace Val257Chains

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- A non-source odd prime divisor with simple exponent must be supplied by a larger odd ordinary prime. -/
theorem greater_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (pq : q.Prime) (q₂ : q ≠ 2) (dq : q ∣ n)
    (ns : ¬ (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257))) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ q < r ∧ q ∣ r+1 := by
  have products : q ∣ ∏ r ∈ n.primeFactors,(1+r^n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right dq 2
  obtain ⟨r,hr,hd⟩ := (pq.prime.dvd_finsetProd_iff (fun r : ℕ => 1+r^n.factorization r)).mp products
  have rp := Nat.prime_of_mem_primeFactors hr
  by_cases hr₂ : r=2
  · subst r
    exact False.elim (ns (Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm] using hd)))
  by_cases hrz : r=257
  · subst r
    exact False.elim (ns (Or.inr hd))
  have one := (simple_of_unique_repeated hn.2.ne' hu).2 r hr hr₂ hrz
  rw [one,pow_one,Nat.add_comm] at hd
  have le := Nat.le_of_dvd (by omega : 0<r+1) hd
  have ne : q ≠ r := by
    rintro rfl
    exact pq.not_dvd_one (by simpa only [Nat.dvd_add_self_left] using hd)
  obtain ⟨u,hu'⟩ := pq.odd_of_ne_two q₂
  obtain ⟨v,hv⟩ := rp.odd_of_ne_two hr₂
  exact ⟨r,rp,Nat.dvd_of_mem_primeFactors hr,by omega,hd⟩

end Val257Chains

namespace Val257Roots

/-- An odd prime dividing (b^{2^s t}+1) is 1 modulo (2^{s+1}). -/
theorem congruence {q b s t : ℕ} (hq : q.Prime) (h₂ : q ≠ 2)
    (hd : q ∣ b^(2^s*t)+1) : 2^(s+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let u : ZMod q := (b : ZMod q)^t
  have H : u^(2^s) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (b^(2^s*t)+1) q).mpr hd
    push_cast at hz
    simpa only [u,← pow_mul, Nat.mul_comm t] using eq_neg_of_add_eq_zero_left hz
  have n2 : (2 : ZMod q) ≠ 0 := fun h => h₂
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)))
  have not_one : u^(2^s) ≠ 1 := by
    rw [H]
    intro eq
    apply n2
    linear_combination -eq
  have exact_order : orderOf u = 2^(s+1) := by
    apply orderOf_eq_prime_pow not_one
    rw [pow_succ,pow_mul,H]
    norm_num
  have nz : u ≠ 0 := by
    rintro h
    rw [h,zero_pow (by positivity)] at H
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) H.symm
  exact exact_order ▸ ZMod.orderOf_dvd_card_sub_one nz

end Val257Roots

/- A reciprocal tail bound for an injective forest of larger prime successors. -/

namespace Val257ForestTail

open Finset

/-- If each interior term uses a distinct parent of at least double its
weight, its sum is absorbed into half the total tail. -/
theorem absorb {α : Type*} [DecidableEq α]
    (L P C I : Finset α) (f : α → α) (w : α → ℚ) (t : ℚ)
    (nonneg : ∀ x, 0 ≤ w x)
    (split : ∑ x ∈ L, w x = (∑ x ∈ P, w x) + (∑ x ∈ C, w x) + ∑ x ∈ I, w x)
    (parent : ∀ x∈I, f x∈L) (inj : Set.InjOn f (↑I))
    (growth : ∀ x∈I, 2*w x ≤ w (f x)) (edge : ∀ x∈C, w x ≤ t) :
    ∑ x ∈ L, w x ≤ 2*((∑ x ∈ P, w x) + C.card*t) := by
  have sub : I.image f ⊆ L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact parent x hx
  have ii : 2*(∑ x ∈ I, w x) ≤ ∑ x ∈ L, w x := by
    calc 2*(∑ x ∈ I, w x) = ∑ x ∈ I, 2*w x := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ I, w (f x) := sum_le_sum growth
      _ = ∑ x ∈ I.image f, w x := (sum_image inj).symm
      _ ≤ ∑ x ∈ L, w x := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)
  have cc : ∑ x ∈ C, w x ≤ C.card*t := by
    calc _ ≤ ∑ _x ∈ C, t := sum_le_sum edge
      _ = _ := by simp
  linarith

/-- A prime divisor r of p+1 distinct from 2 must satisfy p ≥ 2r−1
if p is odd. The natural reciprocal weight is 1/(p−1). -/
theorem doubles {p r : ℕ} (hr : 1 < r) (lt : r < p) (d : r ∣ p+1) :
    2 * ((p:ℚ)-1)⁻¹ ≤ ((r:ℚ)-1)⁻¹ := by
  obtain ⟨k,hk⟩ := d
  have k2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all <;> omega
  have rg : 2*r ≤ p+1 := hk ▸ (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left r k2)
  have ord : (2:ℚ)*r ≤ p+1 := by exact_mod_cast rg
  have hpq : (1:ℚ) < p := by exact_mod_cast hr.trans lt
  have hrq : (1:ℚ) < r := by exact_mod_cast hr
  have h₁ : 0 < (p:ℚ)-1 := by linarith
  have h₂ : 0 < (r:ℚ)-1 := by linarith
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ h₁ h₂).mpr
  linarith

/-- A finite set of powers has weight at most the whole geometric series. -/
theorem geometric (S : Finset ℕ) (z : ℚ) (hz : 0≤z) (hlt : z<1) :
    ∑ j ∈ S, z^j ≤ 1/(1-z) := by
  have finite : ∀ n : ℕ, (∑ j ∈ range n, z^j)*(1-z)=1-z^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [sum_range_succ,pow_succ,add_mul,ih]
        ring
  have sub : S ⊆ range (S.sup id+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have h := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pow_nonneg hz i)
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hlt.le)).trans
    ((finite (S.sup id+1)).le.trans (sub_le_self _ (pow_nonneg hz _)))

theorem dyadic_term (j t : ℕ) (ht : 2<t) :
    1/((2:ℚ)^j*t-2) ≤ (1/2:ℚ)^j/(t-2) := by
  have hp : (1:ℚ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have tt : (2:ℚ)<t := by exact_mod_cast ht
  have pos : 0 < (2:ℚ)^j * ((t:ℚ)-2) := mul_pos (by positivity) (by linarith)
  have le : (2:ℚ)^j*((t:ℚ)-2) ≤ 2^j*t-2 := by nlinarith
  have h := one_div_le_one_div_of_le pos le
  simpa only [div_pow,one_pow,div_div] using h

theorem dyadic_sum (S : Finset ℕ) (t : ℕ) (ht : 2<t) :
    ∑ j ∈ S, 1/((2:ℚ)^j*t-2) ≤ 2/(t-2) := by
  have h := geometric S (1/2) (by norm_num) (by norm_num)
  norm_num at h
  have tt : (2:ℚ)<t := by exact_mod_cast ht
  calc
    _ ≤ ∑ j ∈ S, (1/2:ℚ)^j/(t-2) := sum_le_sum fun j _ => dyadic_term j t ht
    _ = (∑ j ∈ S,(1/2:ℚ)^j)/(t-2) := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right h (by linarith)

end Val257ForestTail

/- A rational upper bound for the product over unknown ordinary components. -/

namespace Val257ForestProduct
open Finset

theorem shifted_prod {α : Type*} (s : Finset α) (g : α → ℚ) (nz : ∀ x∈s, 0≤g x) :
    (1-∑ x∈s, g x)*(∏ x∈s, (1+g x)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hₐ := nz a (mem_insert_self a s)
    have rest : ∀ x∈s, 0≤g x := fun x hx => nz x (mem_insert_of_mem hx)
    have pos := sum_nonneg rest
    have positive : 0≤∏ x∈s, (1+g x) := prod_nonneg (fun x hx => by linarith [rest x hx])
    rw [sum_insert ha,prod_insert ha]
    calc
      _ = ((1-(g a+∑ x∈s,g x))*(1+g a))*(∏ x∈s,(1+g x)) := by ring
      _ ≤ (1-∑ x∈s,g x)*(∏ x∈s,(1+g x)) := by
        apply mul_le_mul_of_nonneg_right _ positive
        nlinarith [mul_nonneg hₐ pos, sq_nonneg (g a)]
      _ ≤ _ := ih rest

theorem bounded_prod {α : Type*} (s : Finset α) (g : α → ℚ) (nz : ∀ x∈s, 0≤g x)
    {B : ℚ} (small : B<1) (hs : ∑ x∈s, g x ≤ B) : ∏ x∈s,(1+g x) ≤ 1/(1-B) := by
  have positive : 0≤∏ x∈s,(1+g x) := prod_nonneg (fun x hx => by linarith [nz x hx])
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hs _) positive).trans (shifted_prod s g nz)

end Val257ForestProduct

/- Uniform reciprocal mass of large ordinary primes for which p+1 has no prime factors other than 2 and 257. -/

namespace Val257MillionPure
open Finset

/-- Small nonpure vertices and boundary crossings each consume a distinct small prime.
The boundary has at most one crossing per small pure vertex or initial seed. -/
theorem crossing_count {α : Type*} [DecidableEq α] (S P B C : Finset α)
    (f : α → α) (sub : P ⊆ S) (disj : Disjoint (S\P) C)
    (maps : Set.MapsTo f (↑((S\P)∪C)) (↑(S∪B))) (inj : Set.InjOn f (↑((S\P)∪C))) :
    C.card ≤ P.card+B.card := by
  have h := Finset.card_le_card_of_injOn f maps inj
  rw [card_union_of_disjoint disj] at h
  have rem := card_sdiff_add_card_eq_card sub
  have cap := card_union_le S B
  omega

/-- A component supported at 2 and 257 has the precise two-power form used in the dyadic sums. -/
theorem pure_shape {x : ℕ} (nz : x ≠ 0) (even : 2 ∣ x)
    (support : ∀ r : ℕ, r.Prime → r ∣ x → r = 2 ∨ r = 257) :
    ∃ i j : ℕ, 1 ≤ i ∧ x = 2^i*257^j := by
  let v := ordCompl[2] x
  have vn : v ≠ 0 := (Nat.ordCompl_pos 2 nz).ne'
  have w : ordCompl[257] v = 1 := by
    by_contra h
    obtain ⟨r,pr,hd⟩ := Nat.exists_prime_and_dvd h
    have dv := hd.trans (Nat.ordCompl_dvd v 257)
    rcases support r pr (dv.trans (Nat.ordCompl_dvd x 2)) with rfl|rfl
    · exact (Nat.not_dvd_ordCompl Nat.prime_two nz) dv
    · exact (Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 257) vn) hd
  have ev := Nat.ordProj_mul_ordCompl_eq_self v 257
  rw [w,mul_one] at ev
  have full := Nat.ordProj_mul_ordCompl_eq_self x 2
  refine ⟨x.factorization 2,v.factorization 257,Nat.prime_two.factorization_pos_of_dvd nz even,?_⟩
  calc x = 2^x.factorization 2*v := full.symm
       _ = _ := congrArg (fun y : ℕ => 2^x.factorization 2*y) ev.symm

private theorem translate {S : Finset ℕ} {K : ℕ} (lo : ∀ i ∈ S, K ≤ i) :
    Set.InjOn (fun i : ℕ => i-K) (↑S) := by
  intro i hi j hj h
  change i-K=j-K at h
  have a := lo i hi
  have b := lo j hj
  omega

private theorem fiber (S : Finset ℕ) (K j : ℕ) (lo : ∀ i ∈ S,K ≤ i) (gt : 2 < 2^K*257^j) :
    ∑ i ∈ S,1/((2:ℚ)^i*257^j-2) ≤ 2/((2:ℚ)^K*257^j-2) := by
  let t : ℕ := 2^K*257^j
  have eq {i : ℕ} (h : i ∈ S) : (2:ℚ)^i*257^j = 2^(i-K)*(t:ℚ) := by
    dsimp [t]
    push_cast
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (lo i h)]
  calc
    _ = ∑ i ∈ S,1/((2:ℚ)^(i-K)*(t:ℚ)-2) := sum_congr rfl fun i hi => by rw [eq hi]
    _ = ∑ s ∈ S.image (fun i : ℕ => i-K),1/((2:ℚ)^s*(t:ℚ)-2) := (sum_image (f:=fun s : ℕ => 1/((2:ℚ)^s*(t:ℚ)-2)) (translate lo)).symm
    _ ≤ 2/((t:ℚ)-2) := Val257ForestTail.dyadic_sum _ t gt
    _ = _ := by simp [t]

private theorem shifted (S : Finset ℕ) (K : ℕ) (lo : ∀ i ∈ S,K ≤ i) (b : ℚ) (hb : 0 ≤ b) (h1 : b < 1) :
    ∑ j ∈ S,b^j ≤ b^K/(1-b) := by
  have eq {i : ℕ} (h : i ∈ S) : b^i = b^(i-K)*b^K := by rw [←pow_add,Nat.sub_add_cancel (lo i h)]
  calc
    _ = ∑ i ∈ S, b^(i-K)*b^K := sum_congr rfl fun i hi => eq hi
    _ = (∑ i ∈ S,b^(i-K))*b^K := by rw [sum_mul]
    _ = (∑ j ∈ S.image (fun i : ℕ => i-K), b^j)*b^K := by rw [sum_image (translate lo)]
    _ ≤ (1/(1-b))*b^K := mul_le_mul_of_nonneg_right (Val257ForestTail.geometric _ b hb h1) (pow_nonneg hb _)
    _ = _ := by ring

/-- The only possible 2,257-smooth successors strictly between one and two million have composite predecessors. -/
theorem gap {i j : ℕ} (start : 1000002 ≤ 2^i*257^j) (pr : (2^i*257^j-1).Prime) :
    2000002 ≤ 2^i*257^j := by
  by_contra! small
  have il : i < 21 := by
    by_contra! hi
    have h : 2^21 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
    have l := Nat.le_mul_of_pos_right (2^i) (pow_pos (by decide : 0 < (257:ℕ)) j)
    norm_num1 at h
    omega
  have jl : j < 3 := by
    by_contra! hj
    have h : 257^3 ≤ 257^j := Nat.pow_le_pow_right (by decide) hj
    have l := Nat.le_mul_of_pos_left (257^j) (pow_pos (by decide : 0 < (2:ℕ)) i)
    norm_num1 at h
    omega
  have samples : (List.range 3).all (fun j => (List.range 21).all (fun i =>
      if 1000002 ≤ 2^i*257^j ∧ 2^i*257^j < 2000002 then
        ([3,29]:List ℕ).any (fun r => decide (1 < r ∧ r < 2^i*257^j-1 ∧ r ∣ 2^i*257^j-1))
      else true)) = true := by decide +kernel
  have row := List.all_eq_true.mp (List.all_eq_true.mp samples j (List.mem_range.mpr jl)) i (List.mem_range.mpr il)
  have inRange : 1000002 ≤ 2^i*257^j ∧ 2^i*257^j < 2000002 := ⟨start,small⟩
  simp only [if_pos inRange,List.any_eq_true,decide_eq_true_eq] at row
  obtain ⟨r,_,one,strict,div⟩ := row
  rcases (Nat.dvd_prime pr).mp div with h|h <;> omega

theorem bound (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (pos : ∀ j ∈ J, ∀ i ∈ S j, 1 ≤ i) (above : ∀ j ∈ J, ∀ i ∈ S j, 2000002 ≤ 2^i*257^j) :
    2* (∑ j ∈ J, ∑ i ∈ S j, 1/((2:ℚ)^i*257^j-2)) ≤ 7/1000000 := by
  let L := J.filter (fun j => j < 3)
  have sub : L ⊆ J := filter_subset _ _
  have low {j : ℕ} (hj : j ∈ L) : 2*(∑ i ∈ S j,1/((2:ℚ)^i*257^j-2)) ≤ 2/1000000 := by
    by_cases ne : (S j).Nonempty
    · let k := (S j).min' ne
      have g := above j (sub hj) k (min'_mem _ _)
      have castg : (2000002:ℚ) ≤ (2:ℚ)^k*257^j := by exact_mod_cast g
      have B := fiber (S j) k j (fun i hi => min'_le _ _ hi) (by omega)
      have B' : 2/((2:ℚ)^k*257^j-2) ≤ 2/2000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      norm_num
  have high {j : ℕ} (hj : j ∈ J\L) : 2*(∑ i ∈ S j,1/((2:ℚ)^i*257^j-2)) ≤ 3/(257:ℚ)^j := by
    obtain ⟨hJ,hL⟩ := mem_sdiff.mp hj
    have five : 3 ≤ j := by by_contra! h; exact hL (mem_filter.mpr ⟨hJ,h⟩)
    have rem : (3:ℚ) ≤ 257^j := by
      calc _ ≤ (257:ℚ)^3 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) five
    have remN : 3 ≤ 257^j := by exact_mod_cast rem
    have B := fiber (S j) 1 j (pos j hJ) (by simp only [pow_one]; omega)
    simp only [pow_one] at B
    have more : 2/((2:ℚ)*257^j-2) ≤ (3/2)/(257:ℚ)^j := by
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      linarith
    calc _ ≤ 2*((3/2)/(257:ℚ)^j) := mul_le_mul_of_nonneg_left (B.trans more) (by norm_num)
         _ = _ := by ring
  have lc : L.card ≤ 3 := by
    have s : L ⊆ range 3 := fun i h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card s
  have lowS : ∑ j ∈ L, 2*(∑ i ∈ S j,1/((2:ℚ)^i*257^j-2)) ≤ 6/1000000 := by
    calc _ ≤ ∑ _j ∈ L,(2/1000000:ℚ) := sum_le_sum fun _ h => low h
         _ = L.card*(2/1000000:ℚ) := by simp
         _ ≤ _ := by
           have c : (L.card:ℚ) ≤ 3 := by exact_mod_cast lc
           linarith
  have jlarge : ∀ j ∈ J\L, 3 ≤ j := by
    intro j hj
    obtain ⟨mem,no⟩ := mem_sdiff.mp hj
    by_contra! l
    exact no (mem_filter.mpr ⟨mem,l⟩)
  have hG := shifted (J\L) 3 jlarge (1/257) (by norm_num) (by norm_num)
  have highS : ∑ j ∈ J\L,2*(∑ i ∈ S j,1/((2:ℚ)^i*257^j-2)) ≤ 4/(257:ℚ)^3 := by
    calc _ ≤ ∑ j ∈ J\L, 3/(257:ℚ)^j := sum_le_sum fun _ h => high h
         _ = 3*(∑ j ∈ J\L, (1/257:ℚ)^j) := by
           rw [mul_sum]
           apply sum_congr rfl
           intro j _
           simp [div_pow,div_eq_mul_inv]
         _ ≤ 3*((1/257:ℚ)^3/(1-1/257)) := mul_le_mul_of_nonneg_left hG (by norm_num)
         _ ≤ _ := by norm_num
  rw [mul_sum,← sum_sdiff (f:=fun j => 2*(∑ i ∈ S j,1/((2:ℚ)^i*257^j-2))) sub]
  linarith

end Val257MillionPure

/- Passage from the actual finite set of large pure primes to its dyadic rows. -/

namespace Val257MillionShapes
open Finset

private def w (q : ℕ) : ℚ := 1/((q-1:ℕ):ℚ)

/-- A finite set of integers with p+1 = 2^i 257^j contributes at most 7/U to the doubled tail. -/
theorem pure_bound (P : Finset ℕ) (prime : ∀ q ∈ P,q.Prime) (high : ∀ q ∈ P,1000000 < q)
    (shape : ∀ q ∈ P, ∃ i j : ℕ, 1 ≤ i ∧ q+1 = 2^i*257^j) :
    2*(∑ q ∈ P,w q) ≤ 7/1000000 := by
  classical
  have shapes : ∀ q : ℕ, ∃ i j : ℕ, q ∈ P → 1 ≤ i ∧ q+1 = 2^i*257^j := by
    intro q
    by_cases h : q ∈ P
    · obtain ⟨a,b,lo,eq⟩ := shape q h
      exact ⟨a,b,fun _ => ⟨lo,eq⟩⟩
    · exact ⟨0,0,fun yes => (h yes).elim⟩
  choose i j spec using shapes
  let J := P.image j
  let K := fun k => P.filter (fun q => j q = k)
  let I := fun k => (K k).image i
  have fromI {k t : ℕ} (h : t ∈ I k) : ∃ q ∈ P, j q = k ∧ i q = t := by
    obtain ⟨q,m,eq⟩ := mem_image.mp h
    obtain ⟨qp,jk⟩ := mem_filter.mp m
    exact ⟨q,qp,jk,eq⟩
  have li : ∀ k ∈ J, ∀ t ∈ I k, 1 ≤ t := by
    rintro k _ t ht
    obtain ⟨q,hq,_,rfl⟩ := fromI ht
    exact (spec q hq).1
  have sz : ∀ k ∈ J, ∀ t ∈ I k, 2000002 ≤ 2^t*257^k := by
    rintro k _ t ht
    obtain ⟨q,hq,rfl,rfl⟩ := fromI ht
    apply Val257MillionPure.gap
    · rw [←(spec q hq).2]
      have lo := high q hq
      omega
    · rw [←(spec q hq).2,Nat.add_sub_cancel]
      exact prime q hq
  have val {q : ℕ} (hq : q ∈ P) : w q = 1/((2:ℚ)^(i q)*257^(j q)-2) := by
    have lo := high q hq
    have casted := congrArg (fun t : ℕ => (t:ℚ)) (spec q hq).2
    push_cast at casted
    change 1/((q-1:ℕ):ℚ) = _
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,show (q:ℚ)-1 = 2^(i q)*257^(j q)-2 by linarith]
  have eq (k : ℕ) : (∑ q ∈ K k,w q) = (∑ t ∈ I k,1/((2:ℚ)^t*257^k-2)) := by
    have inj : Set.InjOn i (↑(K k)) := by
      intro q mq r mr he
      obtain ⟨qp,jq⟩ := mem_filter.mp mq
      obtain ⟨rp,jr⟩ := mem_filter.mp mr
      have e₁ := (spec q qp).2
      have e₂ := (spec r rp).2
      rw [he,jq] at e₁
      rw [jr] at e₂
      omega
    rw [show I k = (K k).image i by rfl,sum_image inj]
    apply sum_congr rfl
    intro q hq
    obtain ⟨qp,jq⟩ := mem_filter.mp hq
    simpa only [jq] using val qp
  have grouped : (∑ k ∈ J,∑ q ∈ K k,w q) = ∑ q ∈ P,w q := sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem j hq) w
  rw [←grouped]
  calc _ = 2*(∑ k ∈ J,∑ t ∈ I k,1/((2:ℚ)^t*257^k-2)) := congrArg (2*·) (sum_congr rfl (fun k _ => eq k))
       _ ≤ _ := Val257MillionPure.bound J I li sz

end Val257MillionShapes

/- Uniform tail estimate for the actual ordinary-prime successor graph. -/

namespace Val257MillionGraph
open Finset Val257MillionShapes

private abbrev U : ℕ := 1000000
private def seeds : Finset ℕ := {31,223,607}
private def children (q : ℕ) : Finset ℕ := (q+1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 257)
private def parent (q : ℕ) := if h : (children q).Nonempty then (children q).min' h else 0

private theorem chosen {q : ℕ} (h : (children q).Nonempty) : parent q ∈ children q := by
  rw [parent,dif_pos h]
  exact min'_mem _ _

private theorem smaller {q r : ℕ} (hp : q.Prime) (q2 : q ≠ 2) (h : r ∈ children q) : 1 < r ∧ r < q ∧ r ∣ q+1 := by
  obtain ⟨pf,r2,_⟩ := mem_filter.mp h
  have rp := Nat.prime_of_mem_primeFactors pf
  have dv := Nat.dvd_of_mem_primeFactors pf
  have le := Nat.le_of_dvd (by omega : 0 < q+1) dv
  have ne : r ≠ q := fun eq => rp.not_dvd_one (by simpa only [←eq,Nat.dvd_add_self_left] using dv)
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two q2
  obtain ⟨b,hb⟩ := rp.odd_of_ne_two r2
  exact ⟨rp.one_lt,by omega,dv⟩

/-- No information about the sizes of divisors of the two power sums is required for the tail estimate. -/
theorem tail (Q : Finset ℕ) (pr : ∀ q ∈ Q,q.Prime) (lo : ∀ q ∈ Q,2222 < q)
    (closed : ∀ q ∈ Q, ∀ r ∈ children q, r ∈ seeds ∨ r ∈ Q)
    (unique : ∀ q ∈ Q, ∀ t ∈ Q, ∀ r ∈ children q, r ∈ children t → q = t)
    (pureCount : ((Q.filter (fun q => q ≤ U)).filter (fun q => ¬(children q).Nonempty)).card ≤ 6) :
    ∑ q ∈ Q.filter (fun q => U < q), (1/(q:ℚ)) ≤ 25/1000000 := by
  classical
  let S := Q.filter (fun q => q ≤ U)
  let L := Q.filter (fun q => U < q)
  let SP := S.filter (fun q => ¬(children q).Nonempty)
  let P := L.filter (fun q => ¬(children q).Nonempty)
  let R := L\P
  let C := R.filter (fun q => parent q ≤ U)
  let I := R\C
  have Ssub : S ⊆ Q := filter_subset _ _
  have Lsub : L ⊆ Q := filter_subset _ _
  have Psub : P ⊆ L := filter_subset _ _
  have Csub : C ⊆ R := filter_subset _ _
  have big {q : ℕ} (m : q ∈ L) : U < q := (mem_filter.mp m).2
  have rn {q : ℕ} (m : q ∈ R) : (children q).Nonempty := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp m
    by_contra h
    exact no (mem_filter.mpr ⟨yes,h⟩)
  have sn {q : ℕ} (m : q ∈ S\SP) : (children q).Nonempty := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp m
    by_contra h
    exact no (mem_filter.mpr ⟨yes,h⟩)
  have rr {q : ℕ} (m : q ∈ R) : q ∈ Q := Lsub (mem_sdiff.mp m).1
  have xy {q : ℕ} (m : q ∈ Q) (h : (children q).Nonempty) := smaller (pr q m) (by have := lo q m; omega : q ≠ 2) (chosen h)
  have domain {q : ℕ} (m : q ∈ (S\SP)∪C) : q ∈ Q ∧ (children q).Nonempty ∧ parent q ≤ U := by
    rcases mem_union.mp m with h|h
    · have s := (mem_sdiff.mp h).1
      have qQ := Ssub s
      exact ⟨qQ,sn h,(xy qQ (sn h)).2.1.le.trans (mem_filter.mp s).2⟩
    · have r := Csub h
      exact ⟨rr r,rn r,(mem_filter.mp h).2⟩
  have maps : Set.MapsTo parent (↑((S\SP)∪C)) (↑(S∪seeds)) := by
    intro q hq
    obtain ⟨qQ,non,sm⟩ := domain hq
    rcases closed q qQ _ (chosen non) with seed|inside
    · exact mem_union_right _ seed
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,sm⟩)
  have inject : Set.InjOn parent (↑((S\SP)∪C)) := by
    intro q m r n eq
    obtain ⟨qm,qn,_⟩ := domain m
    obtain ⟨rm,rn,_⟩ := domain n
    exact unique q qm r rm _ (chosen qn) (eq ▸ chosen rn)
  have dc : Disjoint (S\SP) C := by
    refine Finset.disjoint_left.mpr ?_
    intro q small large
    have le : q ≤ U := (mem_filter.mp (mem_sdiff.mp small).1).2
    have gt := big (mem_sdiff.mp (Csub large)).1
    omega
  have cc := Val257MillionPure.crossing_count S SP seeds C parent (filter_subset _ _) dc maps inject
  have pc : SP.card ≤ 6 := pureCount
  have sc : seeds.card = 3 := by decide
  have num : C.card ≤ 9 := by omega
  have uniform : 2*(∑ q ∈ P,w q) ≤ 7/1000000 := by
    apply pure_bound P (fun q hq => pr q (Lsub (Psub hq))) (fun q hq => big (Psub hq))
    intro q hq
    obtain ⟨ql,none⟩ := mem_filter.mp hq
    have qQ := Lsub ql
    obtain ⟨k,h⟩ := (pr q qQ).odd_of_ne_two (by have := lo q qQ; omega)
    refine Val257MillionPure.pure_shape (by omega : q+1 ≠ 0) (by use k+1; omega) ?_
    intro r rp div
    by_contra! bad
    exact none ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,div,by omega⟩,bad⟩⟩
  have partition : (∑ q ∈ L,w q) = (∑ q ∈ P,w q)+(∑ q ∈ C,w q)+∑ q ∈ I,w q := by
    have a := sum_sdiff (f:=w) Psub
    have b := sum_sdiff (f:=w) Csub
    change (∑ q ∈ R,w q)+(∑ q ∈ P,w q) = _ at a
    change (∑ q ∈ I,w q)+(∑ q ∈ C,w q) = _ at b
    linarith
  have interior {q : ℕ} (h : q ∈ I) : parent q ∈ L := by
    obtain ⟨rq,nc⟩ := mem_sdiff.mp h
    have gt : U < parent q := by by_contra! le; exact nc (mem_filter.mpr ⟨rq,le⟩)
    rcases closed q (rr rq) _ (chosen (rn rq)) with s|inside
    · simp only [seeds,mem_insert,mem_singleton] at s
      rcases s with he|he|he <;> rw [he] at gt <;> norm_num [U] at gt
    · exact mem_filter.mpr ⟨inside,gt⟩
  have injI : Set.InjOn parent (↑I) := by
    intro q a r b eq
    have qa := (mem_sdiff.mp a).1
    have rb := (mem_sdiff.mp b).1
    exact unique q (rr qa) r (rr rb) _ (chosen (rn qa)) (eq ▸ chosen (rn rb))
  have growth : ∀ q ∈ I,2*w q ≤ w (parent q) := by
    intro q h
    have rq := (mem_sdiff.mp h).1
    obtain ⟨one,lt,d⟩ := xy (rr rq) (rn rq)
    have gl := Val257ForestTail.doubles one lt d
    simpa only [w,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_sub (by omega : 1 ≤ parent q),Nat.cast_one,one_div] using gl
  have edge : ∀ q ∈ C,w q ≤ 1/1000000 := by
    intro q h
    have gt := big (mem_sdiff.mp (Csub h)).1
    have le : U ≤ q-1 := by omega
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le)
  have full := Val257ForestTail.absorb L P C I parent w (1/1000000)
    (fun q => by dsimp [w]; positivity) partition (fun q h => interior h) injI growth edge
  have nc : (C.card:ℚ) ≤ 9 := by exact_mod_cast num
  have le : (∑ q ∈ L,1/(q:ℚ)) ≤ ∑ q ∈ L,w q := by
    apply sum_le_sum
    intro q hq
    have gt := big hq
    have one : 0 < q-1 := by unfold U at gt; omega
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr one) (by exact_mod_cast Nat.sub_le q 1)
  change (∑ q ∈ L,1/(q:ℚ)) ≤ _
  linarith

end Val257MillionGraph

/- A finite rational abundance certificate for ordered successor tables. -/

namespace Val257MillionRows
open Finset

private abbrev Row := ℕ × List ℕ
private def seeds : List ℕ := [31,223,607]

/-- The finite set follows the required ordinary divisors of each successor, and an ordinary divisor may be spent only once. -/
private structure Rules (rows : List Row) (A : Finset ℕ) : Prop where
  listed : ∀ q ∈ A, ∃ ds, (q,ds) ∈ rows
  closed {q d : ℕ} {ds : List ℕ} : (q,ds) ∈ rows → q ∈ A → d ∈ ds → d ∈ seeds ∨ d ∈ A
  unique {q r d : ℕ} {ds es : List ℕ} : (q,ds) ∈ rows → (r,es) ∈ rows → q ∈ A → r ∈ A → d ∈ ds → d ∈ es → q = r

/-- The exact ordinary abundance of a finite set. -/
private def mass (A : Finset ℕ) : ℚ := ∏ q ∈ A,(1+1/(q:ℚ))
private def lower : ℚ := 20980430476125/20971522097152
private def target : ℚ := 4196191/4194304

private def useOK (rows : List Row) (incl : List ℕ) (b : ℕ×ℕ) : Bool :=
  decide (b.2 ∈ incl) && rows.any (fun r => decide (r.1 = b.2 ∧ b.1 ∈ r.2))

private def explained (good off : List ℕ) (spent : List (ℕ×ℕ)) (r : Row) : Bool :=
  decide (r.1 ∈ good ∨ r.1 ∈ off) || r.2.any (fun d =>
    decide (d < r.1 ∧ d ∉ seeds ∧ d ∉ good) || spent.any (fun b => decide (b.1 = d ∧ b.2 ≠ r.1)))

private theorem monotone {S T : Finset ℕ} (sub : S ⊆ T) : mass S ≤ mass T :=
  Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))

private theorem cover {rows : List Row} {A : Finset ℕ} (rules : Rules rows A)
    (incl good off : List ℕ) (spent : List (ℕ×ℕ))
    (hin : ∀ x ∈ incl,x ∈ A) (hout : ∀ x ∈ off,x ∉ A)
    (uses : spent.all (useOK rows incl) = true) (why : rows.all (explained good off spent) = true) :
    A ⊆ good.toFinset := by
  have complete : ∀ q, q ∈ A → q ∈ good := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro inA
      obtain ⟨ds,row⟩ := rules.listed q inA
      have step := List.all_eq_true.mp why _ row
      simp only [explained,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at step
      rcases step with (yes|no) | ⟨d,hd,missing|used⟩
      · exact yes
      · exact (hout q no inA).elim
      · rcases rules.closed row inA hd with root|member
        · exact (missing.2.1 root).elim
        · exact (missing.2.2 (ih d missing.1 member)).elim
      · obtain ⟨⟨k,j⟩,mem,pk,ne⟩ := used
        obtain rfl := pk
        have data := List.all_eq_true.mp uses _ mem
        simp only [useOK,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at data
        obtain ⟨isIn,⟨⟨s,es⟩,rs,eq,member⟩⟩ := data
        obtain rfl := eq
        exact (ne (rules.unique rs row (hin _ isIn) inA member hd)).elim
  exact fun q hq => List.mem_toFinset.mpr (complete q hq)

theorem above {A : Finset ℕ} (incl : List ℕ) (inside : ∀ q ∈ incl,q ∈ A)
    (numeric : target < mass incl.toFinset) : target < mass A :=
  numeric.trans_le (monotone fun q hq => inside q (List.mem_toFinset.mp hq))

theorem below {rows : List Row} {A : Finset ℕ} (rules : Rules rows A)
    (incl good off : List ℕ) (spent : List (ℕ×ℕ))
    (hin : ∀ x ∈ incl,x ∈ A) (hout : ∀ x ∈ off,x ∉ A)
    (uses : spent.all (useOK rows incl) = true) (why : rows.all (explained good off spent) = true)
    (numeric : mass good.toFinset < lower) : mass A < lower :=
  (monotone (cover rules incl good off spent hin hout uses why)).trans_lt numeric

end Val257MillionRows

namespace Val257MillionFinite
open Val257MillionRows

private def rows : List Row := [(3967,[31]),(4111,[]),(7933,[3967]),(8191,[]),(8221,[4111]),(16381,[8191]),(16447,[]),(19423,[607]),(32887,[4111]),(37633,[31,607]),(63463,[7933]),(63487,[31]),(126943,[3967]),(131071,[]),(155383,[19423]),(253951,[31]),(262111,[8191]),(263071,[8221]),(263167,[]),(507901,[253951]),(524221,[262111]),(524287,[]),(528391,[]),(602143,[31,607])]

private def divisors : List ℕ := [31,607,3967,4111,7933,8191,8221,19423,253951,262111]
private theorem divisor_prime {d : ℕ} (h : d ∈ divisors) : d.Prime := by
  simp only [divisors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem values : rows.all (fun x => x.2.all (fun d => decide
    (d ∈ divisors ∧ d ≠ 2 ∧ d ≠ 257 ∧ d < x.1 ∧ d ∣ x.1+1))) = true := by decide +kernel

theorem ordinary {q d : ℕ} {ds : List ℕ} (row : (q,ds) ∈ rows) (mem : d ∈ ds) :
    d.Prime ∧ d ≠ 2 ∧ d ≠ 257 ∧ d < q ∧ d ∣ q+1 := by
  have info := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp values _ row) d mem)
  exact ⟨divisor_prime info.1,info.2⟩

private def pure : Finset ℕ := {4111,16447,131071,263167,524287,528391}

private theorem empty_rows : rows.all (fun row => decide (row.2 = [] → row.1 = 8191 ∨ row.1 ∈ pure)) = true := by decide +kernel

theorem empty {q : ℕ} (r : (q,[]) ∈ rows) (h : q ≠ 8191) : q ∈ pure :=
  (of_decide_eq_true (List.all_eq_true.mp empty_rows _ r) rfl).resolve_left h

theorem count_pure : pure.card = 6 := by decide +kernel

private def s1 : List ℕ := [4111]
private def g1 : List ℕ := [4111,19423,32887,37633,63487,131071,155383,253951,263167,507901,524287,528391,602143]
private def o1 : List ℕ := [3967,8191,8221,16447]
private def u1 : List (ℕ×ℕ) := []
private theorem yes1 : u1.all (useOK rows s1) = true := by decide +kernel
private theorem why1 : rows.all (explained g1 o1 u1) = true := by decide +kernel
private theorem val1 : mass g1.toFinset < Val257MillionRows.lower := by decide +kernel

private def s2 : List ℕ := [4111,16447]
private def g2 : List ℕ := [4111,16447,32887,37633,63487,131071,253951,263167,507901,524287,528391,602143]
private def o2 : List ℕ := [3967,8191,8221,19423]
private def u2 : List (ℕ×ℕ) := []
private theorem yes2 : u2.all (useOK rows s2) = true := by decide +kernel
private theorem why2 : rows.all (explained g2 o2 u2) = true := by decide +kernel
private theorem val2 : mass g2.toFinset < Val257MillionRows.lower := by decide +kernel

private def s3 : List ℕ := [4111,16447,19423]
private def g3 : List ℕ := [4111,16447,19423,63487,131071,155383,253951,263167,507901,524287,528391]
private def o3 : List ℕ := [3967,8191,8221,32887]
private def u3 : List (ℕ×ℕ) := [(607,19423)]
private theorem yes3 : u3.all (useOK rows s3) = true := by decide +kernel
private theorem why3 : rows.all (explained g3 o3 u3) = true := by decide +kernel
private theorem val3 : mass g3.toFinset < Val257MillionRows.lower := by decide +kernel

private def s4 : List ℕ := [4111,16447,19423,32887]
private def g4 : List ℕ := [4111,16447,19423,32887,131071,155383,253951,263167,507901,524287,528391]
private def o4 : List ℕ := [3967,8191,8221,63487]
private def u4 : List (ℕ×ℕ) := [(607,19423),(4111,32887)]
private theorem yes4 : u4.all (useOK rows s4) = true := by decide +kernel
private theorem why4 : rows.all (explained g4 o4 u4) = true := by decide +kernel
private theorem val4 : mass g4.toFinset < Val257MillionRows.lower := by decide +kernel

private def s5 : List ℕ := [4111,16447,19423,32887,63487]
private def g5 : List ℕ := [4111,16447,19423,32887,63487,131071,155383,263167,524287,528391]
private def o5 : List ℕ := [3967,8191,8221]
private def u5 : List (ℕ×ℕ) := [(31,63487),(607,19423),(4111,32887)]
private theorem yes5 : u5.all (useOK rows s5) = true := by decide +kernel
private theorem why5 : rows.all (explained g5 o5 u5) = true := by decide +kernel
private theorem val5 : mass g5.toFinset < Val257MillionRows.lower := by decide +kernel

/-- The abundances of every allowable small support in the 4111 branch are too low if both 8191 and 8221 are absent. -/
theorem exclusion {A : Finset ℕ} (rules : Rules rows A) (a : 4111 ∈ A)
    (b : 3967 ∉ A) (c : 8191 ∉ A) (d : 8221 ∉ A) : mass A < Val257MillionRows.lower := by
  classical
  by_cases h16447 : 16447 ∈ A
  ·
    by_cases h19423 : 19423 ∈ A
    ·
      by_cases h32887 : 32887 ∈ A
      ·
        by_cases h63487 : 63487 ∈ A
        ·
          apply below rules s5 g5 o5 u5 ?_ ?_ yes5 why5 val5
          · intro q hq
            simp only [s5,List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
          · intro q hq
            simp only [o5,List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
        ·
          apply below rules s4 g4 o4 u4 ?_ ?_ yes4 why4 val4
          · intro q hq
            simp only [s4,List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> assumption
          · intro q hq
            simp only [o4,List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> assumption
      ·
        apply below rules s3 g3 o3 u3 ?_ ?_ yes3 why3 val3
        · intro q hq
          simp only [s3,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        · intro q hq
          simp only [o3,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> assumption
    ·
      apply below rules s2 g2 o2 u2 ?_ ?_ yes2 why2 val2
      · intro q hq
        simp only [s2,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl <;> assumption
      · intro q hq
        simp only [o2,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
  ·
    apply below rules s1 g1 o1 u1 ?_ ?_ yes1 why1 val1
    · intro q hq
      simp only [s1,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;> assumption
    · intro q hq
      simp only [o1,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption

end Val257MillionFinite

/- Exact rational form of the 607-present stripped abundance, with the contribution of the two repeatedly occurring primes bounded separately. -/

namespace Val257MillionAbundance
open Finset

/-- The product of ordinary abundances, including the two exceptional power corrections, is a fixed rational number. -/
theorem ratio {m e : ℕ} {Q : Finset ℕ} (nz : ∀ p ∈ Q, 0 < p)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q,(p+1) = 
      2^(m+1)*257^e*4196191*∏ p ∈ Q,p) :
    (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ Q, (1+1/(p:ℚ))) = 4196191/4194304 := by
  have P : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (nz p hp)
  have cn : ((2:ℚ)^m+1)*(1+257^e)*8388608*(∏ p ∈ Q, ((p:ℚ)+1)) = 
      2^(m+1)*257^e*4196191*(∏ p ∈ Q,(p:ℚ)) := by
    have h := congrArg (fun v : ℕ => (v:ℚ)) E
    push_cast at h
    exact h
  have w : (∏ p ∈ Q, (1+1/(p:ℚ))) = (∏ p ∈ Q,((p:ℚ)+1))/(∏ p ∈ Q,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h : (p:ℚ) ≠ 0 := (Nat.cast_pos.mpr (nz p hp)).ne'
    field_simp
  rw [w]
  rw [pow_succ] at cn
  have a : (2:ℚ)^m ≠ 0 := by positivity
  have b : (257:ℚ)^e ≠ 0 := by positivity
  field_simp [a,b,P.ne']
  nlinarith only [cn]

set_option maxHeartbeats 1200000 in
/-- Once the two exponents reach the recorded minima, their relative contribution is at most one part in ten million. -/
theorem sources {m e : ℕ} (hm : 24 ≤ m) (he : 4 ≤ e) :
    (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ 1+1/(10:ℚ)^7 := by
  have xa : 0 < (2:ℚ)^24 := pow_pos (by decide) _
  have ya : 0 < (257:ℚ)^4 := pow_pos (by decide) _
  have xb : (2:ℚ)^24 ≤ 2^m := pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) hm
  have yb : (257:ℚ)^4 ≤ 257^e := pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 257) he
  have x := one_div_le_one_div_of_le xa xb
  have y := one_div_le_one_div_of_le ya yb
  calc _ ≤ (1+1/(2:ℚ)^24)*(1+1/(257:ℚ)^4) :=
       mul_le_mul (add_le_add (le_refl 1) x) (add_le_add (le_refl 1) y) (by positivity) (by positivity)
       _ ≤ _ := by decide +kernel

end Val257MillionAbundance

/- Converts the five finite inequalities and the controlled large-prime tail into the new 4111-branch dichotomy. -/

namespace Val257MillionRoute
open Finset Val257MillionGraph Val257MillionRows

private theorem keys : Val257MillionFinite.rows.map Prod.fst = Val257Small.candidates := by decide +kernel

theorem dichotomy {m e : ℕ} {Q : Finset ℕ} (prime : ∀ q ∈ Q,q.Prime)
    (absent : ∀ r ∈ ({3,31,223,607}:Finset ℕ),r ∉ Q)
    (E : (2^m+1)*(1+257^e)*8388608*∏ q ∈ Q,(q+1) = 2^(m+1)*257^e*4196191*∏ q ∈ Q,q)
    (uniq : ∀ q ∈ Q, ∀ t ∈ Q, ∀ r ∈ children q, r ∈ children t → q = t)
    (binary : 24 ≤ m) (power : 4 ≤ e) (yes4111 : 4111 ∈ Q) (no3967 : 3967 ∉ Q) :
    8191 ∈ Q ∨ 8221 ∈ Q := by
  classical
  by_cases no8191 : 8191 ∈ Q
  · exact Or.inl no8191
  by_cases no8221 : 8221 ∈ Q
  · exact Or.inr no8221
  exfalso
  let A := Q.filter (fun q => q ≤ U)
  let L := Q.filter (fun q => U < q)
  have Aq : A ⊆ Q := filter_subset _ _
  have small {q : ℕ} (h : q ∈ A) : q ≤ U := (mem_filter.mp h).2
  have listed : ∀ q ∈ A, ∃ ds, (q,ds) ∈ Val257MillionFinite.rows := by
    intro q hq
    have mem := Val257Small.in_table prime absent E (Aq hq) (small hq)
    rw [←keys] at mem
    obtain ⟨⟨t,ds⟩,row,rfl⟩ := List.mem_map.mp mem
    exact ⟨ds,row⟩
  have valid {q d : ℕ} {ds : List ℕ} (row : (q,ds) ∈ Val257MillionFinite.rows) (mem : d ∈ ds) :
      d ∈ children q ∧ d < q := by
    obtain ⟨pr,h₂,hz,lt,dv⟩ := Val257MillionFinite.ordinary row mem
    exact ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,h₂,hz⟩,lt⟩
  have closure : ∀ q ∈ Q, ∀ r ∈ children q, r ∈ Val257MillionGraph.seeds ∨ r ∈ Q := by
    intro q qQ r mem
    obtain ⟨inPF,h₂,hz⟩ := mem_filter.mp mem
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp inPF
    rcases Val257Core.donor prime E pr qQ dv with two|rp|s|s|s|v
    · exact (h₂ two).elim
    · exact (hz rp).elim
    · exact Or.inl (by simp [Val257MillionGraph.seeds,s])
    · exact Or.inl (by simp [Val257MillionGraph.seeds,s])
    · exact Or.inl (by simp [Val257MillionGraph.seeds,s])
    · exact Or.inr v
  have family : Rules Val257MillionFinite.rows A := by
    refine ⟨listed,?_,?_⟩
    · intro q d ds row inA mem
      obtain ⟨child,lt⟩ := valid row mem
      rcases closure q (Aq inA) d child with seed|qQ
      · left
        simpa [Val257MillionGraph.seeds,Val257MillionRows.seeds] using seed
      · exact Or.inr (mem_filter.mpr ⟨qQ,lt.le.trans (small inA)⟩)
    · intro q r d ds es row row' qA rA dq dr
      exact uniq q (Aq qA) r (Aq rA) d (valid row dq).1 (valid row' dr).1
  have pure_cap : (A.filter (fun q => ¬(children q).Nonempty)).card ≤ 6 := by
    rw [←Val257MillionFinite.count_pure]
    apply Finset.card_le_card
    intro q mem
    obtain ⟨inA,none⟩ := mem_filter.mp mem
    obtain ⟨ds,row⟩ := listed q inA
    obtain rfl : ds = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd => none ⟨d,(valid row hd).1⟩
    exact Val257MillionFinite.empty row (fun eq => no8191 (eq ▸ Aq inA))
  have tail := Val257MillionGraph.tail Q prime (fun q hq => Val257Core.lower prime E hq) closure uniq pure_cap
  change (∑ q ∈ L,1/(q:ℚ)) ≤ 25/1000000 at tail
  have prod_tail := Val257ForestProduct.bounded_prod L (fun q : ℕ => 1/(q:ℚ))
    (fun _ _ => by positivity) (by norm_num : (25/1000000:ℚ) < 1) tail
  have total := Val257MillionAbundance.ratio (fun q hq => (prime q hq).pos) E
  have excess := Val257MillionAbundance.sources binary power
  have lp : L = Q\A := by
    ext q
    by_cases qQ : q ∈ Q <;> simp [L,A,qQ,not_le]
  have partition : mass Q = mass A*mass L := by
    rw [lp]
    unfold mass
    have prod := Finset.prod_sdiff (f:=fun q : ℕ => 1+1/(q:ℚ)) Aq
    linarith only [prod]
  change (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*mass Q = target at total
  change mass L ≤ 1/(1-25/1000000) at prod_tail
  have tiny := Val257MillionFinite.exclusion family (mem_filter.mpr ⟨yes4111,by decide⟩)
    (fun h => no3967 (Aq h)) (fun h => no8191 (Aq h)) (fun h => no8221 (Aq h))
  have nonneg (S : Finset ℕ) : 0 ≤ mass S := Finset.prod_nonneg fun _ _ => by positivity
  have w := mul_le_mul excess prod_tail (nonneg L) (by positivity : (0:ℚ) ≤ 1+1/(10:ℚ)^7)
  have eq : target ≤ ((1+1/(10:ℚ)^7)*(1/(1-25/1000000)))*mass A := by
    calc target = ((1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*mass L)*mass A := by rw [←total,partition]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right w (nonneg A)
  have exact_val : ((1+1/(10:ℚ)^7)*(1/(1-25/1000000)))*Val257MillionRows.lower = target := by decide +kernel
  have contra := mul_lt_mul_of_pos_left tiny (by norm_num : (0:ℚ) < (1+1/(10:ℚ)^7)*(1/(1-25/1000000)))
  linarith

end Val257MillionRoute

namespace Val257MillionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open Val257MillionRows (mass target)

private theorem outside {p : ℕ} (h : 607 < p) :
    p ≠ 2 ∧ p ≠ 257 ∧ p ∉ ({3,5,7,19,31,223,607} : Finset ℕ) := by
  refine ⟨by omega,by omega,?_⟩
  intro mem
  simp only [mem_insert,mem_singleton] at mem
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
/-- On the 4111 branch precisely one of 8191 and 8221 divides the unitary perfect number.
    Every larger supplier of that prime is confined to the displayed short list or exceeds one million. -/
theorem alternatives {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (he : n.factorization 257%1024 = 0) (hm : padicValNat 2 n%16 = 8) (lo : 24 ≤ padicValNat 2 n)
    (d₅ : 5 ∣ n) (d₁₉ : 19 ∣ n) (d₇ : 7 ∣ n) (d₃₁ : 31 ∣ n)
    (d₂₂₃ : 223 ∣ n) (d₆₀₇ : 607 ∣ n) (yes : 4111 ∣ n) (no : ¬3967 ∣ n) :
    (8191 ∣ n ∧ (¬8221 ∣ n) ∧ (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 8191 < r ∧ 8191 ∣ r+1 ∧
       (r = 16381 ∨ r = 262111 ∨ 1000000 < r))) ∨
    (8221 ∣ n ∧ (¬8191 ∣ n) ∧ (¬32887 ∣ n) ∧ (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 8221 < r ∧ 8221 ∣ r+1 ∧
       (r = 263071 ∨ 1000000 < r))) := by
  let B : Finset ℕ := {3,5,7,19,31,223,607}
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  let Q := P \ B
  have nz := hn.2.ne'
  have hpz : Nat.Prime 257 := by norm_num
  obtain ⟨dz,hs⟩ := simple_of_unique_repeated nz hu
  have zmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpz,dz,nz⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn zmem (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^padicValNat 2 n+1)*(1+257^n.factorization 257)*(∏ p ∈ P,(p+1)) = 
    2^(padicValNat 2 n+1)*257^n.factorization 257*(∏ p ∈ P,p) at E
  have core : ∀ c : ℕ, c.Prime → c ∣ 257^(n.factorization 257) → c ∈ ({257} : Finset ℕ) :=
    fun c cp cd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp hpz).mp (cp.dvd_of_dvd_pow cd))
  obtain ⟨child,_,unique,_,_,_,_,_⟩ := facts hp core E
  have to_P {q : ℕ} (pr : q.Prime) (q₂ : q ≠ 2) (qz : q ≠ 257) (d : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨q₂,Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩⟩,fun h => qz (mem_singleton.mp h)⟩
  have of_P {q : ℕ} (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp h).1).2
  have h₅ : 5 ∈ P := to_P (by decide) (by decide) (by decide) d₅
  have h₃ : 3 ∈ P := child 3 Nat.prime_three (by decide) (by decide) 5 h₅ (by decide)
  have subset : B ⊆ P := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₃
    · exact h₅
    · exact to_P (by decide) (by decide) (by decide) d₇
    · exact to_P (by decide) (by decide) (by decide) d₁₉
    · exact to_P (by decide) (by decide) (by decide) d₃₁
    · exact to_P (by norm_num) (by decide) (by decide) d₂₂₃
    · exact to_P (by norm_num) (by decide) (by decide) d₆₀₇
  have qs : ∀ q ∈ Q, Nat.Prime q := fun q h => (hp q (mem_sdiff.mp h).1).1
  have avoid : ∀ q ∈ ({3,31,223,607} : Finset ℕ), q ∉ Q := by
    intro q h hq
    apply (mem_sdiff.mp hq).2
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [B]
  have E' := Val257Core.stripped subset E
  have yesQ : 4111 ∈ Q := mem_sdiff.mpr ⟨to_P (by norm_num) (by decide) (by decide) yes,by decide⟩
  have epos := hpz.factorization_pos_of_dvd nz dz
  have uniq : ∀ q ∈ Q, ∀ t ∈ Q, ∀ r ∈ Val257MillionGraph.children q, r ∈ Val257MillionGraph.children t → q = t := by
    intro q qQ t tQ r rq rt
    obtain ⟨pf,h₂,hz⟩ := mem_filter.mp rq
    exact unique r (Nat.prime_of_mem_primeFactors pf) h₂ (by simpa using hz) q (mem_sdiff.mp qQ).1
      t (mem_sdiff.mp tQ).1 (Nat.dvd_of_mem_primeFactors pf) (Nat.dvd_of_mem_primeFactors (mem_filter.mp rt).1)
  have bigexp : 4 ≤ n.factorization 257 := by
    clear * - he epos
    omega
  have casesQ := Val257MillionRoute.dichotomy qs avoid E' uniq lo bigexp yesQ
    (fun h => no (of_P (mem_sdiff.mp h).1))
  have total := Val257MillionAbundance.ratio (fun p hp => (qs p hp).pos) E'
  change (1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(257:ℚ)^(n.factorization 257))*mass Q = target at total
  have leftone : (1:ℚ) ≤ 1+1/(2:ℚ)^(padicValNat 2 n) := le_add_of_nonneg_right (by positivity)
  have rightone : (1:ℚ) ≤ 1+1/(257:ℚ)^(n.factorization 257) := le_add_of_nonneg_right (by positivity)
  have allowed : mass Q ≤ target := by
    rw [←total]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
      (one_le_mul_of_one_le_of_one_le leftone rightone)
  have one : ¬(8191 ∈ Q ∧ 8221 ∈ Q) := by
    rintro ⟨x,y⟩
    have bigger := Val257MillionRows.above [4111,8191,8221]
      (A:=Q) (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption)
      (by decide +kernel)
    exact (not_lt_of_ge allowed) bigger
  have ordinary {p : ℕ} (pr : p.Prime) (lb : 607 < p) (d : p ∣ n) : p ∈ Q := by
    obtain ⟨ptwo,pz,pbase⟩ := outside lb
    exact mem_sdiff.mpr ⟨to_P pr ptwo pz d,pbase⟩
  have supply {q : ℕ} (pq : q.Prime) (low : 2222 < q) (small : ¬16 ∣ q-1) (dq : q ∣ n) :
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ q < r ∧ q ∣ r+1 ∧ (r ∈ Val257Small.candidates ∨ 1000000 < r) := by
    have qbase := (by decide : (607:ℕ) ≤ 2222).trans_lt low
    have qtwo := (outside qbase).1
    have neither : ¬(q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257)) := by
      rintro (bin|oddPower)
      · have m : padicValNat 2 n = 2^3*((padicValNat 2 n)/8) := by
          clear * - hm
          norm_num
          omega
        rw [m] at bin
        exact small (Val257Roots.congruence (s:=3) pq qtwo bin)
      · have e : n.factorization 257 = 2^3*((n.factorization 257)/8) := by
          clear * - he
          norm_num
          omega
        rw [e,Nat.add_comm] at oddPower
        exact small (Val257Roots.congruence (s:=3) pq qtwo oddPower)
    obtain ⟨r,pr,rd,gt,edge⟩ := Val257Chains.greater_supplier hn hu pq qtwo dq neither
    refine ⟨r,pr,rd,gt,edge,?_⟩
    by_cases bound : r ≤ 1000000
    · exact Or.inl (Val257Small.in_table qs avoid E' (ordinary pr (qbase.trans gt) rd) bound)
    · exact Or.inr (Nat.lt_of_not_ge bound)
  rcases casesQ with x|y
  · have dx := of_P (mem_sdiff.mp x).1
    refine Or.inl ⟨dx,fun dy => one ⟨x,ordinary (by norm_num) (by decide) dy⟩,?_⟩
    obtain ⟨r,pr,d,gt,edge,rs⟩ := supply (q:=8191) (by norm_num) (by decide) (by decide) dx
    refine ⟨r,pr,d,gt,edge,?_⟩
    rcases rs with small|big
    · have cert : Val257Small.candidates.all (fun r => decide (8191 ∣ r+1 → r = 16381 ∨ r = 262111)) = true := by decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp cert r small) edge).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr big)
  · have dy := of_P (mem_sdiff.mp y).1
    refine Or.inr ⟨dy,fun dx => one ⟨ordinary (by norm_num) (by decide) dx,y⟩,?_,?_⟩
    · intro other
      have rQ := ordinary (by norm_num : Nat.Prime 32887) (by decide) other
      have child4111 {r : ℕ} (d : 4111 ∣ r+1) : 4111 ∈ Val257MillionGraph.children r :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,d,Nat.succ_ne_zero r⟩,by decide,by decide⟩
      have a : 4111 ∈ Val257MillionGraph.children 8221 := child4111 (by decide)
      have b : 4111 ∈ Val257MillionGraph.children 32887 := child4111 (by decide)
      exact (by decide : (8221:ℕ) ≠ 32887) (uniq 8221 y 32887 rQ 4111 a b)
    · obtain ⟨r,pr,d,gt,edge,rs⟩ := supply (q:=8221) (by norm_num) (by decide) (by decide) dy
      refine ⟨r,pr,d,gt,edge,?_⟩
      rcases rs with small|big
      · have cert : Val257Small.candidates.all (fun r => decide (8221 ∣ r+1 → r = 263071)) = true := by decide +kernel
        exact Or.inl (of_decide_eq_true (List.all_eq_true.mp cert r small) edge)
      · exact Or.inr big

end Val257MillionBridge

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-- The 8191 branch with its complete supplier alternatives up to a million. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28} : Finset ℕ), n.factorization 257 % (2 * 2^k) ≠ 2^k) →
    padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    4111 ∣ n → ¬ 3967 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) ∨ 4841 ≤ r) →
    8191 ∣ n → (¬ 8221 ∣ n) →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 8191 < r ∧ 8191 ∣ r+1 ∧ (r=16381 ∨ r=262111 ∨ 1000000<r)) →
    padicValNat 2 n ≤ A

/-- The 8221 branch excludes both 8191 and 32887 and has just one possible supplier up to a million. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28} : Finset ℕ), n.factorization 257 % (2 * 2^k) ≠ 2^k) →
    padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    4111 ∣ n → ¬ 3967 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) ∨ 4841 ≤ r) →
    8221 ∣ n → (¬ 8191 ∣ n) → (¬ 32887 ∣ n) →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 8221 < r ∧ 8221 ∣ r+1 ∧ (r=263071 ∨ 1000000<r)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B,?_⟩
  intro n hn hu he he' hm bound d5 d19 d7 d31 d223 d607 yes no gap
  rcases Val257MillionBridge.alternatives hn hu he hm bound d5 d19 d7 d31 d223 d607 yes no with
    ⟨x,y,supplier⟩|⟨y,x,forbidden,supplier⟩
  · exact (first n hn hu he he' hm bound d5 d19 d7 d31 d223 d607 yes no gap x y supplier).trans (le_max_left A B)
  · exact (second n hn hu he he' hm bound d5 d19 d7 d31 d223 d607 yes no gap y x forbidden supplier).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
