import OMAReductions.R_oeis_a034878_R1
import Mathlib

/-!
Split the even inverse problem at the largest prime factor of the consecutive
pair k-1,k. For 19-smooth neighbours the only external input is Lehmer's
count (On a problem of Størmer, Illinois J. Math. 8 (1964), Table A,
doi 10.1215/ijm/1256067456). The kernel checks 167 distinct examples,
the prime anchors, and the factorial obstructions for all eligible suffixes.
The largest-prime prefix extraction follows OMA reduction R2.
Credit: @speech115.
-/

namespace OMA.R_oeis_a034878_R1_H1_R1

open OMA.S_oeis_a034878

/-- The upper count for positive consecutive 19-smooth neighbours in
Lehmer's Table A. Stating it on finite subsets avoids a finiteness assumption. -/
def H1 : Prop :=
  ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n*(n+1) → p ≤ 19) →
    F.card ≤ 167

/-- Classify prime-free tails when a prime larger than 19 divides the last
pair. A factorial with index at least p can be removed, and each copy of p
in the last pair forces a whole copy of p! in the tail. -/
def H2 : Prop :=
  ∀ k d p m : ℕ, 3 ≤ k → 2 ∣ k → 2 ≤ d → 2*d < k →
    (∀ q : ℕ, k-d < q → q ≤ k → ¬ q.Prime) →
    p.Prime → 19 < p → p ∣ k*(k-1) → p ≤ m →
    p.factorial^((k*(k-1)).factorization p) ∣ k.descFactorial d →
    (∃ l : List ℕ, k.descFactorial d = m.factorial*(l.map Nat.factorial).prod) →
    IsJordanPolya k

section
/-- Remove disjoint blocks of p consecutive integers. In the last block the
last element contributes p*(b+1), and the other elements supply (p-1)!. -/
theorem blocks {p : ℕ} (hp : 0 < p) (b : ℕ) :
    p.factorial^b * b.factorial ∣ (p*b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (p-1) (p*b)
    have h1 := mul_dvd_mul_left (p*(b+1)) h
    have he : p*(b+1) = (p-1+p*b)+1 := by rw [Nat.mul_add,Nat.mul_one]; omega
    have step : (p*b).factorial * (p.factorial*(b+1)) ∣ (p*(b+1)).factorial := by
      calc
        _ = (p*(b+1))*((p-1).factorial*(p*b).factorial) := by
          rw [← Nat.mul_factorial_pred hp.ne']; ring
        _ ∣ (p*(b+1))*(p-1+p*b).factorial := h1
        _ = (p*(b+1)).factorial := by conv_rhs => rw [he,Nat.factorial_succ,← he]
    calc
      _ = (p.factorial^b*b.factorial)*(p.factorial*(b+1)) := by
        rw [pow_succ,Nat.factorial_succ]; ring
      _ ∣ _ := (mul_dvd_mul_right ih _).trans step

theorem prime_factorial_power {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p.factorial^(n.factorial.factorization p) ∣ n.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn]
    have hb := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
    have he : n.factorial.factorization p = (n/p).factorial.factorization p+n/p := by
      simp only [Nat.factorization_def _ hp]
      rw [← padicValNat_mul_div_factorial (p := p) n,padicValNat_factorial_mul]
    rw [he,pow_add,mul_comm]
    exact ((mul_dvd_mul_left _ hb).trans (blocks hp.pos (n/p))).trans
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))

private theorem prod_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => decide
  | cons m l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

/-- A multiplicity-sensitive obstruction for every Jordan–Pólya number. -/
theorem prime_budget {N p : ℕ} (h : IsJordanPolya N) (hp : p.Prime) :
    p.factorial^(N.factorization p) ∣ N := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.prod_cons,Nat.factorization_mul (Nat.factorial_ne_zero _)
      (prod_pos l).ne',Finsupp.add_apply,pow_add]
    exact Nat.mul_dvd_mul (prime_factorial_power hp m) ih


private theorem prefix_dvd (k : ℕ) {a b : ℕ} (h : a ≤ b) : k.descFactorial a ∣ k.descFactorial b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b _ ih => exact ih.trans (dvd_mul_left _ _)

private theorem split_prime {P : ℕ} (hP : P.Prime) (w : List ℕ) (hw : P ∣ (w.map Nat.factorial).prod) :
    ∃ m ∈ w, P ≤ m ∧ ∃ rest : List ℕ,
      (w.map Nat.factorial).prod = m.factorial*(rest.map Nat.factorial).prod := by
  induction w with
  | nil => exact (hP.not_dvd_one (by simpa using hw)).elim
  | cons a t ih =>
    rw [List.map_cons,List.prod_cons] at hw
    rcases hP.dvd_mul.mp hw with ha|ht
    · exact ⟨a,List.mem_cons_self,hP.dvd_factorial.mp ha,t,rfl⟩
    · obtain ⟨m,hm,hmP,v,hv⟩ := ih ht
      exact ⟨m,List.mem_cons_of_mem _ hm,hmP,a::v,by simp only [List.map_cons,List.prod_cons,hv]; ring⟩

private theorem extract {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hpk : p ≤ k)
    (hs : InA034878 k) : ∃ d, 0 < d ∧ d ≤ k-p ∧ 2*d < k ∧
      (∀ q : ℕ, k-d < q → q ≤ k → ¬ q.Prime) ∧ IsJordanPolya (k.descFactorial d) := by
  obtain ⟨l,hlt,hprod⟩ := hs
  let P := Nat.findGreatest Nat.Prime k
  have hP : P.Prime := Nat.findGreatest_spec hpk hp
  have hpP : p ≤ P := Nat.le_findGreatest hpk hp
  obtain ⟨b,hb,hhalf,hup⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have hbP : b ≤ P := Nat.le_findGreatest (show b ≤ k by omega) hb
  have hdiv : P ∣ (l.map Nat.factorial).prod := by
    rw [hprod]; exact Nat.dvd_factorial hP.pos (Nat.findGreatest_le k)
  obtain ⟨m,hm,hpm,w,hw⟩ := split_prime hP l hdiv
  have hmk := hlt m hm
  let d := k-m
  have hf := Nat.factorial_mul_descFactorial (show d ≤ k by dsimp [d]; omega)
  rw [show k-d=m by dsimp [d]; omega] at hf
  rw [hprod,← hf] at hw
  have ht : IsJordanPolya (k.descFactorial d) :=
    ⟨w,(Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hw).symm⟩
  refine ⟨d,by dsimp [d]; omega,by dsimp [d]; omega,by dsimp [d]; omega,?_,ht⟩
  intro q hq hqk hprime
  have hqP : q ≤ P := Nat.le_findGreatest hqk hprime
  dsimp [d] at hq
  omega

private theorem known_sound {k : ℕ} (h : k ∈ [4,6,8,10,12,16,36,64,96,120,144,256,4096,14400]) : IsJordanPolya k ∨ k=10 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
  · exact Or.inl ⟨[2,2],by decide⟩
  · exact Or.inl ⟨[3],by decide⟩
  · exact Or.inl ⟨[2,2,2],by decide⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨[2,3],by decide⟩
  · exact Or.inl ⟨List.replicate 4 2,by decide⟩
  · exact Or.inl ⟨[3,3],by decide⟩
  · exact Or.inl ⟨List.replicate 6 2,by decide⟩
  · exact Or.inl ⟨[2,2,2,2,3],by decide⟩
  · exact Or.inl ⟨[5],by decide⟩
  · exact Or.inl ⟨[2,2,3,3],by decide⟩
  · exact Or.inl ⟨List.replicate 8 2,by decide⟩
  · exact Or.inl ⟨List.replicate 12 2,by decide⟩
  · exact Or.inl ⟨[5,5],by decide⟩

/-- Saturate the count by certifying distinct smooth pairs; no enumeration
of the unbounded complement is built into the computation. -/
theorem smooth19_of_count (hc : H1) {k : ℕ} (hk : 3 ≤ k) (he : 2 ∣ k)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ k*(k-1) → p ≤ 19) (hs : InA034878 k) :
    IsJordanPolya k ∨ k=10 := by
  let L : List ℕ := [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]
  let known : List ℕ := [4,6,8,10,12,16,36,64,96,120,144,256,4096,14400]
  let anchors : List (ℕ × ℕ) := [
    (14, 13), (18, 17), (20, 19), (22, 19), (26, 23), (28, 23),
    (34, 31), (40, 37), (50, 47), (52, 47), (56, 53), (66, 61),
    (76, 73), (78, 73), (100, 97), (126, 113), (136, 131), (154, 151),
    (170, 167), (176, 173), (190, 181), (196, 193), (210, 199), (286, 283),
    (324, 317), (352, 349), (364, 359), (400, 397), (442, 439), (456, 449),
    (476, 467), (540, 523), (676, 673), (936, 929), (1156, 1153), (1216, 1213),
    (1540, 1531), (1716, 1709), (2058, 2053), (2080, 2069), (2376, 2371), (2432, 2423),
    (2500, 2477), (2926, 2917), (3136, 3121), (3250, 3229), (4200, 4177), (4914, 4909),
    (5776, 5749), (5832, 5827), (6656, 6653), (6860, 6857), (10648, 10639), (10830, 10799),
    (12376, 12373), (12636, 12619), (14080, 14071), (27456, 27449), (28900, 28879), (37180, 37171),
    (89376, 89371), (104976, 104971), (165376, 165367), (228096, 228077), (601426, 601423), (633556, 633497),
    (709632, 709609)]
  let ps : List ℕ := [3,5,7,11,13,17,19,23]
  let check (n : ℕ) := ps.all (fun p => (List.range 10).all
    (fun e => decide (p^e ∣ n → p.factorial^e ∣ n)))
  have hcheck {n : ℕ} (h : IsJordanPolya n) : check n = true := by
    have primes : ps.all (fun p => decide p.Prime) = true := by decide
    have hn : n ≠ 0 := by obtain ⟨l,rfl⟩ := h; exact (prod_pos l).ne'
    apply List.all_eq_true.mpr
    intro p hp
    have hp' := of_decide_eq_true (List.all_eq_true.mp primes p hp)
    apply List.all_eq_true.mpr
    intro e _
    apply decide_eq_true
    intro hd
    exact (Nat.pow_dvd_pow _ ((hp'.pow_dvd_iff_le_factorization hn).mp hd)).trans (prime_budget h hp')
  have hcard : L.toFinset.card = 167 := by decide +kernel
  have raw : L.all (fun n => decide (0<n ∧ n*(n+1) ∣ 9699690^32)) = true := by decide +kernel
  have hbound {p : ℕ} (hp : p.Prime) (hd : p ∣ 9699690^32) : p ≤ 19 := by
    have hd' := hp.dvd_of_dvd_pow hd
    change p ∣ 2*3*5*7*11*13*17*19 at hd'
    simp only [hp.dvd_mul] at hd'
    rcases hd' with ((((((h|h)|h)|h)|h)|h)|h)|h <;>
      exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  have hL : k-1 ∈ L := by
    by_contra hn
    have hnot : k-1 ∉ L.toFinset := by simpa using hn
    have count := hc (insert (k-1) L.toFinset) (by
      intro n hmem
      rcases Finset.mem_insert.mp hmem with rfl|hi
      · refine ⟨by omega,fun p hp hd => smooth p hp ?_⟩
        rwa [show k-1+1=k by omega,Nat.mul_comm] at hd
      · have a := of_decide_eq_true (List.all_eq_true.mp raw n (List.mem_toFinset.mp hi))
        exact ⟨a.1,fun p hp hpn => hbound hp (hpn.trans a.2)⟩)
    rw [Finset.card_insert_of_notMem hnot,hcard] at count
    omega
  have cover : L.all (fun n => decide (n+1<3 ∨ ¬2 ∣ n+1) || known.contains (n+1) ||
      anchors.any (fun a => a.1 == n+1)) = true := by decide +kernel
  have H := List.all_eq_true.mp cover (k-1) hL
  simp only [show k-1+1=k by omega,Bool.or_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,List.any_eq_true,beq_iff_eq] at H
  rcases H with ((hsmall|hodd)|hknown)|⟨a,ha,haK⟩
  · omega
  · exact (hodd he).elim
  · exact known_sound hknown
  have passed : anchors.all (fun a =>
      decide (2 ≤ a.2 ∧ a.2.minFac = a.2 ∧ a.2 ≤ a.1) &&
      (List.range (a.1-a.2+1)).all (fun d => decide (d < 2) || !(check (a.1.descFactorial d)))) = true := by
    decide +kernel
  have cert := List.all_eq_true.mp passed a ha
  simp only [Bool.and_eq_true,decide_eq_true_eq,haK] at cert
  obtain ⟨d,hd,hgap,_,_,hjp⟩ := extract hk (Nat.prime_def_minFac.mpr ⟨cert.1.1,cert.1.2.1⟩) cert.1.2.2 hs
  have hit := List.all_eq_true.mp cert.2 d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hit
  rcases hit with hshort|hfail
  · have heq : d=1 := by omega
    exact Or.inl (by simpa [heq] using hjp)
  · simp [hcheck hjp] at hfail

theorem main : H1 → H2 → OMA.R_oeis_a034878_R1.H1 := by
  intro hsmall hlarge k hk _ _ he hs
  by_cases smooth : ∀ p : ℕ, p.Prime → p ∣ k*(k-1) → p ≤ 19
  · exact smooth19_of_count hsmall hk he smooth hs
  push Not at smooth
  obtain ⟨p,hp,hdp,hbig⟩ := smooth
  obtain ⟨d,hd,_,hshort,hgap,hjp⟩ := extract hk Nat.prime_two (by omega) hs
  by_cases h1 : d=1
  · exact Or.inl (by simpa [h1] using hjp)
  have hd2 : 2 ≤ d := by omega
  have hpref : k*(k-1) ∣ k.descFactorial d := by
    simpa [Nat.descFactorial,Nat.mul_comm] using prefix_dvd k hd2
  have hn : k.descFactorial d ≠ 0 := by obtain ⟨l,hl⟩ := hjp; rw [← hl]; exact (prod_pos l).ne'
  have vv := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by omega) (by omega)) hn).mpr hpref p
  have budget := (Nat.pow_dvd_pow p.factorial vv).trans (prime_budget hjp hp)
  obtain ⟨l,hl⟩ := hjp
  obtain ⟨m,_,hpm,w,hw⟩ := split_prime hp l (hl.symm ▸ hdp.trans hpref)
  exact Or.inl (hlarge k d p m hk he hd2 hshort hgap hp hbig hdp hpm budget ⟨w,hl ▸ hw⟩)

end

end OMA.R_oeis_a034878_R1_H1_R1
