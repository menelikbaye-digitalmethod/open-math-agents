import OMAReductions.R_opg_alexas_conjecture_on_primality_R1

/-!
For an odd composite p, include the residue at base one in the sum. If p has
two distinct prime factors, every zero residue can be paired with a distinct
residue of size at least three. For a prime power, the number of zeros is
divisible by its prime factor and distinct roots of unity reduce to distinct
nonzero classes modulo that prime. These counts force every residue to be one.

Writing B for the largest tested odd base, every prime factor is then larger
than B. Since p is below (B+1)^3 it is a semiprime. For distinct prime factors,
small odd bases generate enough elements modulo the larger factor to force its
predecessor to divide the smaller factor minus one. For a square, a product of
two small odd bases and a third small odd base sum to twice the prime factor,
contradicting uniqueness of the lift of a root of unity.
-/

namespace AlexaOdd


private theorem lift_fixed {q n x y : ℕ} (hx : x^q^n ≡ x [MOD q^n])
    (hy : y^q^n ≡ y [MOD q^n]) (hxy : x ≡ y [MOD q]) : x ≡ y [MOD q^n] := by
  let I : Ideal ℤ := Ideal.span {(q:ℤ)}
  have hi : (x:ℤ) ≡ (y:ℤ) [SMOD I] := by
    dsimp [I]
    rw [SModEq.sub_mem, Ideal.mem_span_singleton]
    exact (Int.natCast_modEq_iff.mpr hxy.symm).dvd
  have hj := SModEq.pow_pow_add_one (p := q) (I := I)
    (Ideal.subset_span (Set.mem_singleton _)) hi n
  dsimp [I] at hj
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hj
  have hh : ((y:ℤ)^q^n) ≡ ((x:ℤ)^q^n) [ZMOD (q:ℤ)^n] :=
    Int.modEq_of_dvd ((pow_dvd_pow _ (Nat.le_succ n)).trans hj)
  have hn : x^q^n ≡ y^q^n [MOD q^n] := Int.natCast_modEq_iff.mp (by exact_mod_cast hh.symm)
  exact hx.symm.trans (hn.trans hy)

private theorem odd_approx {r B e : ℕ} (hr : Odd r) (hB : Odd B)
    (hb : 7 ≤ B) (_hlo : B < r) (hhi : r ≤ B*(B+1)) (he : Even e)
    (hpass : ∀ a : ℕ, Odd a → a ≤ B → (a : ZMod r)^e = 1) : (2 : ZMod r)^e = 1 := by
  have conclude (a b c : ℕ) (ha : Odd a) (hb' : Odd b) (hc : Odd c)
      (haB : a ≤ B) (hbB : b ≤ B) (hcB : c ≤ B)
      (h : 2*a*b+c=r ∨ r+c=2*a*b) : (2:ZMod r)^e=1 := by
    have hv : ((2:ZMod r)*a*b)^e=1 := by
      rcases h with h | h
      · have h' := congrArg (fun z : ℕ => (z:ZMod r)) h
        push_cast at h'
        rw [ZMod.natCast_self] at h'
        have hm : (2:ZMod r)*a*b=-(c:ZMod r) := by linear_combination h'
        rw [hm, he.neg_pow, hpass c hc hcB]
      · have h' := congrArg (fun z : ℕ => (z:ZMod r)) h
        push_cast at h'
        rw [ZMod.natCast_self] at h'
        have hm : (2:ZMod r)*a*b=c := by linear_combination -h'
        rw [hm,hpass c hc hcB]
    simpa [mul_pow,hpass a ha haB,hpass b hb' hbB] using hv
  have for_product (s b : ℕ) (hs : s%4=2) (hsB : s/2 ≤ B)
      (hbo : Odd b) (hbB : b ≤ B) (h1 : s*b ≤ r+B) (h2 : r ≤ s*b+B) : (2:ZMod r)^e=1 := by
    have hso : Odd (s/2) := ⟨s/4,by omega⟩
    have heq : 2*(s/2)=s := by omega
    have hsbe : Even (s*b) := (show Even s from ⟨s/2,by omega⟩).mul_right _
    obtain ⟨z,hz⟩ := hsbe
    obtain ⟨w,hw⟩ := hr
    by_cases hsb : s*b ≤ r
    · refine conclude (s/2) b (r-s*b) hso hbo ⟨w-z,by omega⟩ hsB hbB (by omega) (.inl ?_)
      rw [heq]; omega
    · refine conclude (s/2) b (s*b-r) hso hbo ⟨z-w-1,by omega⟩ hsB hbB (by omega) (.inr ?_)
      rw [heq]; omega
  have near (s : ℕ) (hs : s%4=2) (hspos : 0 < s)
      (hsB : s ≤ B+1) (hend : r ≤ s*B+B) : (2:ZMod r)^e=1 := by
    let b := 2*(r/(2*s))+1
    have hbo : Odd b := ⟨r/(2*s),rfl⟩
    have hrdiv := Nat.mod_add_div r (2*s)
    have hrmod := Nat.mod_lt r (by omega : 0 < 2*s)
    have hmul : s*b=2*s*(r/(2*s))+s := by dsimp [b]; ring
    have hceil : s*b ≤ r+s ∧ r ≤ s*b+s := by omega
    have heven : Even (s*b) := (show Even s from ⟨s/2,by omega⟩).mul_right _
    obtain ⟨v,hv⟩ := heven
    obtain ⟨w,hw⟩ := hr
    obtain ⟨z,hz⟩ := hB
    by_cases hbb : b ≤ B
    · exact for_product s b hs (by omega) hbo hbb (by omega) (by omega)
    · have hB2 : B+2 ≤ b := by have ⟨_,h⟩ := hbo; omega
      have hh := Nat.mul_le_mul_left s hB2
      have hstart : s*B ≤ r+B := by nlinarith only [hh,hceil.1,Nat.zero_le s,Nat.zero_le B]
      exact for_product s B hs (by omega) ⟨z,hz⟩ le_rfl hstart hend
  obtain ⟨z,hz⟩ := hB
  by_cases hmod : B%4=1
  · apply near (B+1) (by omega) (by omega) le_rfl
    nlinarith only [hhi,Nat.zero_le B]
  · have hbmod : B%4=3 := by omega
    by_cases hr2 : r ≤ B^2
    · apply near (B-1) (by omega) (by omega) (by omega)
      have hh : B-1+1=B := by omega
      nlinarith only [congrArg (fun x : ℕ => x*B) hh,hr2]
    · apply for_product (B+3) (B-2) (by omega) (by omega) ⟨z-1,by omega⟩ (by omega)
      all_goals have hh : B-2+2=B := by omega
      all_goals nlinarith only [hb,hhi,Nat.lt_of_not_ge hr2,congrArg (fun x : ℕ => x*B) hh,hh]

private theorem semiprime {p q r B : ℕ} (herr : p=q*r) (hr : r.Prime)
    (hqr : 1<q) (hlt : q<r) (hodd : Odd r) (hB : Odd B)
    (hb : 7≤B) (hsmall : B<q) (hrr : r ≤ B*(B+1)) (he : Even (p-1))
    (hpass : ∀ a : ℕ, Odd a → a ≤ B → (a:ZMod r)^(p-1)=1) : False := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 := odd_approx hodd hB hb (by omega) hrr he hpass
  have small (x : ℕ) : x ≠ 0 → x ≤ B → (x:ZMod r)^(p-1)=1 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hxb
      rcases Nat.even_or_odd x with ⟨m,hm⟩ | ho
      · have hm' : m<x := by omega
        have hv := ih m hm' (by omega) (by omega)
        rw [show x=2*m by omega,Nat.cast_mul,Nat.cast_ofNat,mul_pow,h2,hv,one_mul]
      · exact hpass x ho hxb
  have all (x : ℕ) : 0<x → x<r → (x:ZMod r)^(p-1)=1 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hxr
      by_cases hxb : x≤B
      · exact small x (by omega) hxb
      have hq' : r/x≤B := by
        rw [Nat.div_le_iff_le_mul_add_pred hx]
        nlinarith only [hrr,Nat.lt_of_not_ge hxb,Nat.zero_le B,Nat.mul_le_mul_left B (show B+1≤x by omega)]
      have hu : 0<r%x := by
        by_contra! hz
        have hd := Nat.dvd_of_mod_eq_zero (by omega : r%x=0)
        rcases (Nat.dvd_prime hr).mp hd with h|h <;> omega
      have hrem := ih (r%x) (Nat.mod_lt r hx) hu (by have := Nat.mod_lt r hx; omega)
      have hquo := small (r/x) (Nat.ne_of_gt (Nat.div_pos (by omega) hx)) hq'
      have hc := congrArg (fun t : ℕ => (t:ZMod r)) (Nat.mod_add_div r x)
      push_cast at hc
      rw [ZMod.natCast_self] at hc
      have hprod : (x:ZMod r)*(r/x:ℕ)= -((r%x:ℕ):ZMod r) := by linear_combination hc
      have hh := congrArg (fun t : ZMod r => t^(p-1)) hprod
      simpa [mul_pow,hquo,he.neg_pow,hrem] using hh
  have hh : r-1 ∣ p-1 := by
    have h := (FiniteField.forall_pow_eq_one_iff (K := ZMod r) (p-1)).mp (by
      intro u
      apply Units.ext
      have hz : (u:ZMod r)≠0 := Units.ne_zero u
      have hv := all (u:ZMod r).val (by by_contra! hh;exact hz ((ZMod.val_eq_zero _).mp (by omega))) (ZMod.val_lt _)
      simpa using hv)
    simpa using h
  have hp : 0 < p := herr ▸ Nat.mul_pos (by omega) hr.pos
  have eq : p-1=(r-1)*q+(q-1) := by
    have hr1 : r-1+1=r := by omega
    nlinarith only [herr,congrArg (fun x:ℕ => x*q) hr1,show q-1+1=q by omega,show p-1+1=p by omega]
  rw [eq, Nat.dvd_add_right (dvd_mul_right _ _)] at hh
  have := Nat.le_of_dvd (by omega : 0<q-1) hh
  omega



private theorem all_one {s : Finset ℕ} {f : ℕ → ℕ} (ht : ∑ i ∈ s, f i = s.card)
    (hp : ∀ i ∈ s, f i ≠ 0) : ∀ i ∈ s, f i = 1 := by
  have h := (Finset.sum_eq_sum_iff_of_le (f := fun _ => (1:ℕ)) (g := f)
    (fun i hi => show 1  ≤  f i by have := hp i hi; omega)).mp (by simpa using ht.symm)
  exact fun i hi => (h i hi).symm

private theorem distinct_all {q r p K : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3  ≤  q) (hr3 : 3  ≤  r) (hne : r ≠ q) (hqdp : q ∣ p) (hrdp : r ∣ p)
    (hp : 8  ≤  p) (ht : ∑ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p = K+1) :
    ∀ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p = 1 := by
  let s := Finset.range (K+1)
  let f := fun i : ℕ => (2*i+1)^(p-1)%p
  let z := s.filter (fun i => f i=0)
  let h := s.filter (fun i => 3 ≤ f i)
  have zero_factor {v i : ℕ} (hv : v.Prime) (hd : v ∣ p) (hi : f i=0) : v ∣ 2*i+1 :=
    hv.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero hi))
  have zprops {i : ℕ} (hi : i ∈ z) : q ≤ i ∧ i-q ∈ h := by
    obtain ⟨his,hfi⟩ := Finset.mem_filter.mp hi
    have hq' := zero_factor hq hqdp hfi
    have hr' := zero_factor hr hrdp hfi
    have hcop : q.Coprime r := (Nat.coprime_primes hq hr).mpr (Ne.symm hne)
    have hm := Nat.le_of_dvd (by omega : 0<2*i+1) (hcop.mul_dvd_of_dvd_of_dvd hq' hr')
    have hqi : q ≤ i := by nlinarith only [hm,Nat.mul_le_mul_left q hr3,Nat.zero_le q]
    have hbase : 2*i+1 = (2*(i-q)+1)+2*q := by omega
    have hqd : q ∣ 2*(i-q)+1 := by rwa [hbase,Nat.dvd_add_left (dvd_mul_left q 2)] at hq'
    have hrd : ¬r ∣ 2*(i-q)+1 := by
      intro hh
      rw [hbase,Nat.dvd_add_right hh] at hr'
      rcases hr.dvd_mul.mp hr' with h2|hq'
      · have := Nat.le_of_dvd (by decide : 0<2) h2; omega
      · exact hne ((Nat.dvd_prime hq).mp hq' |>.resolve_left (by omega))
    have hfn : f (i-q) ≠ 0 := fun he => hrd (zero_factor hr hrdp he)
    have hdiv : q ∣ f (i-q) := (Nat.dvd_mod_iff hqdp).mpr (hqd.trans (dvd_pow_self _ (by omega : p-1 ≠ 0)))
    have hval := Nat.le_of_dvd (by omega : 0<f (i-q)) hdiv
    refine ⟨hqi,Finset.mem_filter.mpr ⟨?_,by omega⟩⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp his; omega)
  have hcard := Finset.card_le_card_of_injOn (s := z) (t := h) (fun i : ℕ => i-q)
    (fun i hi => (zprops hi).2) (fun i hi j hj he => by
      have := (zprops hi).1; have := (zprops hj).1; dsimp at he; omega)
  have bound := Finset.sum_le_sum (s := s) (f := fun i => (if f i ≠ 0 then 1 else 0) +
    2*(if 3 ≤ f i then 1 else 0)) (g := f) (fun i _ => by split_ifs <;> omega)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole] at bound
  have part := Finset.card_filter_add_card_filter_not (s := s) (fun i => f i=0)
  change (s.filter (fun i => f i≠0)).card + 2*h.card  ≤  ∑ i ∈ s, f i at bound
  change z.card + (s.filter (fun i => f i≠0)).card = s.card at part
  have ht' : ∑ i ∈ s, f i = s.card := by simpa [s,f] using ht
  have hz : z.card=0 := by omega
  apply all_one ht'
  intro i hi hf
  have hm : i ∈ z := Finset.mem_filter.mpr ⟨hi,hf⟩
  have hh := Finset.card_pos.mpr ⟨i,hm⟩
  omega


private theorem prime_power_all {p q n K : ℕ} (hp : p=q^n) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp8 : 8 ≤ p) (hn : 0<n) (hB : 2*K+1<p)
    (ht : ∑ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p = K+1) :
    ∀ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p = 1 := by
  let s := Finset.range (K+1)
  let f := fun i : ℕ => (2*i+1)^(p-1)%p
  let z := s.filter (fun i => f i=0)
  let u := s.filter (fun i => f i=1)
  let b := s.filter (fun i => 1<f i)
  let pos := s.filter (fun i => f i≠0)
  have ht' : ∑ i ∈ s, f i = s.card := by simpa [s,f] using ht
  have hcard : s.card=K+1 := by simp [s]
  have hd : q ∣ p := hp ▸ dvd_pow_self _ (by omega)
  have hnle : n  ≤  p-1 := by
    have lo : n < 2^n := Nat.lt_two_pow_self
    have hi := Nat.pow_le_pow_left hq.two_le n
    omega
  have zero (i : ℕ) : f i=0 ↔ q ∣ 2*i+1 := by
    constructor
    · intro h
      exact hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h))
    · intro h
      apply Nat.mod_eq_zero_of_dvd
      rw [hp]
      exact (pow_dvd_pow_of_dvd h n).trans (pow_dvd_pow _ (hp ▸ hnle))
  have nz (i : ℕ) (hf : f i≠0) : f i ≡ 1 [MOD q] := by
    have hc := (hq.coprime_iff_not_dvd.mpr (fun h => hf ((zero i).mpr h))).symm
    have ht := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hq] at ht
    obtain ⟨v,hv⟩ := hp ▸ Nat.sub_one_dvd_pow_sub_one q n
    have hh : (2*i+1)^(p-1) ≡ 1 [MOD q] := by
      rw [hv,pow_mul]
      simpa using ht.pow v
    change ((2*i+1)^(p-1)%p)%q = 1%q
    rw [Nat.mod_mod_of_dvd _ hd]
    exact hh
  have fixed (i : ℕ) (hi : f i=1) : (2*i+1)^q^n ≡ 2*i+1 [MOD q^n] := by
    rw [←hp]
    have h : (2*i+1)^(p-1) ≡ 1 [MOD p] := by
      change f i = 1%p
      rwa [Nat.mod_eq_of_lt (by omega)]
    have heq : p-1+1=p := by omega
    have hpow : (2*i+1)^p=(2*i+1)^(p-1)*(2*i+1) := by rw [←pow_succ,heq]
    rw [hpow]
    simpa using h.mul_right (2*i+1)
  have hu : u.card  ≤  q-1 := by
    have hh := Finset.card_le_card_of_injOn (s := u) (t := Finset.Ico 1 q)
      (fun i : ℕ => (2*i+1)%q) (by
        intro i hi
        have hf := (Finset.mem_filter.mp hi).2
        apply Finset.mem_Ico.mpr
        have hm : (2*i+1)%q ≠ 0 := fun hh => by
          have := (zero i).mpr (Nat.dvd_of_mod_eq_zero hh); omega
        exact ⟨Nat.pos_of_ne_zero hm,Nat.mod_lt _ hq.pos⟩) (by
        intro i hi j hj hij
        obtain ⟨his,hfi⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjs,hfj⟩ := Finset.mem_filter.mp hj
        have hh := lift_fixed (fixed i hfi) (fixed j hfj) hij
        rw [←hp] at hh
        have hiK := Finset.mem_range.mp his
        have hjK := Finset.mem_range.mp hjs
        have h := hh.eq_of_lt_of_lt (by omega) (by omega)
        omega)
    simpa using hh
  have hz : z.card  ≤  K/3+1 := by
    have hle {i j : ℕ} (hi : i∈z) (hj : j∈z) (hij : i/3=j/3) (hle : i ≤ j) : i=j := by
      have hzi := (zero i).mp (Finset.mem_filter.mp hi).2
      have hzj := (zero j).mp (Finset.mem_filter.mp hj).2
      have eq : 2*j+1=(2*i+1)+2*(j-i) := by omega
      rw [eq,Nat.dvd_add_right hzi] at hzj
      rcases hq.dvd_mul.mp hzj with h|h
      · have := Nat.le_of_dvd (by decide : 0<2) h; omega
      · by_contra ne
        have := Nat.le_of_dvd (by omega : 0<j-i) h; omega
    have hh := Finset.card_le_card_of_injOn (s := z) (t := Finset.range (K/3+1))
      (fun i : ℕ => i/3) (fun i hi => Finset.mem_range.mpr (by
        change i/3<K/3+1
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1;omega)) (fun i hi j hj he => by
        rcases le_total i j with h|h
        · exact hle hi hj he h
        · exact (hle hj hi he.symm h).symm)
    simpa using hh
  have hzpart := Finset.card_filter_add_card_filter_not (s := s) (fun i => f i=0)
  change z.card + pos.card = s.card at hzpart
  have hqz : q ∣ z.card := by
    have hc : (s.card:ZMod q)=(pos.card:ZMod q) := calc
      (s.card:ZMod q) = ∑ i ∈ s, (f i : ZMod q) := by rw [←Nat.cast_sum,ht']
      _ = ∑ i ∈ s, if f i≠0 then 1 else 0 := Finset.sum_congr rfl (fun i _ => by
        by_cases h : f i=0
        · simp [h]
        · rw [if_pos h]
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (nz i h))
      _ = _ := Finset.sum_boole _ _
    have he := congrArg (fun a : ℕ => (a:ZMod q)) hzpart
    push_cast at he
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    linear_combination he + hc
  by_cases hzz : z.card=0
  · apply all_one ht'
    intro i hi hfi
    have hm : i∈z := Finset.mem_filter.mpr ⟨hi,hfi⟩
    have := Finset.card_pos.mpr ⟨i,hm⟩; omega
  have hqle := Nat.le_of_dvd (by omega : 0<z.card) hqz
  have hpart : u.card+b.card=pos.card := by
    have part := Finset.card_filter_add_card_filter_not (s := pos) (fun i => f i=1)
    have e1 : pos.filter (fun i => f i=1) = u := by ext i; simp [pos,u]; omega
    have e2 : pos.filter (fun i => f i≠1) = b := by
      ext i
      simp only [pos,b,Finset.mem_filter]
      constructor
      · rintro ⟨⟨a,h0⟩,h1⟩; exact ⟨a,by omega⟩
      · rintro ⟨a,h2⟩; exact ⟨⟨a,by omega⟩,by omega⟩
    rwa [e1,e2] at part
  have hb (i : ℕ) (hh : 1<f i) : q+1 ≤ f i := by
    have hmod := (Nat.modEq_iff_dvd' (by omega : 1 ≤ f i)).mp (nz i (by omega)).symm
    have := Nat.le_of_dvd (by omega : 0<f i-1) hmod
    omega
  have bound := Finset.sum_le_sum (s := s) (f := fun i => (if f i=1 then 1 else 0) +
      (q+1)*(if 1<f i then 1 else 0)) (g := f) (fun i _ => by
        by_cases h : 1<f i
        · simp [h,show f i≠1 by omega]; exact hb i h
        · split_ifs <;> omega)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole] at bound
  change u.card + (q+1)*b.card  ≤  ∑ i ∈ s, f i at bound
  have hbcard : z.card-1  ≤  b.card := by omega
  have hge := Nat.mul_le_mul (by omega : 3 ≤ q) hbcard
  exfalso
  nlinarith only [bound,ht',hzpart,hpart,hge,hqle,hq3,show z.card-1+1=z.card by omega]


private def good (q w : ℕ) : Prop :=
  let a := 2*(w/64)+1
  let b := 2*(w%64)+1
  let c := 2*q-a*b
  a*b<2*q ∧ (a-1)^3 ≤ q^2 ∧ (b-1)^3 ≤ q^2 ∧ (c-1)^3 ≤ q^2

private instance (q w : ℕ) : Decidable (good q w) := by unfold good; infer_instance

private def checkPairs (q : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => decide (good q w) && checkPairs (q+2) ws

private theorem checkPairs_sound (ws : List ℕ) {q t : ℕ} (h : checkPairs q ws=true)
    (ht : t<ws.length) : ∃ w, good (q+2*t) w := by
  induction ws generalizing q t with
  | nil => simp at ht
  | cons w ws ih =>
    change (decide (good q w) && checkPairs (q+2) ws)=true at h
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp h
    cases t with
    | zero => exact ⟨w,by simpa using of_decide_eq_true hw⟩
    | succ t =>
      rw [show q+2*(t+1)=q+2+2*t by omega]
      exact ih hs (by simpa using ht)

private def pairs : List ℕ := [
  133,196,196,197,197,197,197,198,198,198,198,199,199,199,262,262,
  200,200,263,263,263,263,263,264,264,264,264,265,265,265,265,265,
  266,266,266,266,266,267,267,267,267,267,330,268,268,268,268,330,
  331,331,269,269,331,331,332,332,332,332,332,332,333,333,333,333,
  333,333,334,334,334,334,334,334,335,335,335,335,335,335,336,336,
  336,336,336,336,337,337,337,337,337,399,399,399,338,338,338,400,
  400,400,400,400,400,401,401,401,401,401,401,401,402,402,402,402,
  402,402,402,403,403,403,403,403,403,403,404,404,404,404,404,404,
  405,405,405,405,405,405,405,406,406,406,406,406,406,406,407,407,
  407,407,407,407,407,468,408,408,408,408,408,408,469,469,470,470,
  470,409,409,470,470,470,471,471,471,471,471,471,471,471,472,472,
  472,472,472,472,472,473,473,473,473,473,473,473,473,474,474,474,
  474,474,474,474,474,475,475,475,475,475,475,475,475,476,476,476,
  476,476,476,476,476,477,477,477,477,477,477,477,477,478,478,478,
  478,478,478,478,478,479,479,479,479,479,479,479,540,540,540,540,
  480,480,480,480,541,541,541,541,541,541,541,542,542,542,542,542,
  542,542,542,542,543,543,543,543,543,543,543,543,543,544,544,544,
  544,544,544,544,544,544,545,545,545,545,545,545,545,545,545,546,
  546,546,546,546,546,546,546,546,547,547,547,547,547,547,547,547,
  547,548,548,548,548,548,548,548,548,549,549,549,549,549,549,549,
  549,549,550,550,550,550,550,550,550,550,550,551,551,551,551,551,
  551,551,551,551,611,612,552,552,552,552,552,552,552,612,612,613,
  613,613,613,553,553,553,613,613,613,614,614,614,614,614,614,614,
  614,614,614,615,615,615,615,615,615,615,615,615,615,616,616,616,
  616,616,616,616,616,616,616,617,617,617,617,617,617,617,617,617,
  617,618,618,618,618,618,618,618,618,618,619,619,619,619,619,619,
  619,619,619,619,620,620,620,620,620,620,620,620,620,620,621,621,
  621,621,621,621,621,621,621,621,622,622,622,622,622,622,622,622,
  622,622,623,623,623,623,623,623,623,623,623,623,624,624,624,624,
  624,624,624,624,624,624,625,625,625,625,625,625,625,625,625,685,
  685,685,685,685,626,626,626,626,626,686,686,686,686,686,686,686]

set_option maxRecDepth 10000 in
private theorem pairs_valid : checkPairs 33 pairs = true := by decide +kernel

private theorem square_witness {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q) :
    ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ (a-1)^3 ≤ q^2 ∧ (b-1)^3 ≤ q^2 ∧ (c-1)^3 ≤ q^2 ∧
      a*b+c=2*q := by
  by_cases hl : q<1024
  · have ho := hq.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := ho
    have plen : pairs.length = 496 := by decide +kernel
    have hh := checkPairs_sound pairs pairs_valid (t := j-16) (by omega)
    rw [show 33+2*(j-16)=q by omega] at hh
    obtain ⟨w,h⟩ := hh
    let a := 2*(w/64)+1
    let b := 2*(w%64)+1
    let c := 2*q-a*b
    change a*b<2*q ∧ (a-1)^3 ≤ q^2 ∧ (b-1)^3 ≤ q^2 ∧ (c-1)^3 ≤ q^2 at h
    have hab := (show Odd a from ⟨w/64,rfl⟩).mul (show Odd b from ⟨w%64,rfl⟩)
    obtain ⟨t,ht⟩ := hab
    have hc : a*b+c=2*q := by dsimp [c];omega
    exact ⟨a,b,c,⟨w/64,rfl⟩,⟨w%64,rfl⟩,⟨q-(t+1),by omega⟩,h.2.1,h.2.2.1,h.2.2.2,hc⟩
  let h := Nat.sqrt (2*q)
  let a := 2*((h-1)/2)+1
  have hs : h^2 ≤ 2*q := Nat.sqrt_le' _
  have hu : 2*q < (h+1)^2 := Nat.lt_succ_sqrt' _
  have hlow : 40 ≤ h := Nat.le_sqrt'.mpr (by omega)
  have ha : 39 ≤ a ∧ a ≤ h ∧ h ≤ a+1 := by dsimp [a]; omega
  have haodd : Odd a := ⟨(h-1)/2,rfl⟩
  have hasq : a^2 ≤ 2*q := (Nat.pow_le_pow_left ha.2.1 _).trans hs
  have hupp : 2*q < (a+2)^2 := hu.trans_le (Nat.pow_le_pow_left (by omega) _)
  have hb : ∃ b : ℕ, Odd b ∧ b ≤ 2*a ∧ a*b ≤ 2*q ∧ 2*q < a*b+2*a := by
    by_cases h1 : 2*q < a*(a+2)
    · exact ⟨a, haodd, by omega, by simpa [pow_two] using hasq, by nlinarith only [h1]⟩
    by_cases h2 : 2*q < a*(a+4)
    · exact ⟨a+2, haodd.add_even (by decide : Even (2:ℕ)), by omega, by omega, by nlinarith only [h2]⟩
    · exact ⟨a+4, haodd.add_even (by decide : Even (4:ℕ)), by omega, by omega, by nlinarith only [hupp,ha.1]⟩
  obtain ⟨b,hbo,hbs,hab,hgap⟩ := hb
  let c := 2*q-a*b
  have hrel : a*b+c=2*q := by dsimp [c]; omega
  have hco : Odd c := by
    obtain ⟨t,ht⟩ := haodd.mul hbo
    exact ⟨q-(t+1), by omega⟩
  have hcs : c ≤ 2*a := by omega
  have hbd : (2*a)^3 ≤ q^2 := by
    have h1 := Nat.mul_le_mul_right (a^3) (by omega : 32 ≤ a)
    have h2 := Nat.pow_le_pow_left hasq 2
    nlinarith only [h1,h2]
  have bound {v : ℕ} (hv : v ≤ 2*a) : (v-1)^3 ≤ q^2 :=
    (Nat.pow_le_pow_left (by omega : v-1 ≤ 2*a) _).trans hbd
  exact ⟨a,b,c,haodd,hbo,hco,bound (by omega),bound hbs,bound hcs,hrel⟩

private theorem square_failure {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q)
    (he : Even (q^2-1)) (hpass : ∀ a : ℕ, Odd a → (a-1)^3 ≤ q^2 →
      (a:ZMod (q^2))^(q^2-1)=1) : False := by
  obtain ⟨a,b,c,hao,hbo,hco,hac,hbc,hcc,hrel⟩ := square_witness hq h32
  let u := a*b
  let v := u+q*(q-2)
  have huc : u+c=2*q := hrel
  have hp : 2*q < q^2 := by nlinarith only [h32,Nat.mul_le_mul_left q (show 3≤q by omega)]
  have hvc : v+c=q^2 := by
    dsimp [v]
    nlinarith only [huc, congrArg (fun z : ℕ => q*z) (show q-2+2=q by omega)]
  have hu : (u:ZMod (q^2))^(q^2-1)=1 := by
    dsimp [u];rw [Nat.cast_mul,mul_pow,hpass a hao hac,hpass b hbo hbc,one_mul]
  have hv : (v:ZMod (q^2))^(q^2-1)=1 := by
    have hh := congrArg (fun x : ℕ => (x:ZMod (q^2))) hvc
    rw [Nat.cast_add,ZMod.natCast_self] at hh
    rw [eq_neg_of_add_eq_zero_left hh,he.neg_pow,hpass c hco hcc]
  have fixed (x : ℕ) (hx : (x:ZMod (q^2))^(q^2-1)=1) : x^q^2 ≡ x [MOD q^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hpow : (x:ZMod (q^2))^(q^2)=(x:ZMod (q^2))^(q^2-1)*(x:ZMod (q^2)) := by
      rw [←pow_succ,show q^2-1+1=q^2 by omega]
    rw [Nat.cast_pow,hpow,hx,one_mul]
  have congr : u ≡ v [MOD q] := by simp [Nat.ModEq,v,Nat.add_mod]
  have hh := lift_fixed (fixed u hu) (fixed v hv) congr
  obtain ⟨w,hw⟩ := hco
  have eq := hh.eq_of_lt_of_lt (by omega) (by omega)
  have qq : 0 < q*(q-2) := Nat.mul_pos (by omega) (by omega)
  dsimp [v] at eq
  omega


private noncomputable abbrev cutoff (p : ℕ) := ⌊(p : ℝ)^((1:ℝ)/3)/2⌋₊

private theorem in_range {p i : ℕ} (hc : (2*i)^3 ≤ p) : i ≤ cutoff p := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2)]
  have h : ((2:ℝ)*i)^3 ≤ (p:ℝ) := by exact_mod_cast hc
  have he := Real.rpow_inv_natCast_pow (Nat.cast_nonneg p : (0:ℝ) ≤ p) (n := 3) (by norm_num)
  have hz : 0 ≤ (p:ℝ)^((1:ℝ)/3) := Real.rpow_nonneg (by positivity) _
  have he' : ((p:ℝ)^((1:ℝ)/3))^3 = p := by simpa [one_div] using he
  rw [← he'] at h
  nlinarith only [le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hz h]


private theorem bounded_small : ∀ p : Fin 216, 8 ≤ p.val → Odd p.val → ¬p.val.Prime →
    ∀ k : Fin 3, (2*k.val)^3 ≤ p.val → p.val < (2*k.val+2)^3 →
      ∑ i ∈ Finset.Icc 1 k.val, (2*i+1)^(p.val-1)%p.val ≠ k.val := by decide +kernel

private theorem tiny_square : ∀ q : Fin 32, 15 ≤ q.val → q.val.Prime →
    3^(q.val^2-1)%(q.val^2)≠1 := by decide +kernel

theorem failure (p : ℕ) (hp8 : 8 ≤ p) (ho : Odd p) (hnp : ¬p.Prime) :
    ∑ i ∈ Finset.Icc 1 (cutoff p), (2*i+1)^(p-1)%p ≠ cutoff p := by
  intro hs
  let K := cutoff p
  let B := 2*K+1
  have low : (2*K)^3 ≤ p := OMA.R_opg_alexas_conjecture_on_primality_R1.cube_le p
  have high : p < (2*K+2)^3 := by
    by_contra! he
    rw [show 2*K+2=2*(K+1) by omega] at he
    have hh := in_range he
    change K+1 ≤ K at hh
    omega
  have hlarge : 216 ≤ p := by
    by_contra! h
    have hk : K < 3 := by
      by_contra! hx
      have hh := Nat.pow_le_pow_left (by omega : 6 ≤ 2*K) 3
      omega
    exact bounded_small ⟨p,h⟩ hp8 ho hnp ⟨K,hk⟩ low high hs
  have hB : 7 ≤ B := by
    dsimp [B];by_contra! hh
    have := Nat.pow_le_pow_left (by omega : 2*K+2 ≤ 6) 3
    omega
  have hBp : B<p := by
    have hh := Nat.pow_le_pow_left (by omega : 2 ≤ 2*K) 2
    have hh' := Nat.mul_le_mul_left (2*K) hh
    dsimp [B]; nlinarith only [low,hh',show 1 ≤ K by dsimp [B] at hB;omega]
  have hhigh : p < (B+1)^3 := high
  have ht : ∑ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p = K+1 := by
    have hit : Finset.range (K+1) = insert 0 (Finset.Icc 1 K) := by
      ext i
      simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega
    rw [hit, Finset.sum_insert (by simp),hs]
    simp [K,Nat.mod_eq_of_lt (by omega : 1<p),Nat.add_comm]
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have factor_odd {v : ℕ} (hd : v ∣ p) : Odd v := ho.of_dvd_nat hd
  have qodd := factor_odd hqp
  have q3 : 3 ≤ q := by obtain ⟨w,hw⟩ := qodd; have := hq.two_le;omega
  have all : ∀ i ∈ Finset.range (K+1), (2*i+1)^(p-1)%p=1 := by
    by_cases hd : ∃ r : ℕ, r.Prime ∧ r ∣ p ∧ r≠q
    · obtain ⟨r,hr,hrp,hrq⟩ := hd
      have ⟨w,hw⟩ := factor_odd hrp
      exact distinct_all hq hr q3 (by have := hr.two_le; omega) hrq hqp hrp hp8 ht
    · let n := p.primeFactorsList.length
      have heq : p=q^n := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hr hrp => by
        by_contra hh
        exact hd ⟨_,hr,hrp,hh⟩)
      have hn : 0<n := by by_contra! hh; rw [show n=0 by omega,pow_zero] at heq;omega
      exact prime_power_all heq hq q3 hp8 hn hBp ht
  have pass {v a : ℕ} (hd : v ∣ p) (hao : Odd a) (ha : a ≤ B) : (a:ZMod v)^(p-1)=1 := by
    obtain ⟨i,rfl⟩ := hao
    have hi := all i (Finset.mem_range.mpr (by dsimp [B] at ha;omega))
    have hm : (2*i+1)^(p-1) ≡ 1 [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<p)] using hi
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hd)
  have Bq : B<q := by
    by_contra! hh
    have := pass hqp qodd hh
    rw [ZMod.natCast_self,zero_pow (by omega : p-1≠0)] at this
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp (show ((1:ℕ):ZMod q)=0 from by simpa only [Nat.cast_one] using this.symm)
    have := Nat.le_of_dvd (by decide : 0<1) hdiv
    omega
  obtain ⟨r,hpr⟩ := hqp
  have hrd : r ∣ p := ⟨q,by simpa [Nat.mul_comm] using hpr⟩
  have hr1 : 1<r := by
    by_contra! hh
    interval_cases r <;> simp_all
  have qr : q ≤ r := Nat.minFac_le_of_dvd hr1 hrd
  have hr : r.Prime := by
    by_contra hn
    have hrf := Nat.minFac_prime (by omega : r≠1)
    have hrd' := (Nat.minFac_dvd r).trans hrd
    have hqq : q ≤ r.minFac := Nat.minFac_le_of_dvd hrf.one_lt hrd'
    have hsize := Nat.minFac_sq_le_self (by omega : 0<r) hn
    have hr2 := (Nat.pow_le_pow_left hqq 2).trans hsize
    have hb3 := Nat.pow_le_pow_left (by omega : B+1≤q) 3
    have hbound := Nat.mul_le_mul_left q hr2
    nlinarith only [hhigh,hpr,hb3,hbound]
  have exp_even : Even (p-1) := by obtain ⟨t,ht⟩ := ho;exact ⟨t,by omega⟩
  by_cases eq : q=r
  · subst r
    have hpp : p=q^2 := by simpa [pow_two] using hpr
    have h32 : 32 ≤ q := by
      by_contra! h
      have h15 : 15 ≤ q := by
        by_contra! lo
        have hh := Nat.pow_le_pow_left (by omega : q ≤ 14) 2
        omega
      have hm := pass (dvd_refl p) (by decide : Odd (3:ℕ)) (by omega)
      have hm' : ((3:ℕ)^(p-1):ℕ) ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact hm)
      change 3^(p-1)%p=1%p at hm'
      rw [Nat.mod_eq_of_lt (by omega : 1<p),hpp] at hm'
      exact tiny_square ⟨q,h⟩ h15 hq hm'
    apply square_failure hq h32 (hpp ▸ exp_even)
    intro a hao ha
    have hl : a ≤ B := by
      obtain ⟨i,hi⟩ := hao
      have hc : (2*i)^3 ≤ p := by simpa [hi,hpp] using ha
      have hh : i ≤ K := in_range hc
      dsimp [B];omega
    have hv := pass (show q^2 ∣ p by rw [hpp]) hao hl
    simpa [hpp] using hv
  · have b2 : B+2 ≤ q := by
      obtain ⟨v,hv⟩ := qodd
      dsimp [B] at Bq ⊢
      omega
    have rbound : r ≤ B*(B+1) := by
      by_contra! hh
      have hm := Nat.mul_le_mul b2 (show B*(B+1)+1 ≤ r by omega)
      nlinarith only [hm,hpr,hhigh]
    exact semiprime hpr hr (by omega) (by omega) (factor_odd hrd) ⟨K,rfl⟩ hB Bq rbound exp_even
      (fun a ha hae => pass hrd ha hae)

end AlexaOdd

theorem OMA.solution : OMA.R_opg_alexas_conjecture_on_primality_R1.H2 := AlexaOdd.failure
