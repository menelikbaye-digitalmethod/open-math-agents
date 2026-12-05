import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

-- Credit: @NHLOCAL
-- The terminal support argument and the dyadic cost used here build on
-- the parent reduction by @drdedge in PR 44007.
-- Separate residual terminals by their contribution from the binary seed.
-- Removing the entire 3-part of its exponent preserves these prime divisors.
-- For an exponent with 3-free part at most 64 the binary contribution is at
-- most two, with a pair determined by that 3-free part modulo four.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3 (even_seed_smooth_terminal smooth_seed_exact_cost three_pow_at_two two_three_shape)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)

def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1)
    let e := n.factorization 3
    let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧
      p ∣ 3^e+1))
    let a := n.factorization 2
    (R.filter (fun p => ¬p ∣ 2^a+1 ∧ ¬(e.factorization 2 = 2 ∧ p ∣ 3^e+1))).card ≤ L

def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1)
    let e := n.factorization 3
    let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧
      p ∣ 3^e+1))
    let a := n.factorization 2
    64 < ordCompl[3] a →
    (R.filter (fun p => p % 3 = 2 ∧ p ∣ 2^(ordCompl[3] a)+1 ∧
      (Odd a → p+1 = 4*3^(p+1).factorization 3))).card ≤ L


theorem no_ternary_terminal_at_two {p e : ℕ}
    (pr : p.Prime) (hp : 3 < p) (epos : 0 < e)
    (smooth : p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3)
    (hs : e.factorization 2 = 2) (hd : p ∣ 3^e+1) : False := by
  letI : Fact p.Prime := ⟨pr⟩
  have he : Even e := even_iff_two_dvd.mpr
    (Nat.dvd_of_factorization_pos (by omega : e.factorization 2 ≠ 0))
  have form := even_seed_smooth_terminal pr hp he hd smooth
  let j := (p+1).factorization 3
  have hj : 0 < j := by
    by_contra! h
    have zero : (p+1).factorization 3 = 0 := Nat.eq_zero_of_le_zero h
    rw [zero] at form
    norm_num at form
    omega
  have cost := smooth_seed_exact_cost p j e hp hj form he epos hd
  have hv : padicValNat 2 (3^j-1) = 2 := by
    rwa [← cost, ← Nat.factorization_def e Nat.prime_two]
  have nz : 3^j-1 ≠ 0 := by
    have gp := Nat.one_lt_pow hj.ne' (by decide : 1 < 3)
    omega
  have f2 : (3^j-1).factorization 2 = 2 := by
    rwa [Nat.factorization_def _ Nat.prime_two]
  have four : 4 ∣ 3^j-1 := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr
    (show 2 ≤ (3^j-1).factorization 2 by omega)
  have eight := (three_pow_at_two four).2
  have three := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    (show 2^3 ∣ 3^j-1 from eight)
  omega

theorem terminal_shape {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : 500 < n.factorization 3) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
    ∀ p ∈ T, p.Prime ∧ 3 < p ∧ p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2 ≤ n.factorization r := fun h =>
      h3 ((kernel r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3pf := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  have f := facts hP prime_dvd_three_pow E
  intro P T p ht
  obtain ⟨hm,terminal⟩ := Finset.mem_filter.mp ht
  have pr := (hP p hm).1
  have ne2 := (hP p hm).2
  have ne3 : p ≠ 3 := fun eq => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton.mpr eq)
  refine ⟨pr,by have := pr.two_le; omega,two_three_shape (Nat.succ_ne_zero p) ?_⟩
  intro q qp divis
  by_cases q2 : q=2
  · exact Or.inl q2
  by_cases q3 : q=3
  · exact Or.inr q3
  exact (terminal q (f.1 q qp q2 (by simpa using q3) p hm divis) divis).elim

theorem neg_power {p a : ℕ} (h : p ∣ 2^a+1) : (2 : ZMod p)^a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem odd_source_mod_eight {p a : ℕ} [Fact p.Prime] (hp : 3 < p)
    (ha : Odd a) (h : p ∣ 2^a+1) : p%8 = 1 ∨ p%8 = 3 := by
  apply (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp
  obtain ⟨k,hk⟩ := ha
  refine ⟨(2 : ZMod p)^(k+1), ?_⟩
  have hn := neg_power h
  rw [← pow_add, show k+1+(k+1)=a+1 by omega, pow_succ, hn]
  ring

theorem shrink_three (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (x : ZMod p)
    (hx : x^3 = -1) : x = -1 := by
  have hc : (-x)^3 = 1 := by rw [show (-x)^3 = -(x^3) by ring, hx]; ring
  have h0 : -x ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  have hf := ZMod.pow_card_sub_one_eq_one h0
  have hshape : p-1 = 3*(p/3)+1 := by omega
  rw [hshape, pow_succ, pow_mul, hc, one_pow, one_mul] at hf
  linear_combination -hf

theorem strip_three_power (p k b : ℕ) [Fact p.Prime] (hp : p%3=2)
    (h : p ∣ 2^(3^k*b)+1) : p ∣ 2^b+1 := by
  have peel (k : ℕ) {x : ZMod p} (hx : x^(3^k) = -1) : x = -1 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, pow_mul] at hx
      exact ih (shrink_three p hp _ hx)
  have hz := neg_power h
  rw [Nat.mul_comm (3^k) b, pow_mul] at hz
  have neg := peel k hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [neg, neg_add_cancel]

theorem strip_three_cofactor {p a : ℕ} [Fact p.Prime] (hp : p%3=2)
    (h : p ∣ 2^a+1) : p ∣ 2^(ordCompl[3] a)+1 := by
  apply strip_three_power p (a.factorization 3) _ hp
  change p ∣ 2^(ordProj[3] a * ordCompl[3] a)+1
  rwa [Nat.ordProj_mul_ordCompl_eq_self]

theorem no_mersenne_binary {p a u : ℕ} (pr : p.Prime) (hp : 3 < p)
    (form : p+1=2^u) (hd : p ∣ 2^a+1) : False := by
  letI : Fact p.Prime := ⟨pr⟩
  have un : u ≠ 1 := by rintro rfl; norm_num at form; omega
  have un2 : u ≠ 2 := by rintro rfl; norm_num at form; omega
  have up := (Nat.prime_of_pow_sub_one_prime (a := 2) un
    (show (2^u-1).Prime from (by rwa [show 2^u-1=p by omega]))).2
  have one : (2 : ZMod p)^u = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) form.symm
    simpa using h
  have neg := neg_power hd
  have eq : (1 : ZMod p) = -1 := by
    calc
      (1 : ZMod p) = ((2 : ZMod p)^u)^a := by rw [one, one_pow]
      _ = ((2 : ZMod p)^a)^u := by rw [←pow_mul, ←pow_mul, Nat.mul_comm u a]
      _ = -1 := by rw [neg, (up.odd_of_ne_two un2).neg_one_pow]
  have two : (2 : ZMod p) = 0 := by linear_combination eq
  have dv := (ZMod.natCast_eq_zero_iff 2 p).mp two
  have := Nat.le_of_dvd (by decide : 0 < 2) dv
  omega

theorem exclude_single_two {p a v : ℕ} (pr : p.Prime) (hp : 3 < p)
    (form : p+1=2*3^v) (hv : 0<v) (ha : Odd a) (hd : p ∣ 2^a+1) : False := by
  letI : Fact p.Prime := ⟨pr⟩
  have hmod := odd_source_mod_eight hp ha hd
  by_cases ev : Even v
  · have inv : (2 : ZMod p)*3^v=1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) form.symm
      simpa using h
    have hneg := neg_power hd
    have hvneg : (3 : ZMod p)^(v*a) = -1 := by
      have hh := congrArg (fun x : ZMod p => x^a) inv
      rw [mul_pow, hneg, one_pow, ← pow_mul] at hh
      linear_combination -hh
    have dvd : p ∣ 3^(v*a)+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hvneg, neg_add_cancel]
    have cost := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.smooth_seed_exact_cost
      p v (v*a) hp hv form (ev.mul_right _) (Nat.mul_pos hv ha.pos) dvd
    have ha0 := padicValNat.eq_zero_of_not_dvd
      (fun h : 2 ∣ a => (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h))
    rw [padicValNat.mul hv.ne' ha.pos.ne', ha0, add_zero] at cost
    have lte := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hv.ne' ev
    have h2 : padicValNat 2 2 = 1 := padicValNat_self
    have h4 : padicValNat 2 4 = 2 := by simpa using padicValNat.prime_pow (p := 2) 2
    change padicValNat 2 (3^v-1)+1=padicValNat 2 4+padicValNat 2 2+padicValNat 2 v at lte
    omega
  · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp ev
    have h4 : 3^v ≡ 3 [MOD 4] := by
      rw [hk, pow_add, pow_mul]
      simpa using ((show (3 : ℕ)^2 ≡ 1 [MOD 4] by decide).pow k).mul_right 3
    change 3^v % 4 = 3 at h4
    omega

theorem binary_structure {p a u v : ℕ} (pr : p.Prime) (hp : 3 < p)
    (smooth : p+1=2^u*3^v) (hd : p ∣ 2^a+1) :
    p % 3 = 2 ∧ p ∣ 2^(ordCompl[3] a)+1 ∧ (Odd a → p+1=4*3^v) := by
  letI : Fact p.Prime := ⟨pr⟩
  have hv : v ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at smooth
    exact no_mersenne_binary pr hp smooth hd
  have div : 3 ∣ p+1 := smooth ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hv) _
  have mod3 : p % 3 = 2 := by omega
  refine ⟨mod3, strip_three_cofactor mod3 hd, ?_⟩
  intro ha
  have mods := odd_source_mod_eight hp ha hd
  have u3 : u < 3 := by
    by_contra! hu
    have dv8 := (pow_dvd_pow 2 hu).trans (dvd_mul_right (2^u) (3^v))
    rw [← smooth] at dv8
    change 8 ∣ p+1 at dv8
    omega
  have u0 : u ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at smooth
    have odd : Odd ((3:ℕ)^v) := (show Odd (3:ℕ) by decide).pow
    have oddp := pr.odd_of_ne_two (show p≠2 by omega)
    rw [← smooth] at odd
    exact (Nat.not_even_iff_odd.mpr odd) (by obtain ⟨k,hk⟩ := oddp; exact ⟨k+1,by omega⟩)
  have u1 : u ≠ 1 := by
    rintro rfl
    simp only [pow_one] at smooth
    exact exclude_single_two pr hp smooth (Nat.pos_of_ne_zero hv) ha hd
  simpa only [show u=2 by omega, show (2:ℕ)^2=4 by decide] using smooth

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bounded_binary_table : ∀ b : Fin 65, ∀ i : Fin 41, 0 < i.val →
    ∀ c : Fin 2, ((2+2*c.val)*3^i.val-1) ∣ 2^b.val+1 →
    let p := (2+2*c.val)*3^i.val-1
    if b.val%4=2 then (p=5 ∨ p=53) else if b.val%2=0 then (p=17 ∨ p=17)
    else (p=11 ∨ p=107) := by
  decide +kernel

theorem small_binary_pair {p a u v : ℕ} (pr : p.Prime) (hp : 3<p)
    (form : p+1=2^u*3^v) (hd : p ∣ 2^a+1) (hb : ordCompl[3] a ≤ 64) :
    p ∈ (if (ordCompl[3] a)%4=2 then ({5,53}:Finset ℕ)
      else if (ordCompl[3] a)%2=0 then {17,17} else {11,107}) := by
  letI : Fact p.Prime := ⟨pr⟩
  let b := ordCompl[3] a
  obtain ⟨_,hstrip,hodd⟩ := binary_structure pr hp form hd
  change p ∣ 2^b+1 at hstrip
  have hv : v ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at form
    exact no_mersenne_binary pr hp form hd
  have shape : ∃ c : Fin 2, p+1=(2+2*c.val)*3^v := by
    by_cases odd : Odd a
    · exact ⟨1, hodd odd⟩
    obtain ⟨k,hk⟩ := (Nat.even_or_odd a).resolve_right odd
    have neg := neg_power hd
    have sq : ((2:ZMod p)^k)^2 = -1 := by
      rw [← pow_mul, show k*2=a by omega]
      exact neg
    have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
    have u2 : u<2 := by
      by_contra! hu
      have hh := (pow_dvd_pow 2 hu).trans (dvd_mul_right (2^u) (3^v))
      rw [← form] at hh
      change 4 ∣ p+1 at hh
      omega
    have u0 : u ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at form
      have od : Odd ((3:ℕ)^v) := (show Odd (3:ℕ) by decide).pow
      rw [← form] at od
      obtain ⟨i,hi⟩ := pr.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := od
      omega
    refine ⟨0, ?_⟩
    change p+1=2*3^v
    simpa only [show u=1 by omega, pow_one] using form
  obtain ⟨c, hc⟩ := shape
  have r := Nat.le_of_dvd (Nat.succ_pos _) hstrip
  have top := Nat.pow_le_pow_right (by decide : 0<2) hb
  have hV : v<41 := by
    by_contra! hg
    have low := Nat.pow_le_pow_right (by decide : 0<3) hg
    change (3:ℕ)^41 ≤ 3^v at low
    have twice : 2*3^v ≤ p+1 := hc ▸ Nat.mul_le_mul_right _ (show 2 ≤ 2+2*c.val by omega)
    change p ≤ 2^b+1 at r
    change 2^b ≤ (2:ℕ)^64 at top
    norm_num at low top
    omega
  have eq : (2+2*c.val)*3^v-1=p := by omega
  have tab := bounded_binary_table ⟨b,by omega⟩ ⟨v,hV⟩ (Nat.pos_of_ne_zero hv) c (by simpa only [eq] using hstrip)
  change (if b%4=2 then ((2+2*c.val)*3^v-1=5 ∨ (2+2*c.val)*3^v-1=53)
    else if b%2=0 then ((2+2*c.val)*3^v-1=17 ∨ (2+2*c.val)*3^v-1=17)
    else ((2+2*c.val)*3^v-1=11 ∨ (2+2*c.val)*3^v-1=107)) at tab
  rw [eq] at tab
  change p ∈ (if b%4=2 then ({5,53}:Finset ℕ) else if b%2=0 then {17,17} else {11,107})
  split_ifs at tab ⊢ <;> simpa only [Finset.mem_insert, Finset.mem_singleton] using tab

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨L,hL⟩ ⟨M,hM⟩
  refine ⟨L+max M 2,?_⟩
  intro n hn kernel he
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
  let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
  let e := n.factorization 3
  let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧ p ∣ 3^e+1))
  let a := n.factorization 2
  let bin := fun p : ℕ => p ∣ 2^a+1
  let I := R.filter bin
  let J := R.filter (fun p => ¬bin p)
  change R.card ≤ L+max M 2
  have tr (p) (hp : p ∈ R) := terminal_shape hn kernel he p (Finset.mem_filter.mp hp).1
  have non : J.card ≤ L := by
    refine (Finset.card_le_card ?_).trans (hL n hn kernel he)
    intro p hp
    obtain ⟨hr,nb⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hr,nb,?_⟩
    rintro ⟨s,divis⟩
    obtain ⟨pr,hp,sm⟩ := tr p hr
    exact no_ternary_terminal_at_two pr hp (show 0 < e by dsimp [e]; omega) sm s divis
  have binary (p) (hp : p ∈ I) :
      p%3=2 ∧ p ∣ 2^(ordCompl[3] a)+1 ∧ (Odd a → p+1=4*3^(p+1).factorization 3) := by
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,hp,sm⟩ := tr p hr
    exact binary_structure pr hp sm hd
  have incoming : I.card ≤ max M 2 := by
    by_cases big : 64 < ordCompl[3] a
    · refine ((Finset.card_le_card ?_).trans (hM n hn kernel he big)).trans (le_max_left _ _)
      intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,binary p hp⟩
    · let b := ordCompl[3] a
      let G : Finset ℕ := if b%4=2 then {5,53} else if b%2=0 then {17,17} else {11,107}
      have cap : G.card ≤ 2 := by
        dsimp only [G]
        split
        · decide
        · split <;> decide
      have sub : I ⊆ G := by
        intro p hp
        obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨pr,hbig,sm⟩ := tr p hr
        exact small_binary_pair pr hbig sm hd (by omega)
      exact ((Finset.card_le_card sub).trans cap).trans (le_max_right _ _)
  have split : I.card + J.card = R.card := Finset.card_filter_add_card_filter_not (s:=R) bin
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1
