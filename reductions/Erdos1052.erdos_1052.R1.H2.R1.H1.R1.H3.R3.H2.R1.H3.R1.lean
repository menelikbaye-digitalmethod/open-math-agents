import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat

/-! Odd prime sources of five in even unitary perfect numbers. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R1


private theorem supplier_lift_five {x m : ℕ} (hx : ¬5 ∣ x) (hd : 5 ∣ x+1)
    (hm : Odd m) : (x^m+1).factorization 5 = (x+1).factorization 5 + m.factorization 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp only [Nat.factorization_def _ (by decide : Nat.Prime 5)]
  simpa using (padicValNat.pow_add_pow (p := 5) (x := x) (y := 1) (by decide : Odd 5) hd hx hm)

/-- The two possible sources of five, with their precise multiplicities. -/
theorem supplier_five_split {q e : ℕ} (hq : ¬ 5 ∣ q) (hd : 5 ∣ 1+q^e) :
    (q%5=4 ∧ Odd e ∧ (1+q^e).factorization 5=(q+1).factorization 5+e.factorization 5) ∨
    ((q%5=2 ∨ q%5=3) ∧ e%4=2 ∧ (1+q^e).factorization 5=(q^2+1).factorization 5+e.factorization 5) := by
  have hred : q ≡ q%5 [MOD 5] := (Nat.mod_modEq _ _).symm
  have hq0 : q%5 ≠ 0 := fun h => hq (Nat.dvd_of_mod_eq_zero h)
  have htab : ∀ r : Fin 5, r.val ≠ 0 → r.val^4 ≡ 1 [MOD 5] := by decide
  have hper : q^4 ≡ 1 [MOD 5] := (hred.pow 4).trans (htab ⟨q%5, Nat.mod_lt _ (by decide)⟩ hq0)
  have hpow : q^e ≡ q^(e%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div e 4, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (q^(e%4))).mul (hper.pow (e/4))
  have hlast := (Nat.ModEq.refl 1).add (hpow.trans (hred.pow (e%4)))
  have hsmall := (hlast.dvd_iff dvd_rfl).mp hd
  have cases5 : ∀ r : Fin 5, ∀ t : Fin 4, 5 ∣ 1 + r.val^t.val →
      (r.val = 4 ∧ (t.val = 1 ∨ t.val = 3)) ∨ ((r.val=2 ∨ r.val=3) ∧ t.val=2) := by decide
  rcases cases5 ⟨q%5, Nat.mod_lt _ (by decide)⟩ ⟨e%4, Nat.mod_lt _ (by decide)⟩ hsmall with ⟨hr, ht⟩ | ⟨hr, ht⟩
  · change q%5=4 at hr
    change e%4=1 ∨ e%4=3 at ht
    have hodd : Odd e := ⟨e/2, by omega⟩
    have hq1 : 5 ∣ q+1 := by
      apply ((hred.add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mpr
      rw [hr]
    exact Or.inl ⟨hr, hodd, by simpa [Nat.add_comm 1] using supplier_lift_five hq hq1 hodd⟩
  · change q%5=2 ∨ q%5=3 at hr
    change e%4=2 at ht
    have hq2 : 5 ∣ q^2+1 := by
      apply (((hred.pow 2).add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mpr
      rcases hr with h|h <;> rw [h] <;> decide
    have hq2not : ¬ 5 ∣ q^2 := fun h => hq ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
    have hfac : e.factorization 5 = (e/2).factorization 5 := by
      conv_lhs => rw [show e = 2*(e/2) by omega]
      rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply]
      have hz : (2:ℕ).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    have hodd : Odd (e/2) := ⟨e/4, by omega⟩
    have hval := supplier_lift_five hq2not hq2 hodd
    rw [← pow_mul, show 2*(e/2)=e by omega] at hval
    exact Or.inr ⟨hr, ht, by simpa [hfac,Nat.add_comm 1] using hval⟩

/-- A supplier providing exactly one five has no factor of five in its exponent. -/
theorem supplier_five_exact_one {q e : ℕ} (hq : ¬ 5 ∣ q) (hd : 5 ∣ 1+q^e)
    (hv : (1+q^e).factorization 5=1) :
    ¬ 5 ∣ e ∧ ((q%5=4 ∧ Odd e ∧ (q+1).factorization 5=1) ∨
      ((q%5=2 ∨ q%5=3) ∧ e%4=2 ∧ (q^2+1).factorization 5=1)) := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hd
  have hred : q ≡ q%5 [MOD 5] := (Nat.mod_modEq _ _).symm
  have infer_exact {x : ℕ} (hx : x ≠ 0) (hbase : 5 ∣ x)
      (hsum : (1+q^e).factorization 5 = x.factorization 5 + e.factorization 5) :
      (¬ 5 ∣ e) ∧ x.factorization 5=1 := by
    have hpos := (by decide : Nat.Prime 5).factorization_pos_of_dvd hx hbase
    constructor
    · intro h
      have hh := (by decide : Nat.Prime 5).factorization_pos_of_dvd he h
      omega
    · omega
  rcases supplier_five_split hq hd with ⟨hr, hodd, hval⟩ | ⟨hr, hemod, hval⟩
  · have hb : 5 ∣ q+1 := by
      apply ((hred.add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mpr
      rw [hr]
    obtain ⟨hn, hb⟩ := infer_exact (by omega) hb hval
    exact ⟨hn, Or.inl ⟨hr, hodd, hb⟩⟩
  · have hb : 5 ∣ q^2+1 := by
      apply (((hred.pow 2).add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mpr
      rcases hr with h|h <;> rw [h] <;> decide
    obtain ⟨hn, hb⟩ := infer_exact (by omega) hb hval
    exact ⟨hn, Or.inr ⟨hr, hemod, hb⟩⟩


open Finset

namespace ForcedFive

theorem component_transfer {n p r : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1+x^n.factorization x)) = 2*n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : ¬r ∣ 2)
    (ht : r ∣ 1 + p^n.factorization p) : r ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) hm
  rw [hprod] at hd
  exact (hr.dvd_mul.mp (ht.trans hd)).resolve_left hr2

theorem period_transfer (p modulus period e i : ℕ)
    (hPeriod : p^period ≡ 1 [MOD modulus]) (hrem : e % period = i)
    (hd : modulus ∣ 1 + p^i) : modulus ∣ 1 + p^e := by
  have hpow : p^e ≡ p^(e % period) [MOD modulus] := by
    conv_lhs => rw [← Nat.mod_add_div e period, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (p^(e % period))).mul (hPeriod.pow (e / period))
  rw [hrem] at hpow
  exact (((Nat.ModEq.refl 1).add hpow).dvd_iff dvd_rfl).mpr hd

theorem five_thirteen_cascade {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1+x^n.factorization x)) = 2*n)
    (h5 : 5 ∣ n) (he : n.factorization 5 % 4 = 2) :
    13 ∣ n ∧
    ((n.factorization 13 % 2 = 1 ∧ 7 ∣ n) ∨
     (n.factorization 13 % 4 = 2 ∧ 13^2 ∣ n ∧ 17 ∣ n ∧ 5 ∣ 1+13^n.factorization 13) ∨
     (n.factorization 13 % 4 = 0 ∧ 13^4 ∣ n)) := by
  have get {p r : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : ¬r ∣ 2)
      (ht : r ∣ 1+p^n.factorization p) :=
    component_transfer hn hprod hp hpn hr hr2 ht
  have h13 : 13 ∣ n := get (by decide) h5 (by decide) (by decide)
    (period_transfer 5 13 4 _ 2 (by decide) he (by decide))
  refine ⟨h13, ?_⟩
  have hpos := (by decide : Nat.Prime 13).factorization_pos_of_dvd hn h13
  by_cases hOdd : n.factorization 13 % 2 = 1
  · exact Or.inl ⟨hOdd, get (by decide) h13 (by decide) (by decide)
      (period_transfer 13 7 2 _ 1 (by decide) hOdd (by decide))⟩
  by_cases h2 : n.factorization 13 % 4 = 2
  · refine Or.inr (Or.inl ⟨h2, ?_, ?_, ?_⟩)
    · exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hn).mpr (by omega)
    · exact get (by decide) h13 (by decide) (by decide)
        (period_transfer 13 17 4 _ 2 (by decide) h2 (by decide))
    · exact period_transfer 13 5 4 _ 2 (by decide) h2 (by decide)
  · exact Or.inr (Or.inr ⟨by omega,
      ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

theorem odd_five_forces_three {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1+x^n.factorization x)) = 2*n)
    (h5 : 5 ∣ n) (he : n.factorization 5 % 2 = 1) : 3 ∣ n :=
  component_transfer hn hprod (by decide) h5 (by decide) (by decide)
    (period_transfer 5 3 2 _ 1 (by decide) he (by decide))


theorem square_five_core {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1+x^n.factorization x)) = 2*n)
    (h5 : 5 ∣ n) (he : n.factorization 5 % 4 = 2)
    (huniq : ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      5 ∣ 1+p^n.factorization p → 5 ∣ 1+q^n.factorization q → p=q) :
    13 ∣ n ∧ (7 ∣ n ∨ 13^4 ∣ n ∨ 9 ∣ n ∨ 17^4 ∣ n) := by
  obtain ⟨h13, hcase⟩ := five_thirteen_cascade hn hprod h5 he
  refine ⟨h13, ?_⟩
  rcases hcase with ⟨_, h7⟩ | ⟨_, _, h17, hsup⟩ | ⟨_, h13four⟩
  · exact Or.inl h7
  · right; right
    have hmem13 : 13 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h13, hn⟩⟩
    have hmem17 : 17 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h17, hn⟩⟩
    have hnot : n.factorization 17 % 4 ≠ 2 := by
      intro hres
      have hsup17 := period_transfer 17 5 4 _ 2 (by decide) hres (by decide)
      exact (by decide : (13 : ℕ) ≠ 17) (huniq 13 hmem13 17 hmem17 hsup hsup17)
    by_cases hodd : n.factorization 17 % 2 = 1
    · left
      have h₉ := period_transfer 17 9 2 _ 1 (by decide) hodd (by decide)
      have hall := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x)
        (Nat.mem_primeFactors.mpr ⟨by decide, h17, hn⟩)
      rw [hprod] at hall
      exact (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left (h₉.trans hall)
    · right
      have hpos := (by decide : Nat.Prime 17).factorization_pos_of_dvd hn h17
      exact ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hn).mpr (by omega)
  · exact Or.inr (Or.inl h13four)

end ForcedFive

open Finset


theorem five_supply_balance {n : ℕ} (hn0 : n ≠ 0)
    (hprod : (∏ q ∈ n.primeFactors, (1+q^n.factorization q)) = 2*n)
    (hPos : 0 < n.factorization 2) :
    (1+2^padicValNat 2 n).factorization 5 +
      (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 5) =
        n.factorization 5 := by
  have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hPos.ne', hn0⟩
  have hp0 : (2 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hnz (q : ℕ) (_ : q ∈ n.primeFactors) : 1+q^n.factorization q ≠ 0 := by omega
  have hb : (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization 5) =
      n.factorization 5 := by
    rw [← Nat.factorization_prod_apply hnz, hprod,
      Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn0, Finsupp.add_apply, hp0, zero_add]
  rw [← Finset.insert_erase hm, Finset.sum_insert (by simp : 2 ∉ n.primeFactors.erase 2),
    Nat.factorization_def n Nat.prime_two] at hb
  exact hb

private theorem odd_supply_budget {n : ℕ} (hn0 : n ≠ 0)
    (hprod : (∏ q ∈ n.primeFactors, (1+q^n.factorization q)) = 2*n)
    (hcrit : ∀ a : ℕ, 5^2 ∣ 1+2^a ↔ a % 20 = 10)
    (hMod : padicValNat 2 n % 4 = 2) (hd : 5 ∣ 2 ^ padicValNat 2 n + 1)
    (hRes : padicValNat 2 n % 20 ≠ 10) :
    1 + (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 5)
      = n.factorization 5 := by
  have hp : Nat.Prime 5 := by decide
  have h2pos : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have hb := five_supply_balance hn0 hprod h2pos
  have hd' : 5 ∣ 1+2^padicValNat 2 n := by simpa only [add_comm] using hd
  have hseed1 := hp.factorization_pos_of_dvd (by positivity : 1+2^padicValNat 2 n ≠ 0) hd'
  have hseed2 : ¬ 2 ≤ (1+2^padicValNat 2 n).factorization 5 := by
    intro he
    exact hRes ((hcrit _).mp ((hp.pow_dvd_iff_le_factorization
      (by positivity : 1+2^padicValNat 2 n ≠ 0)).mpr he))
  have hseed : (1+2^padicValNat 2 n).factorization 5 = 1 := by omega
  simpa only [hseed] using hb

private theorem small_supplier_count (T : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ q ∈ T, f q ≤ 1) :
    (∑ q ∈ T, f q) = (T.filter (fun q => 0 < f q)).card := by
  calc
    _ = ∑ q ∈ T, (if 0 < f q then 1 else 0) := by
      apply sum_congr rfl
      intro q hq
      have := h q hq
      split <;> omega
    _ = _ := by simp

private theorem five_supplier_not_multiple {q e : ℕ} (h : 5 ∣ 1 + q^e) : ¬5 ∣ q := by
  intro hd
  cases e with
  | zero => norm_num at h
  | succ k =>
    have ht : 5 ∣ q^(k+1) := hd.trans (dvd_pow_self _ (by omega))
    exact (by decide : ¬5 ∣ 1) ((Nat.dvd_add_left ht).mp h)

private theorem unique_of_unit_sum {T : Finset ℕ} {f : ℕ → ℕ} {q : ℕ} (hq : q ∈ T)
    (hw : 0 < f q) (hs : ∑ z ∈ T, f z = 1) :
    f q = 1 ∧ ∀ r ∈ T, r ≠ q → f r = 0 := by
  have he := Finset.sum_erase_add T f hq
  have hv : (∑ r ∈ T.erase q, f r) = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro r hr hne
  have hmem := Finset.mem_erase.mpr ⟨hne,hr⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hmem
  omega


/-- A unitary perfect number with exactly two factors of five and a five in
its even successor has at most one odd successor divisible by five.
In particular it contains a specific odd prime-power core. -/
theorem square_five_unitary_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 5 = 2) (hd : 5 ∣ 1+2^padicValNat 2 n) :
    (∀ p ∈ n.primeFactors.erase 2, ∀ r ∈ n.primeFactors.erase 2,
      5 ∣ 1+p^n.factorization p → 5 ∣ 1+r^n.factorization r → p = r) ∧
    13 ∣ n ∧ (7 ∣ n ∨ 13^4 ∣ n ∨ 9 ∣ n ∨ 17^4 ∣ n) := by
  have hp : Nat.Prime 5 := by decide
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpos : 0 < padicValNat 2 n := by
    by_contra! hx
    have hh : padicValNat 2 n = 0 := by omega
    rw [hh] at hd
    norm_num at hd
  have h5 : 5 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hb := five_supply_balance hn.2.ne' hprod (by rwa [Nat.factorization_def n Nat.prime_two])
  rw [he] at hb
  have hseed := hp.factorization_pos_of_dvd (by positivity : 1+2^padicValNat 2 n ≠ 0) hd
  have uniq : ∀ p ∈ n.primeFactors.erase 2, ∀ r ∈ n.primeFactors.erase 2,
      5 ∣ 1+p^n.factorization p → 5 ∣ 1+r^n.factorization r → p = r := by
    intro p hp' r hr hpd hrd
    have wp := hp.factorization_pos_of_dvd (by positivity : 1+p^n.factorization p ≠ 0) hpd
    have wr := hp.factorization_pos_of_dvd (by positivity : 1+r^n.factorization r ≠ 0) hrd
    have hw := Finset.single_le_sum (f := fun z => (1+z^n.factorization z).factorization 5)
      (fun _ _ => Nat.zero_le _) hp'
    have hsum : (∑ z ∈ n.primeFactors.erase 2, (1+z^n.factorization z).factorization 5) = 1 := by omega
    have key := (unique_of_unit_sum hp' wp hsum).2
    by_contra hne
    have := key r hr (Ne.symm hne)
    omega
  exact ⟨uniq,ForcedFive.square_five_core hn.2.ne' hprod h5 (by omega) uniq⟩


open Finset

theorem forced_half_component {n p m u : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2*n)
    (hp : p.Prime) (hop : Odd p) (hpn : p ∣ n) (hu : Odd u) (he : n.factorization p = m*u) :
    (p^m+1)/2 ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hcomp := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hm
  rw [hprod, he, pow_mul, Nat.add_comm 1] at hcomp
  have hd : p^m+1 ∣ (p^m)^u+1 := by simpa using hu.nat_add_dvd_pow_add_pow (p^m) 1
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [Nat.two_mul_div_two_of_even (hop.pow.add_odd (by decide : Odd (1:ℕ)))]
  exact hd.trans hcomp

theorem forced_five_order_prime {n t u : ℕ} (hn : n ≠ 0)
    (hprod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2*n)
    (h5 : 5 ∣ n) (hu : Odd u) (he : n.factorization 5 = 2^t*u) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ∣ (5^(2^t)+1)/2 ∧ 2^(t+1) ∣ r-1 := by
  let a : ℕ := 5^(2^t)
  have h1 : (5 : ℕ) ≡ 1 [MOD 4] := by decide
  have hmod : a % 4 = 1 := by simpa [a, Nat.ModEq] using (h1.pow (2^t))
  have hlarge : 5 ≤ a := by
    exact Nat.le_self_pow (by positivity) _
  obtain ⟨r,hr,hdiv⟩ := Nat.exists_prime_and_dvd (show (a+1)/2 ≠ 1 by omega)
  have hnot : r ≠ 2 := by rintro rfl; omega
  have hdouble : 2*((a+1)/2) = a+1 := by omega
  have hrdiv : r ∣ a+1 := hdouble ▸ (dvd_mul_of_dvd_right hdiv 2)
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hnot (show r ∣ 5^(2^t)+1 from hrdiv)
  refine ⟨r,hr,hdiv.trans (forced_half_component hn hprod (by decide : Nat.Prime 5)
    (by decide : Odd (5:ℕ)) h5 hu he), hdiv, k, ?_⟩
  rw [hk, Nat.add_sub_cancel, Nat.mul_comm]

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    n.factorization 5 = 2 → 13 ∣ n →
    (7 ∣ n ∨ 13^4 ∣ n ∨ 9 ∣ n ∨ 17^4 ∣ n) →
    (∃ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 5 = 1 ∧
      (∀ r ∈ n.primeFactors.erase 2, r ≠ q → ¬5 ∣ 1+r^n.factorization r) ∧
      ¬5 ∣ n.factorization q ∧
      ((q%5=4 ∧ Odd (n.factorization q) ∧ (q+1).factorization 5=1) ∨
       ((q%5=2 ∨ q%5=3) ∧ n.factorization q%4=2 ∧ (q^2+1).factorization 5=1))) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    3 ≤ n.factorization 5 →
    (∃ q ∈ n.primeFactors.erase 2, 25 ∣ 1+q^n.factorization q) →
    (∀ t u : ℕ, Odd u → n.factorization 5 = 2^t*u →
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ∣ (5^(2^t)+1)/2 ∧ 2^(t+1) ∣ r-1) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    5^2 ∣ n → padicValNat 2 n % 20 ≠ 10 →
    3 ≤ n.factorization 5 →
    (∀ q ∈ n.primeFactors.erase 2, ¬25 ∣ 1+q^n.factorization q) →
    1+((n.primeFactors.erase 2).filter (fun q => 5 ∣ 1+q^n.factorization q)).card
      = n.factorization 5 →
    (∀ t u : ℕ, Odd u → n.factorization 5 = 2^t*u →
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ∣ (5^(2^t)+1)/2 ∧ 2^(t+1) ∣ r-1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  rintro ⟨A1,h1⟩ ⟨A2,h2⟩ ⟨A3,h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hSize hBad hMod hLedger hSeed hFive hNo3 hCong hSquare hRes hWitness
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hp : Nat.Prime 5 := by decide
  have hpos (q : ℕ) : 1+q^n.factorization q ≠ 0 := by omega
  let T := n.primeFactors.erase 2
  let w := fun q : ℕ => (1+q^n.factorization q).factorization 5
  have hbudget : 1 + (∑ q ∈ T, w q) = n.factorization 5 :=
    odd_supply_budget hn.2.ne' hprod OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1.five_square_in_seed_iff hMod hSeed hRes
  have hb := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hSquare
  have hright (q : ℕ) (hQ : 5 ∣ 1+q^n.factorization q) : 0 < w q :=
    hp.factorization_pos_of_dvd (hpos q) hQ
  have ho (t u : ℕ) (hu : Odd u) (he : n.factorization 5 = 2^t*u) :=
    forced_five_order_prime hn.2.ne' hprod hFive hu he
  by_cases hHeavy : ∃ q ∈ T, 25 ∣ 1+q^n.factorization q
  · obtain ⟨q,hq,h25⟩ := hHeavy
    have hw : 2 ≤ w q := (hp.pow_dvd_iff_le_factorization (hpos q)).mp h25
    have hs := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hq
    exact (h2 n hn S hS hSize hBad hMod hLedger hSeed hFive hNo3 hCong hSquare hRes
      (by omega) ⟨q,hq,h25⟩ ho).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hNoHeavy : ∀ q ∈ T, ¬25 ∣ 1+q^n.factorization q := by simpa using hHeavy
  by_cases he : n.factorization 5 = 2
  · obtain ⟨q,hq,_,hd⟩ := hWitness
    have hs : (∑ q ∈ T, w q) = 1 := by omega
    obtain ⟨hq1,honly⟩ := unique_of_unit_sum (T := T) (f := w) hq (hright q hd) hs
    have hall : ∀ r ∈ T, r ≠ q → ¬5 ∣ 1+r^n.factorization r := by
      intro r hr hne hd'
      have hz := honly r hr hne
      have hh := hright r hd'
      omega
    obtain ⟨_,h13,hcore⟩ := square_five_unitary_core hn he (by simpa only [add_comm] using hSeed)
    have hcert := supplier_five_exact_one (five_supplier_not_multiple hd) hd hq1
    exact (h1 n hn S hS hSize hBad hMod hLedger hSeed hFive hNo3 hCong hSquare hRes he h13
      hcore ⟨q,hq,hq1,hall,hcert⟩).trans (le_max_left _ _)
  · have hsmall : ∀ q ∈ T, w q ≤ 1 := by
      intro q hq
      by_contra! hlarge
      exact hNoHeavy q hq ((hp.pow_dvd_iff_le_factorization (hpos q)).mpr hlarge)
    have hfilter : T.filter (fun q => 0 < w q) =
        T.filter (fun q => 5 ∣ 1+q^n.factorization q) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq,hv⟩
        exact ⟨hq,Nat.dvd_of_factorization_pos hv.ne'⟩
      · rintro ⟨hq,hd⟩
        exact ⟨hq,hright q hd⟩
    rw [small_supplier_count T w hsmall, hfilter] at hbudget
    exact (h3 n hn S hS hSize hBad hMod hLedger hSeed hFive hNo3 hCong hSquare hRes
      (by omega) hNoHeavy hbudget ho).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R1
