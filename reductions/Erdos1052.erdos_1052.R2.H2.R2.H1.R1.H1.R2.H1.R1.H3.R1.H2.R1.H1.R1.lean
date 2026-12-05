import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Following the recurring-divisor bound of the parent reduction, strip
each odd shifted half by its gcd with the fixed bound. The remaining
coprime cofactors have escaping least prime factors. After fixing the two
gcds, either both cofactors are prime or a cofactor splits into two
escaping factors. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H1_R1
open Finset Filter Topology Classical

/-- Both marked primes are fixed linear forms in escaping prime cofactors. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    ∀ g h : ℕ, (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        let C := ∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))
        g ∣ C ∧ h ∣ C) →
    (∀ n, 2^(a n)+1=p n*r n ∧ ∃u : ℕ, a n=2^u) →
    ∀ X Y : ℕ → ℕ, (∀ n, p n+1=2*g*X n ∧ r n+1=2*h*Y n ∧ (X n).Coprime (Y n)) →
    Tendsto (fun n => (X n).minFac) atTop atTop → Tendsto (fun n => (Y n).minFac) atTop atTop →
    (∀ n, (X n).Prime ∧ (Y n).Prime) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- One shifted half has two independently unbounded factors after removing its fixed gcd. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    ∀ g h : ℕ, (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        let C := ∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))
        g ∣ C ∧ h ∣ C) →
    (∀ n, 2^(a n)+1=p n*r n ∧ ∃u : ℕ, a n=2^u) →
    ∀ X Y : ℕ → ℕ, (∀ n, p n+1=2*g*X n ∧ r n+1=2*h*Y n ∧ (X n).Coprime (Y n)) →
    Tendsto (fun n => (X n).minFac) atTop atTop → Tendsto (fun n => (Y n).minFac) atTop atTop →
    ∀ s t : ℕ → ℕ, Tendsto s atTop atTop →
    (∀ n, (s n).Prime ∧ s n ≤ t n ∧ (s n*t n=X n ∨ s n*t n=Y n)) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

section Proof


/-- An odd prime dividing a power of two plus one with even exponent is
one modulo four, since minus one is a square in its residue field. -/
private lemma divisor_mod_four {a q : ℕ} (ha : Even a) (hq : q.Prime)
    (hodd : q ≠ 2) (divides : q ∣ 2^a+1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  push_cast at zero
  obtain ⟨k, hk⟩ := ha
  have square : ((2:ZMod q)^k)^2 = -(1:ZMod q)^2 := by
    rw [pow_two, ← pow_add, ← hk]
    linear_combination zero
  have not_three := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero square
  have odd_q := Nat.odd_iff.mp (hq.odd_of_ne_two hodd)
  omega

/-- A Fermat semiprime has both factors one modulo four. The two shifted
halves are odd, and their only possible shared prime divisor would be two. -/
private lemma semiprime_mod_four {a u p r : ℕ} (exponent : a = 2^u) (ha : 5 ≤ a)
    (product : p*r = 2^a+1) (pp : p.Prime) (rp : r.Prime)
    (hp : 3 < p) (hr : 3 < r) :
    p % 4 = 1 ∧ r % 4 = 1 ∧
      ∃ P R : ℕ, p+1 = 2*P ∧ r+1 = 2*R ∧ Odd P ∧ Odd R ∧ P.Coprime R := by
  have ea : Even a := by
    subst a
    cases u with
    | zero => simp at ha
    | succ u =>
      refine ⟨2^u, ?_⟩
      rw [pow_succ]
      omega
  have pm := divisor_mod_four ea pp (by omega) (product ▸ dvd_mul_right p r)
  have rm := divisor_mod_four ea rp (by omega) (product ▸ dvd_mul_left r p)
  let P := (p+1)/2
  let R := (r+1)/2
  have p_shift : p+1 = 2*P := by dsimp [P]; omega
  have r_shift : r+1 = 2*R := by dsimp [R]; omega
  have p_odd : Odd P := Nat.odd_iff.mpr (by dsimp [P]; omega)
  have r_odd : Odd R := Nat.odd_iff.mpr (by dsimp [R]; omega)
  refine ⟨pm, rm, P, R, p_shift, r_shift, p_odd, r_odd, ?_⟩
  apply Nat.coprime_of_dvd
  intro t tp tP tR
  have dp : t ∣ p+1 := tP.trans (p_shift ▸ dvd_mul_left P 2)
  have dr : t ∣ r+1 := tR.trans (r_shift ▸ dvd_mul_left R 2)
  have dt : t ∣ (p+1)*(r+1) := dp.trans (dvd_mul_right _ _)
  have shift_product : (p+1)*(r+1) = 2^a+((p+1)+(r+1)) := by nlinarith only [product]
  rw [shift_product] at dt
  have dt2 := Nat.dvd_sub dt (dvd_add dp dr)
  rw [Nat.add_sub_cancel] at dt2
  have t_eq : t = 2 := (Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow dt2)
  subst t
  have mod_zero := Nat.dvd_iff_mod_eq_zero.mp tP
  omega



/-- Removing the gcd with the recurrent-divisor bound leaves a cofactor
whose least prime factor tends to infinity. -/
private lemma rough_quotient {C : ℕ} (hc : 0 < C) (m : ℕ → ℕ)
    (odd : ∀ n, Odd (m n)) (grow : Tendsto m atTop atTop)
    (cap : ∀ d : ℕ, Odd d → (∃ᶠ n in atTop, d ∣ m n) → d ∣ C) :
    let X n := m n / (m n).gcd C
    Tendsto X atTop atTop ∧ Tendsto (fun n => (X n).minFac) atTop atTop := by
  let G n := (m n).gcd C
  let X n := m n / G n
  have gf n : G n ∣ m n := Nat.gcd_dvd_left .. 
  have gc n : G n ∣ C := Nat.gcd_dvd_right ..
  have gp n : 0 < G n := Nat.pos_of_dvd_of_pos (gc n) hc
  have decomp n : G n * X n = m n := Nat.mul_div_cancel' (gf n)
  have lift : Tendsto X atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [grow.eventually_ge_atTop (C*k)] with n hn
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h (gp n)
    have hle := Nat.mul_le_mul_right k (Nat.le_of_dvd hc (gc n))
    rw [←decomp n] at hn
    omega
  refine ⟨lift, tendsto_atTop.mpr fun k => ?_⟩
  have avoid : ∀ᶠ n in atTop, ∀ d ∈ range (C*k+1), d ∣ m n → d ∣ C := by
    apply (eventually_all_finset _).mpr
    intro d hd
    by_contra! h
    have hit : ∃ᶠ n in atTop, d ∣ m n ∧ ¬ d ∣ C := by simpa [Filter.Frequently] using h
    obtain ⟨n,hn,hbad⟩ := hit.exists
    exact hbad (cap d ((odd n).of_dvd_nat hn) (hit.mono fun _ hh => hh.1))
  filter_upwards [avoid,lift.eventually_gt_atTop 1] with n hn big
  change k ≤ (X n).minFac
  by_contra! h
  let t := (X n).minFac
  have prime : t.Prime := Nat.minFac_prime (by omega)
  have dvd : G n * t ∣ m n := decomp n ▸ Nat.mul_dvd_mul_left _ (Nat.minFac_dvd _)
  have small : G n * t ≤ C*k := Nat.mul_le_mul (Nat.le_of_dvd hc (gc n)) h.le
  have bad := Nat.dvd_gcd dvd (hn _ (mem_range.mpr (Nat.lt_succ_of_le small)) dvd)
  have bound := Nat.le_of_dvd (gp n) bad
  have strict : G n < G n*t := by simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (gp n)
  exact (Nat.not_lt_of_ge bound) strict

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro primes split c a S p r L co kernel sample stable gain deficit rays shape escape
  obtain ⟨I,D,Q,e,card,cover,out,dis,edge,cap⟩ := rays
  let C := ∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))
  have hc : 0<C := prod_pos fun t ht => pow_pos (mem_filter.mp ht).2.pos _
  have halves n : ∃ U V : ℕ, p n+1=2*U ∧ r n+1=2*V ∧ Odd U ∧ Odd V ∧ U.Coprime V := by
    obtain ⟨prod, u, exp⟩ := shape n
    obtain ⟨ha,_,_,good,_,hp,hr,_,_,lp,lr,_⟩ := sample n
    exact (semiprime_mod_four exp ha prod.symm (good _ hp).1 (good _ hr).1 lp lr).2.2
  choose U V pu rv oddU oddV cop using halves
  have growth (m w : ℕ → ℕ) (eq : ∀n, w n+1=2*m n) (mark : ∀n, min (p n) (r n) ≤ w n) :
      Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [escape.eventually_ge_atTop (2*k)] with n hn
    have h := (mark n).trans' hn
    have := eq n
    omega
  have recur (m w : ℕ → ℕ) (eq : ∀n, w n+1=2*m n) (side : ∀n, w n=p n ∨ w n=r n)
      (d : ℕ) (hd : Odd d) (freq : ∃ᶠ n in atTop, d∣m n) : d∣C := by
    apply cap d hd
    apply freq.mono
    intro n hn
    have h : d∣w n+1 := eq n ▸ dvd_mul_of_dvd_right hn 2
    rcases side n with hh|hh
    · exact Or.inl (by simpa [hh,add_comm] using h)
    · exact Or.inr (by simpa [hh,add_comm] using h)
  let G n := (U n).gcd C
  let H n := (V n).gcd C
  let X n := U n / G n
  let Y n := V n / H n
  obtain ⟨gx,mx⟩ := rough_quotient hc U oddU (growth U p pu fun _ => min_le_left ..)
    (recur U p pu fun _ => Or.inl rfl)
  obtain ⟨gy,my⟩ := rough_quotient hc V oddV (growth V r rv fun _ => min_le_right ..)
    (recur V r rv fun _ => Or.inr rfl)
  change Tendsto X atTop atTop at gx
  change Tendsto Y atTop atTop at gy
  have labels : ∃ᶠ n in atTop, ∃ z ∈ C.divisors ×ˢ C.divisors, z=(G n,H n) :=
    (Eventually.of_forall fun n => ⟨_,mk_mem_product (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hc.ne'⟩)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hc.ne'⟩),rfl⟩).frequently
  obtain ⟨⟨g,h⟩,hgh,freq⟩ := (frequently_exists_finset _).mp labels
  obtain ⟨dg,dh⟩ := mem_product.mp hgh
  have hit := freq.and_eventually ((gx.eventually_gt_atTop 1).and (gy.eventually_gt_atTop 1))
  let ok n := (X n).Prime ∧ (Y n).Prime
  have both : ∃ᶠ n in atTop, ∃ b ∈ (univ : Finset Bool),
      ((g,h)=(G n,H n) ∧ 1<X n ∧ 1<Y n) ∧ b=decide (ok n) :=
    hit.mono fun n hn => ⟨_,mem_univ _,hn,rfl⟩
  obtain ⟨b,_,freqb⟩ := (frequently_exists_finset _).mp both
  obtain ⟨f,hf,matchf⟩ := extraction_of_frequently_atTop freqb
  have eqs n : p (f n)+1 = 2*g*X (f n) ∧ r (f n)+1 = 2*h*Y (f n) ∧
      (X (f n)).Coprime (Y (f n)) := by
    obtain ⟨eg,eh⟩ := Prod.mk.inj (matchf n).1.1
    have xu : G (f n)*X (f n)=U (f n) := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have yv : H (f n)*Y (f n)=V (f n) := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    refine ⟨by rw [eg,mul_assoc,xu,pu],by rw [eh,mul_assoc,yv,rv],?_⟩
    exact (cop (f n)).of_dvd (xu ▸ dvd_mul_left _ _) (yv ▸ dvd_mul_left _ _)
  have hstable (q : ℕ) := hf.tendsto_atTop.eventually (stable q)
  have core := And.intro (Nat.mem_divisors.mp dg).1 (Nat.mem_divisors.mp dh).1
  have grX := mx.comp hf.tendsto_atTop
  have grY := my.comp hf.tendsto_atTop
  have unbounded := escape.comp hf.tendsto_atTop
  cases b with
  | true =>
    apply primes c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) hstable
      gain deficit g h ⟨I,D,Q,e,card,cover,out,dis,edge,core⟩ (fun n => shape _) (X ∘ f) (Y ∘ f)
      eqs grX grY _ unbounded
    intro n
    exact of_decide_eq_true (matchf n).2.symm
  | false =>
    let z n := if (X (f n)).Prime then Y (f n) else X (f n)
    have data n : ¬(z n).Prime ∧ 1 < z n ∧ (z n=X (f n) ∨ z n=Y (f n)) := by
      have no : ¬ok (f n) := of_decide_eq_false (matchf n).2.symm
      obtain ⟨hx,hy⟩ := (matchf n).1.2
      by_cases prime : (X (f n)).Prime
      · exact ⟨by simpa [z,prime] using (show ¬(Y (f n)).Prime from fun h => no ⟨prime,h⟩),
          by simpa [z,prime] using hy, Or.inr (by simp [z,prime])⟩
      · exact ⟨by simp [z,prime], by simpa [z,prime] using hx, Or.inl (by simp [z,prime])⟩
    have primeGrow : Tendsto (fun n => (z n).minFac) atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [grX.eventually_ge_atTop k,grY.eventually_ge_atTop k] with n hx hy
      rcases (data n).2.2 with hh|hh <;> rw [hh] <;> assumption
    apply split c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) hstable
      gain deficit g h ⟨I,D,Q,e,card,cover,out,dis,edge,core⟩ (fun n => shape _) (X ∘ f) (Y ∘ f)
      eqs grX grY (fun n => (z n).minFac) (fun n => z n/(z n).minFac) primeGrow _ unbounded
    intro n
    have fac := Nat.mul_div_cancel' (Nat.minFac_dvd (z n))
    exact ⟨Nat.minFac_prime (data n).2.1.ne', Nat.minFac_le_div (by have := (data n).2.1; omega) (data n).1,
      (data n).2.2.imp (fac.trans ·) (fac.trans ·)⟩

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H1_R1
