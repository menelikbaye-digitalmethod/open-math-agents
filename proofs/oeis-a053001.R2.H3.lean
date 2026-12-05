import OMAReductions.R_oeis_a053001_R2
import Mathlib

-- Credit: @anuragbhatnagar

namespace A053001.Wheel

open Finset Real
open scoped BigOperators

/-- Integers prime to 30 in the half-open interval (a,a+k]. -/
def q2 (a k : ℕ) := ∑ i ∈ range k, if (a+i+1).Coprime 30 then 1 else 0

theorem q68 (a k l : ℕ) : q2 a (k+l) = q2 a k + q2 (a+k) l := by
  simp only [q2, sum_range_add, add_assoc]

theorem q17 (a k : ℕ) : q2 a k = q2 (a%30) k := by
  apply sum_congr rfl
  intro i _
  rw [show a+i+1 = (a%30+i+1)+30*(a/30) by omega]
  simp

theorem qx (a : ℕ) : q2 a 30 = 8 := by
  rw [q17]
  have h : ∀ r : Fin 30, q2 r 30 = 8 := by decide +kernel
  exact h ⟨a%30, Nat.mod_lt _ (by decide)⟩

theorem q22 (k n : ℕ) : q2 0 (n+30*k) = q2 0 n + 8*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+30*(k+1)=n+30*k+30 by omega, q68, qx, ih]
    omega

theorem q32 {t : ℝ} (ht : 0 ≤ t) :
    |(q2 0 ⌊t⌋₊ : ℝ)-4*t/15| ≤ 14/15 := by
  let m := ⌊t⌋₊
  have hm0 : (m:ℝ) ≤ t := Nat.floor_le ht
  have hm1 : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have hrep : m%30+30*(m/30) = m := Nat.mod_add_div _ _
  have hc : q2 0 m = q2 0 (m%30)+8*(m/30) := by
    simpa only [hrep] using q22 (m/30) (m%30)
  have tab : ∀ i : Fin 30, 4*(i.val+1) ≤ 15*q2 0 i.val+14 ∧
      15*q2 0 i.val ≤ 4*i.val+14 := by decide +kernel
  have ⟨hlo,hu⟩ := tab ⟨m%30,by omega⟩
  dsimp only at hlo hu
  change |(q2 0 m : ℝ) - 4*t/15| ≤ 14/15
  have l : 4*(m+1) ≤ 15*q2 0 m +14 := by omega
  have u : 15*q2 0 m ≤ 4*m + 14 := by omega
  have lr : 4*((m:ℝ)+1) ≤ 15*(q2 0 m:ℝ)+14 := by exact_mod_cast l
  have ur : 15*(q2 0 m:ℝ) ≤ 4*(m:ℝ)+14 := by exact_mod_cast u
  rw [abs_le]
  constructor <;> linarith

end A053001.Wheel

namespace A053001.Wheel

open Finset Real
open scoped BigOperators

theorem q36 (a k : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range k, g (a+i+1)) = ∑ d ∈ Ioc a (a+k), g d := by
  refine sum_bij' (fun i _ => a+i+1) (fun d _ => d-(a+1)) ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [mem_range, mem_Ioc] at * <;> omega

theorem q53 (a k : ℕ) :
    q2 a k = ((Ioc a (a+k)).filter (fun d => d.Coprime 30)).card := by
  have h := q36 a k (fun d => if d.Coprime 30 then (1:ℝ) else 0)
  simp only [sum_boole] at h
  simpa only [q2, sum_boole, Nat.cast_id] using (Nat.cast_inj (R := ℝ)).mp h

end A053001.Wheel

namespace A053001.LiouvilleSieve

open Finset ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def qc (k : ℕ) : ℝ := ∑ a ∈ k.divisorsAntidiagonal, if IsSquare a.1 then Λ a.2 else 0

theorem q4 {k : ℕ} (_hs : ¬ IsSquare k) :
    qc k = ∑ a ∈ k.divisorsAntidiagonal, if IsSquare a.1 then Λ a.2 else 0 := rfl

/-- The support of the qc on the nonsquares consists precisely of q1 times squares. -/
theorem q11 {k : ℕ} (hs : ¬ IsSquare k) :
    0 < qc k ↔ ∃ p a : ℕ, p.Prime ∧ k = p * a ^ 2 := by
  classical
  rw [q4 hs, Finset.sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨⟨d,m⟩, hpair, hpos⟩
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hpair
      dsimp at hpos hprod
      by_cases hsq : IsSquare d
      · simp only [if_pos hsq] at hpos
        obtain ⟨v, hv⟩ := hsq
        obtain ⟨p, e, hp, _, he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_pos_iff.mp hpos)
        rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
        · exfalso
          apply hs
          refine ⟨v * p ^ t, ?_⟩
          rw [← hprod, hv, ← he, ht, pow_add]
          ring
        · refine ⟨p, v * p ^ t, hp, ?_⟩
          rw [← hprod, hv, ← he, ht, pow_succ, pow_mul]
          ring
      · simp [hsq] at hpos
    · rintro ⟨p,a,hp,rfl⟩
      have hk : p * a ^ 2 ≠ 0 := by rintro h; rw [h] at hs; exact hs ⟨0, rfl⟩
      refine ⟨(a ^ 2, p), Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _, hk⟩, ?_⟩
      have hsq : IsSquare (a ^ 2) := ⟨a, pow_two a⟩
      simpa [hsq] using (vonMangoldt_pos_iff.mpr hp.prime.isPrimePow)
  · rintro ⟨d,m⟩ _
    split_ifs <;> simp [vonMangoldt_nonneg]


/-- Each nonsquare qc value is bounded by the logarithm of its argument. -/
theorem q19 {k : ℕ} (hs : ¬ IsSquare k) : qc k ≤ Real.log k := by
  classical
  rw [q4 hs]
  calc
    _ ≤ ∑ a ∈ k.divisorsAntidiagonal, Λ a.2 := by
      apply sum_le_sum
      intro a _
      split_ifs <;> simp [vonMangoldt_nonneg]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => Λ j), vonMangoldt_sum]

private theorem qz {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    (p * a ^ 2).factorization p = 1 + 2 * a.factorization p := by
  simp [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ ha), Nat.factorization_pow, hp.factorization]

/-- If the square multiplier is coprime to p, the surviving weight is exactly log p. -/
theorem qf {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hpa : ¬p ∣ a) :
    qc (p * a ^ 2) = Real.log p := by
  classical
  let k := p * a ^ 2
  have hk : k ≠ 0 := mul_ne_zero hp.ne_zero (pow_ne_zero _ ha)
  have hval : k.factorization p = 1 := by
    simp [k, qz hp ha, Nat.factorization_eq_zero_of_not_dvd hpa]
  have hs : ¬ IsSquare k := by
    rintro ⟨b, h⟩
    have hb : b ≠ 0 := by rintro rfl; simp_all
    rw [h, Nat.factorization_mul hb hb, Finsupp.add_apply] at hval
    omega
  rw [q4 hs, Finset.sum_eq_single (a ^ 2,p)]
  · have hs2 : IsSquare (a ^ 2) := ⟨a,pow_two a⟩
    simp [hs2, vonMangoldt_apply_prime hp]
  · rintro ⟨d,m⟩ h hne
    obtain ⟨hdm, _⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change d * m = k at hdm
    by_cases hsq : IsSquare d
    · simp only [hsq, if_true]
      rw [vonMangoldt_eq_zero_iff]
      intro hpow
      obtain ⟨q,e,hq,he,hm⟩ := (isPrimePow_nat_iff _).mp hpow
      obtain ⟨b,rfl⟩ := hsq
      have hb : b ≠ 0 := by rintro rfl; simp_all
      have hm0 : m ≠ 0 := by rintro rfl; simp_all
      have heq := congrArg (fun t : ℕ => t.factorization p) hdm
      change (b * b * m).factorization p = k.factorization p at heq
      rw [Nat.factorization_mul (mul_ne_zero hb hb) hm0, Finsupp.add_apply,
        Nat.factorization_mul hb hb, Finsupp.add_apply, hval, ← hm, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at heq
      have hqp : q = p := by
        by_contra hne'
        have hv : q.factorization p = 0 := by simp [hq.factorization, hne']
        simp [hv] at heq
        omega
      subst q
      have hv : p.factorization p = 1 := by simp [hp.factorization]
      rw [hv, mul_one] at heq
      have he1 : e = 1 := by omega
      have hmp : m = p := by simpa [he1] using hm.symm
      rw [hmp] at hdm hne
      have hab : b * b = a ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        exact hdm.trans (mul_comm p (a ^ 2))
      exact hne (Prod.ext hab rfl)
    · simp [hsq]
  · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _, hk⟩)).elim


end A053001.LiouvilleSieve

namespace A053001.ContaminationSieve

open Finset

def q3 (A : Finset ℕ) (d : ℕ) := A.filter (fun n => d ∣ n)

noncomputable def q9 (w : ℕ → ℝ) (d n : ℕ) : ℝ := if d ∣ n then w d else 0

theorem q55 (w : ℕ → ℝ) (D A : Finset ℕ) :
    (∑ n ∈ A, (∑ d ∈ D, q9 w d n)^2) =
    ∑ d ∈ D, ∑ e ∈ D, w d*w e*((q3 A (d.lcm e)).card:ℝ) := by
  classical
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  calc
    _ = ∑ n ∈ A, if d.lcm e ∣ n then w d*w e else 0 := by
      apply sum_congr rfl
      intro n _
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [q9,Nat.lcm_dvd_iff,hd,he]
    _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem q51 (w : ℕ → ℝ) (D A : Finset ℕ) (y : ℝ)
    (rounding : ∀ d ∈ D, ∀ e ∈ D, |((q3 A (d.lcm e)).card:ℝ)-y/(d.lcm e)| ≤ 1) :
    (∑ n ∈ A, (∑ d ∈ D, q9 w d n)^2) ≤
    y*(∑ d ∈ D, ∑ e ∈ D, w d*w e/(d.lcm e))+(∑ d ∈ D, |w d|)^2 := by
  rw [q55, pow_two,sum_mul]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro e he
  let r := ((q3 A (d.lcm e)).card:ℝ)-y/(d.lcm e)
  have h : |r| ≤ 1 := rounding d hd e he
  have ab := (le_abs_self ((w d*w e)*r)).trans (le_of_eq (abs_mul _ _))
  have m := mul_le_mul_of_nonneg_left h (abs_nonneg (w d*w e))
  rw [abs_mul, mul_one] at m
  rw [abs_mul (w d) (w e)] at ab
  dsimp [r] at ab m
  simp only [div_eq_mul_inv] at ab m ⊢
  nlinarith

theorem q24 (w : ℕ → ℝ) (A : Finset ℕ) (z : ℕ) (hz : 1 ≤ z) (hw : w 1 = 1)
    (hA : ∀ p ∈ A, p.Prime → z<p) :
    ((A.filter Nat.Prime).card:ℝ) ≤ ∑ n ∈ A, (∑ d ∈ Icc 1 z, q9 w d n)^2 := by
  rw [←sum_boole]
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · rw [if_pos hp]
    have hw1 : (∑ d ∈ Icc 1 z, q9 w d n) = 1 := by
      rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨by decide,hz⟩)]
      · simp [q9,hw]
      · intro d hd h
        have hnz := hA n hn hp
        have he := (mem_Icc.mp hd).2
        have hnd : ¬d ∣ n := by
          intro hdiv
          rcases (Nat.dvd_prime hp).mp hdiv with h1|h2 <;> omega
        simp [q9,hnd]
    rw [hw1,one_pow]
  · rw [if_neg hp]; positivity

theorem q26 (a b d : ℕ) (hab : a ≤ b) :
    (q3 (Ioc a b) d).card = b/d-a/d := by
  have hdis : Disjoint (q3 (Ioc 0 a) d) (q3 (Ioc a b) d) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have h1 := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hn').1).1
    omega
  have hUnion : q3 (Ioc 0 a) d ∪ q3 (Ioc a b) d = q3 (Ioc 0 b) d := by
    apply Finset.ext; intro n
    simp only [q3,mem_union,mem_filter,mem_Ioc]
    grind
  have h := card_union_of_disjoint hdis
  rw [hUnion] at h
  simp only [q3,Nat.Ioc_filter_dvd_card_eq_div] at h ⊢
  omega

theorem qp (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) (hd : 0 < d) :
    |((q3 (Ioc ⌊x⌋₊ ⌊x+y⌋₊) d).card:ℝ)-y/d| ≤ 1 := by
  have hn := Nat.floor_mono (show x ≤ x+y by linarith)
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h1 := Nat.floor_le (div_nonneg hx dp.le)
  have h2 := Nat.floor_le (div_nonneg (add_nonneg hx hy) dp.le)
  have h3 := Nat.lt_floor_add_one (x/d)
  have h4 := Nat.lt_floor_add_one ((x+y)/d)
  simp only [Nat.floor_div_natCast] at h1 h2 h3 h4
  rw [add_div] at h2 h4
  rw [q26 _ _ _ hn,Nat.cast_sub (Nat.div_le_div_right hn),abs_le]
  constructor <;> linarith

end A053001.ContaminationSieve

namespace A053001.ContaminationSieve

open Finset ArithmeticFunction
open scoped ArithmeticFunction

def q0 (z : ℕ) := Icc 1 z

theorem qi (z k : ℕ) (kp : 0<k) (kz : k ≤ z) :
    (q0 z).filter (fun d => d∣k) = k.divisors := by
  apply Finset.ext; intro d
  simp only [q0,mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,kp.ne'⟩,
    fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 kp,(Nat.le_of_dvd kp h.1).trans kz⟩,h.1⟩⟩

theorem q77 (z l k : ℕ) (hl : l∈q0 z) (hk : k∈q0 z) :
    (∑ d ∈ q0 z, if l∣d ∧ d∣k then (moebius (k/d):ℝ) else 0) =
      if l=k then 1 else 0 := by
  have kp : 0<k := (mem_Icc.mp hk).1
  have lp := (mem_Icc.mp hl).1
  by_cases h : l ∣ k
  · have qpos := Nat.div_pos (Nat.le_of_dvd kp h) lp
    have reindex : (∑ d ∈ (q0 z).filter (fun d => l∣d ∧ d∣k), (moebius (k/d):ℝ)) =
        ∑ e ∈ (k/l).divisors, (moebius e:ℝ) := by
      refine sum_bij' (fun d _ => k/d) (fun e _ => k/e) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hld,hdk⟩ := (mem_filter.mp hd).2
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_left hdk hld, qpos.ne'⟩
      · intro e he
        have hect := (Nat.mem_divisors.mp he).1
        have hek := dvd_trans hect (Nat.div_dvd_of_dvd h)
        have hdk := Nat.div_dvd_of_dvd hek
        have hld := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd h) hect
        rw [Nat.div_div_self h kp.ne'] at hld
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdk kp,
          (Nat.le_of_dvd kp hdk).trans (mem_Icc.mp hk).2⟩,hld,hdk⟩
      · intro d hd
        exact Nat.div_div_self (mem_filter.mp hd).2.2 kp.ne'
      · intro e he
        exact Nat.div_div_self (dvd_trans (Nat.mem_divisors.mp he).1 (Nat.div_dvd_of_dvd h)) kp.ne'
      · intros; rfl
    rw [←sum_filter,reindex]
    change (∑ e ∈ (k/l).divisors, (moebius:ArithmeticFunction ℝ) e) = _
    rw [←coe_mul_zeta_apply,coe_moebius_mul_coe_zeta,one_apply]
    have equiv : k/l=1 ↔ l=k := by
      constructor
      · intro one
        have he := Nat.div_mul_cancel h
        simpa [one] using he
      · rintro rfl; exact Nat.div_self lp
    simp only [equiv]
  · have hh : l ≠ k := by rintro rfl; exact h dvd_rfl
    simp only [hh,if_false]
    apply sum_eq_zero
    intro d _
    rw [if_neg (fun he => h (dvd_trans he.1 he.2))]

noncomputable def qv (z : ℕ) (b : ℕ → ℝ) (d : ℕ) : ℝ :=
  d * ∑ k ∈ q0 z, if d∣k then (moebius (k/d):ℝ)*b k else 0

noncomputable def qd (w : ℕ → ℝ) (l d : ℕ) : ℝ := if l∣d then w d/d else 0

theorem q76 (z : ℕ) (b : ℕ → ℝ) {l : ℕ} (hl : l∈q0 z) :
    (∑ d ∈ q0 z, qd (qv z b) l d) = b l := by
  classical
  have term (d : ℕ) (hd : d∈q0 z) : qd (qv z b) l d =
      ∑ k ∈ q0 z, (if l∣d ∧ d∣k then (moebius (k/d):ℝ) else 0)*b k := by
    have dp : (d:ℝ) ≠ 0 := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1).ne'
    by_cases h : l∣d
    · simp only [qd,h,if_true,qv,mul_div_cancel_left₀ _ dp,true_and]
      apply sum_congr rfl
      intro k _
      split <;> simp_all
    · simp [qd,h]
  rw [sum_congr rfl term,sum_comm]
  simp_rw [←sum_mul]
  rw [sum_congr rfl (fun k hk => congrArg (fun u:ℝ => u*b k) (q77 z l k hl hk))]
  simp [ite_mul,hl]

theorem q20 (z : ℕ) (w : ℕ → ℝ) {d e : ℕ} (hd : d∈q0 z) (he : e∈q0 z) :
    w d*w e/(d.lcm e) = ∑ l ∈ q0 z, (l.totient:ℝ)*qd w l d*qd w l e := by
  have dp : 0<d := (mem_Icc.mp hd).1
  have ep : 0<e := (mem_Icc.mp he).1
  let g := d.gcd e
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ dp
  have gs : g ≤ z := (Nat.le_of_dvd dp (Nat.gcd_dvd_left _ _)).trans (mem_Icc.mp hd).2
  have phi : (∑ l ∈ q0 z, if l∣g then (l.totient:ℝ) else 0) = g := by
    rw [←sum_filter,qi _ _ gp gs]
    exact_mod_cast Nat.sum_totient g
  have hcast : (g:ℝ)*(d.lcm e) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have dr : (d:ℝ) ≠ 0 := by exact_mod_cast dp.ne'
  have er : (e:ℝ) ≠ 0 := by exact_mod_cast ep.ne'
  have lr : ((d.lcm e:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos dp ep).ne'
  calc
    _ = (g:ℝ)*(w d/d)*(w e/e) := by
      field_simp
      nlinarith only [congrArg (fun v:ℝ => v*(w d*w e)) hcast]
    _ = _ := by
      rw [←phi,sum_mul,sum_mul]
      apply sum_congr rfl
      intro l _
      dsimp [g]
      by_cases a : l∣d <;> by_cases b : l∣e <;> simp [a,b,qd,Nat.dvd_gcd_iff]

theorem q67 (z : ℕ) (b : ℕ → ℝ) :
    (∑ d ∈ q0 z, ∑ e ∈ q0 z, qv z b d * qv z b e/(d.lcm e)) =
    ∑ l ∈ q0 z, (l.totient:ℝ)*(b l)^2 := by
  let w := qv z b
  calc
    _ = ∑ d ∈ q0 z, ∑ e ∈ q0 z, ∑ l ∈ q0 z, (l.totient:ℝ)*qd w l d*qd w l e :=
      sum_congr rfl (fun d hd => sum_congr rfl (fun e he => q20 z w hd he))
    _ = ∑ d ∈ q0 z, ∑ l ∈ q0 z, ∑ e ∈ q0 z, (l.totient:ℝ)*qd w l d*qd w l e :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ l ∈ q0 z, ∑ d ∈ q0 z, ∑ e ∈ q0 z, (l.totient:ℝ)*qd w l d*qd w l e := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      simp_rw [←mul_sum,←sum_mul,←mul_sum]
      rw [q76 z b hl]
      ring

end A053001.ContaminationSieve

namespace A053001.ContaminationSieve

open Finset ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def q8 (z : ℕ) : ℝ :=
  ∑ k ∈ q0 z, (moebius k:ℝ)^2 / k.totient

noncomputable def q28 (z k : ℕ) : ℝ := (moebius k:ℝ)/(q8 z * k.totient)
noncomputable def opt (z : ℕ) := qv z (q28 z)

theorem ql {z : ℕ} (hz : 1 ≤ z) : 1 ≤ q8 z := by
  have h := single_le_sum (f:=fun k : ℕ => (moebius k:ℝ)^2/k.totient)
    (s:=q0 z) (fun _ _ => by positivity) (mem_Icc.mpr ⟨by decide,hz⟩ : 1∈q0 z)
  simpa [q8] using h

theorem q73 (z : ℕ) (hz : 1 ≤ z) : opt z 1 = 1 := by
  have mg : q8 z ≠ 0 := by linarith [ql hz]
  have term (k : ℕ) (_ : k∈q0 z) :
      ((moebius k:ℝ) * q28 z k) = ((moebius k:ℝ)^2/k.totient)/q8 z := by
    dsimp [q28]; ring
  simp only [opt,qv,Nat.cast_one,one_mul,one_dvd,if_true,Nat.div_one]
  rw [sum_congr rfl term,←sum_div]
  exact div_self mg

theorem q69 (z : ℕ) (hz : 1 ≤ z) :
    (∑ d ∈ q0 z, ∑ e ∈ q0 z, opt z d*opt z e/(d.lcm e)) = 1/q8 z := by
  rw [opt,q67]
  have mg : q8 z ≠ 0 := by linarith [ql hz]
  have term (k : ℕ) (hk : k∈q0 z) : (k.totient:ℝ) * (q28 z k)^2 =
      ((moebius k:ℝ)^2/k.totient)/(q8 z)^2 := by
    have hp : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
    dsimp [q28]
    field_simp
  rw [sum_congr rfl term,←sum_div]
  change q8 z/(q8 z)^2 = _
  field_simp

theorem q27 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℕ) (hz : 1 ≤ z)
    (hsmall : (z:ℝ) ≤ x) :
    (((Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter Nat.Prime).card:ℝ) ≤
      y/q8 z + (∑ d ∈ q0 z, |opt z d|)^2 := by
  let A := Ioc ⌊x⌋₊ ⌊x+y⌋₊
  have maj := q24 (opt z) A z hz (q73 z hz) (by
    intro p hp _
    exact lt_of_le_of_lt (Nat.le_floor hsmall) (mem_Ioc.mp hp).1)
  have hb := q51 (opt z) (q0 z) A y (by
    intro d hd e he
    exact qp _ _ hx hy _ (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1))
  rw [q69 z hz] at hb
  simpa [div_eq_mul_inv] using maj.trans hb

end A053001.ContaminationSieve

namespace A053001.ContaminationSieve

open Finset Real ArithmeticFunction
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)
open scoped ArithmeticFunction

noncomputable def q72 : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]

theorem q48 (k : ℕ) (hk : 0 < k) :
    HasSum (fun m : Nat.factoredNumbers k.primeFactors => (m.val:ℝ)⁻¹)
      ((k:ℝ)/k.totient) := by
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=q72) (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_lt_one₀ (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt) k.primeFactors).2
  have hf : k.primeFactors.filter Nat.Prime = k.primeFactors :=
    filter_true_of_mem (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [hf] at hs
  change HasSum _ _ at hs
  have id : (∏ p ∈ k.primeFactors, (1-(p:ℝ)⁻¹)⁻¹) = (k:ℝ)/k.totient := by
    rw [prod_inv_distrib]
    have t := congrArg (fun v:ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors k)
    push_cast at t
    rw [t]
    field_simp
  simpa only [q72,MonoidHom.coe_mk,OneHom.coe_mk,id] using hs

theorem q29 (z k : ℕ) (hk : 0<k) :
    (∑ n ∈ (q0 z).filter (fun n => radical n = k), (n:ℝ)⁻¹) ≤ 1/(k.totient:ℝ) := by
  classical
  let s := (q0 z).filter (fun n => radical n = k)
  have hdiv (n : s) : k∣n.val := by
    rw [←(mem_filter.mp n.property).2]
    exact radical_dvd_self
  let j (n : s) : Nat.factoredNumbers k.primeFactors :=
    ⟨n.val/k,Nat.mem_factoredNumbers_of_dvd (Nat.mem_factoredNumbers_of_primeFactors_subset
      (show n.val≠0 from (show 0<n.val from (mem_Icc.mp (mem_filter.mp n.property).1).1).ne') (by
        rw [←(mem_filter.mp n.property).2, Nat.primeFactors_radical]))
      (Nat.div_dvd_of_dvd (hdiv n))⟩
  have inj : Function.Injective j := by
    intro a b he
    have h := congrArg (fun x : Nat.factoredNumbers k.primeFactors => x.val*k) he
    simpa only [j,Nat.div_mul_cancel (hdiv a),Nat.div_mul_cancel (hdiv b),Subtype.ext_iff] using h
  have sm := q48 k hk
  have bound := sm.summable.sum_le_tsum (s.attach.image j) (by intro m _; positivity)
  rw [sm.tsum_eq,sum_image inj.injOn] at bound
  have equiv (n : s) : (n.val:ℝ)⁻¹ = (k:ℝ)⁻¹*((j n).val:ℝ)⁻¹ := by
    have hm := Nat.mul_div_cancel' (hdiv n)
    have h : (k:ℝ)*((j n).val:ℝ)=n.val := by exact_mod_cast hm
    rw [←h,mul_inv_rev,mul_comm]
  have he : (∑ n ∈ s,(n:ℝ)⁻¹) = (k:ℝ)⁻¹*∑ n ∈ s.attach,((j n).val:ℝ)⁻¹ := by
    rw [←sum_attach s (fun n => (n:ℝ)⁻¹),mul_sum]
    exact sum_congr rfl (fun n _ => equiv n)
  change (∑ n ∈ s, (n:ℝ)⁻¹) ≤ _
  rw [he]
  calc
    _ ≤ (k:ℝ)⁻¹*((k:ℝ)/k.totient) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by field_simp

theorem q13 (z : ℕ) : (harmonic z:ℝ) ≤ q8 z := by
  classical
  let t := (q0 z).filter Squarefree
  have to_t (n : ℕ) (hn : n∈q0 z) : radical n ∈ t := by
    have hp : 0<n := (mem_Icc.mp hn).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.radical_pos n,(Nat.le_of_dvd hp radical_dvd_self).trans (mem_Icc.mp hn).2⟩, squarefree_radical⟩
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  change (∑ n ∈ q0 z,(n:ℝ)⁻¹) ≤ _
  rw [←sum_fiberwise_of_maps_to to_t]
  refine (sum_le_sum (fun k hk => q29 z k (mem_Icc.mp (mem_filter.mp hk).1).1)).trans ?_
  rw [q8]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Squarefree (q0 z)) (by intros; positivity))
  apply sum_le_sum
  intro k hk
  have hs := abs_moebius_eq_one_of_squarefree (mem_filter.mp hk).2
  have hsq : (moebius k:ℝ)^2=1 := by
    have hr : |(moebius k:ℝ)|=1 := by exact_mod_cast hs
    nlinarith [sq_abs (moebius k:ℝ)]
  simp [hsq]

theorem q46 (x : ℝ) (hx : 6 ≤ x) : log x + 1/2 ≤ q8 ⌊x⌋₊ := by
  have hx' : 0<x := by linarith
  have hn : 6 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h := one_half_lt_eulerMascheroniSeq_six.trans_le (strictMono_eulerMascheroniSeq.monotone hn)
  unfold eulerMascheroniSeq at h
  have hu := log_le_log hx' (Nat.lt_floor_add_one x).le
  linarith [q13 ⌊x⌋₊]

end A053001.ContaminationSieve

namespace A053001.ContaminationSieve

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def u (p : ℕ) : ℝ := 2/((p:ℝ)-1)
noncomputable def qs (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1+u p)
noncomputable def qa (p : ℕ) : ℝ := if p.Prime then 1+u p/p else 1

theorem q49 {p : ℕ} (hp : p.Prime) : 0 ≤ u p := by
  have : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact div_nonneg (by norm_num) (by linarith)

theorem qq (p : ℕ) : 1 ≤ qa p := by
  dsimp [qa]
  split_ifs with hp
  · exact le_add_of_nonneg_right (div_nonneg (q49 hp) (by positivity))
  · rfl

theorem q21 (z : ℕ) : (∏ p ∈ range z, qa p) ≤ 4 := by
  let c : ℝ := ∏ p ∈ range 11, qa p
  have cval : c = (2:ℝ)*(4/3)*(11/10)*(22/21) := by
    norm_num [c,prod_range_succ,qa,u]
  have h (k : ℕ) : (∏ p ∈ range (11+k), qa p) ≤ c*(11/9)*((k:ℝ)+9)/(k+11) := by
    induction k with
    | zero => simp [c]; linarith
    | succ k ih =>
      rw [show 11+(k+1)=(11+k)+1 by omega, prod_range_succ]
      have pp : (qa (11+k)) ≤ 1 + 2/((k:ℝ)+10)/(k+11) := by
        dsimp [qa,u]
        split_ifs with hp
        · push_cast
          apply le_of_eq; ring
        · have : 0 ≤ 2/((k:ℝ)+10)/(k+11) := by positivity
          linarith
      have hk := mul_le_mul ih pp ((by norm_num : (0:ℝ)≤1).trans (qq _))
        (by rw [cval]; positivity)
      refine hk.trans ?_
      push_cast
      rw [cval]
      field_simp
      nlinarith only [show (0:ℝ) ≤ k by positivity]
  have hr := prod_le_prod_of_subset_of_one_le (f:=qa) (range_mono (show z≤11+z by omega))
    (fun p _ => (by norm_num : (0:ℝ)≤1).trans (qq p)) (fun p _ _ => qq p)
  refine (hr.trans (h z)).trans ?_
  rw [cval]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [show (0:ℝ) ≤ z by positivity]

theorem q37 (z : ℕ) : (∑ n ∈ q0 z, qs n) ≤ 4*z := by
  classical
  let P := (range (z+1)).filter Nat.Prime
  let weight (s : Finset ℕ) := ∏ p ∈ s, u p
  let idx (s : Finset ℕ) := ∏ p ∈ s, p
  have expand (n : ℕ) (hn : n∈q0 z) : qs n =
      ∑ s ∈ P.powerset, if idx s∣n then weight s else 0 := by
    have np : 0<n := (mem_Icc.mp hn).1
    have sub : n.primeFactors ⊆ P := by
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; have := (mem_Icc.mp hn).2; omega),
        Nat.prime_of_mem_primeFactors hp⟩
    rw [qs,prod_one_add]
    apply sum_subset_zero_on_sdiff (powerset_mono.mpr sub)
    · intro s hs
      obtain ⟨hP,hnf⟩ := mem_sdiff.mp hs
      rw [if_neg]
      intro hd
      apply hnf
      apply mem_powerset.mpr
      intro p hp
      have hprime := (mem_filter.mp (mem_powerset.mp hP hp)).2
      exact Nat.mem_primeFactors.mpr ⟨hprime,dvd_trans (dvd_prod_of_mem (fun p:ℕ => p) hp) hd,np.ne'⟩
    · intro s hs
      have hd := (Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p:ℕ => p) (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n)
      rw [if_pos hd]
  have q2 (s : Finset ℕ) : ((q0 z).filter (fun n => idx s∣n)).card = z/(idx s) := by
    have he : q0 z = Ioc 0 z := by apply Finset.ext; intro n; simp only [q0,mem_Icc,mem_Ioc]; rfl
    rw [he,Nat.Ioc_filter_dvd_card_eq_div]
  rw [sum_congr rfl expand,sum_comm]
  calc
    _ ≤ ∑ s ∈ P.powerset, (z:ℝ)*(∏ p ∈ s, u p/p) := by
      apply sum_le_sum
      intro s hs
      rw [←sum_filter,sum_const,nsmul_eq_mul,q2,prod_div_distrib,←Nat.cast_prod]
      have hw : 0 ≤ weight s := prod_nonneg (fun p hp => q49 (mem_filter.mp (mem_powerset.mp hs hp)).2)
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=z) (n:=idx s)) hw
      dsimp only [idx,weight] at hh ⊢
      convert hh using 1; ring
    _ = (z:ℝ)*∏ p ∈ range (z+1), qa p := by
      rw [←mul_sum,←prod_one_add]
      dsimp only [P]
      rw [prod_filter]
      rfl
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (q21 (z+1)) (by positivity : (0:ℝ)≤z)]

end A053001.ContaminationSieve

namespace A053001.ContaminationSieve

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction

theorem q33 {k : ℕ} (kp : 0<k) :
    |(moebius k:ℝ)|/(k.totient:ℝ)*(∑ d ∈ k.divisors,(d:ℝ)) ≤ qs k := by
  by_cases hs : Squarefree k
  · have ha : |(moebius k:ℝ)|=1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hs
    have hsig : (∑ d ∈ k.divisors,d) = ∏ p ∈ k.primeFactors, (p+1) := by
      rw [Nat.sum_divisors kp.ne']
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
      simp [sum_range_succ,add_comm]
    have hphi := Nat.totient_eq_div_primeFactors_mul k
    rw [Nat.prod_primeFactors_of_squarefree hs,Nat.div_self kp,one_mul] at hphi
    have hsR := congrArg (fun n:ℕ => (n:ℝ)) hsig
    push_cast at hsR
    rw [ha,hphi,hsR,one_div,← div_eq_inv_mul,qs,Nat.cast_prod,←prod_div_distrib]
    apply le_of_eq
    apply prod_congr rfl
    intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [Nat.cast_sub (by omega),Nat.cast_one,u]
    have pr : 1<(p:ℝ) := by exact_mod_cast hh
    field_simp [ne_of_gt (show 0<(p:ℝ)-1 by linarith)]
    ring
  · rw [moebius_eq_zero_of_not_squarefree hs]
    simp only [Int.cast_zero,abs_zero,zero_div,zero_mul,qs]
    exact prod_nonneg (fun p hp => by linarith [q49 (Nat.prime_of_mem_primeFactors hp)])

theorem q38 (z : ℕ) (hz : 1 ≤ z) :
    (∑ d ∈ q0 z, |opt z d|) ≤ 4*z/q8 z := by
  classical
  have gp : 0 < q8 z := lt_of_lt_of_le zero_lt_one (ql hz)
  let b (d k : ℕ) : ℝ := if d∣k then (d:ℝ)*(moebius (k/d):ℝ)*(moebius k:ℝ)/k.totient else 0
  let B (d k : ℕ) : ℝ := if d∣k then |(moebius k:ℝ)|/(k.totient:ℝ)*d else 0
  have scale (d : ℕ) : q8 z * opt z d = ∑ k ∈ q0 z, b d k := by
    dsimp only [opt,qv]
    rw [mul_left_comm,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp only [b,q28]
    split_ifs <;> field_simp; ring
  have term (d k : ℕ) : |b d k| ≤ B d k := by
    dsimp only [b,B]
    split_ifs
    · have h : |(moebius (k/d):ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=k/d)
      simp only [abs_div,abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (d:ℝ) by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ (k.totient:ℝ) by positivity)]
      have nn : 0 ≤ (d:ℝ)*|(moebius k:ℝ)|/k.totient := by positivity
      have hm := mul_le_mul_of_nonneg_right h nn
      calc
        _ = |(moebius (k/d):ℝ)| *((d:ℝ)*|(moebius k:ℝ)|/k.totient) := by ring
        _ ≤ _ := by simpa only [one_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hm
    · simp
  have per (d : ℕ) : q8 z*|opt z d| ≤ ∑ k ∈ q0 z,B d k := by
    rw [←abs_of_pos gp,←abs_mul,scale]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => term d k))
  have h := sum_le_sum (s:=q0 z) (fun d _ => per d)
  rw [←mul_sum,sum_comm] at h
  have hcol (k : ℕ) (hk : k∈q0 z) : (∑ d ∈ q0 z,B d k) ≤ qs k := by
    dsimp only [B]
    rw [←sum_filter,qi _ _ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2,←mul_sum]
    exact q33 (mem_Icc.mp hk).1
  apply (le_div_iff₀ gp).mpr
  rw [mul_comm]
  exact (h.trans (sum_le_sum hcol)).trans (q37 z)

theorem qy (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 6 ≤ z)
    (hsmall : z ≤ x) :
    (((Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter Nat.Prime).card:ℝ) ≤
      y/(Real.log z+1/2) + (4*z/(Real.log z+1/2))^2 := by
  have zp : 0 ≤ z := by linarith
  have hfloor := Nat.floor_le zp
  have hn : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hp : 0 < Real.log z + 1/2 := by linarith [log_nonneg (show 1≤z by linarith)]
  have hm := q46 z hz
  have ht := (q38 ⌊z⌋₊ hn).trans ((div_le_div_of_nonneg_right (by linarith : 4*(⌊z⌋₊:ℝ) ≤ 4*z)
    (hp.le.trans hm)).trans (div_le_div_of_nonneg_left (by positivity) hp hm))
  exact (q27 x y hx hy ⌊z⌋₊ hn (hfloor.trans hsmall)).trans
    (add_le_add (div_le_div_of_nonneg_left hy hp hm) (pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) ht 2))

end A053001.ContaminationSieve

namespace A053001.Contamination

open Finset Real

def q5 (a : ℕ) : ℕ :=
  if a ≤ 7 then 490 else if a ≤ 13 then 508 else if a ≤ 23 then 526
  else if a ≤ 47 then 553 else if a ≤ 97 then 585 else if a ≤ 197 then 623
  else if a ≤ 397 then 669 else if a ≤ 797 then 725 else 796

def q71 (t : ℚ) : ℚ := 2 * ∑ i ∈ range 9, t^(2*i+1)/(2*(i:ℚ)+1)
def q54 (w : ℚ) := q71 ((w-1)/(w+1))
def q35 (w : ℚ) := let t := (w-1)/(w+1); q71 t + 2*t^19/(1-t^2)

theorem qg {w : ℚ} (hw : 1 ≤ w) :
    (q54 w:ℝ) ≤ log w ∧ log w ≤ (q35 w:ℝ) := by
  have wr : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have pos : 0 < (w:ℝ)+1 := by linarith
  let t := ((w:ℝ)-1)/(w+1)
  have lo : 0 ≤ t := div_nonneg (by linarith) pos.le
  have hi : t < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have he : (1+t)/(1-t)=(w:ℝ) := by dsimp [t]; field_simp; ring
  have hl := sum_range_le_log_div lo hi 9
  have hu := log_div_le_sum_range_add lo hi 9
  rw [he] at hl hu
  simp only [q54,q35,q71]
  push_cast
  change 2*(∑ i ∈ range 9,t^(2*i+1)/(2*(i:ℝ)+1)) ≤ _ ∧
      _ ≤ 2*(∑ i ∈ range 9,t^(2*i+1)/(2*(i:ℝ)+1))+2*t^19/(1-t^2)
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hl hu
  rw [mul_div_assoc (2:ℝ)]
  constructor <;> linarith

def q34 (x : ℚ) (k : ℕ) := k*q54 2 + q54 (x/2^k)
def qn (x : ℚ) (k : ℕ) := k*q35 2 + q35 (x/2^k)

theorem q7 {x : ℚ} {k : ℕ} (h : 1 ≤ x/2^k) :
    (q34 x k:ℝ) ≤ log x ∧ log x ≤ (qn x k:ℝ) := by
  have ⟨a,b⟩ := qg h
  have ⟨c,d⟩ := qg (by norm_num : (1:ℚ) ≤ 2)
  have xp : 0 < (x:ℝ) := by
    have xr : (1:ℝ) ≤ (x:ℝ)/2^k := by exact_mod_cast h
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2^k)).mp xr
    exact lt_of_lt_of_le (by positivity) hh
  push_cast at a b c d
  rw [log_div xp.ne' (by positivity),log_pow] at a b
  simp only [q34,qn,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) k)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem q43 : (∑ a ∈ (Icc 2 1600).filter (fun a => a.Coprime 30),
    (q5 a : ℚ)/(100*a^2)) < 27302/100000 := by decide +kernel

end A053001.Contamination

namespace A053001.Contamination

open Finset Real

def qh (i : Fin 9) : ℕ := ([7,13,23,47,97,197,397,797,1600] : List ℕ)[i.val]?.getD 0

def xq (i : Fin 9) : ℚ := (10^12+1)/(qh i : ℚ)
def zq (i : Fin 9) : ℚ := 10^6/(4*(qh i:ℚ))
def qo (i : Fin 9) : ℚ := q34 (zq i) (15-i.val)+1/2
def q23 (i : Fin 9) : ℚ := qn (xq i) (37-i.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem q50 : ∀ i : Fin 9,
    1 ≤ xq i / 2^(37-i.val) ∧ 1 ≤ zq i / 2^(15-i.val) ∧
    0 < qo i ∧ 0 ≤ q23 i ∧
    (2*q23 i/qo i)*(1+1/(2*qo i)) ≤ q5 (qh i)/100 := by decide +kernel

theorem q52 (i : Fin 9) :
    let L := log (zq i)+1/2
    (2*log (xq i)/L)*(1+1/(2*L)) ≤ (q5 (qh i):ℝ)/100 := by
  obtain ⟨hx,hz,hL,hU,hRat⟩ := q50 i
  have hxlog := (q7 hx).2
  have hzlog := (q7 hz).1
  let l : ℝ := log (zq i)+1/2
  have lpos : 0 < (qo i:ℝ) := by exact_mod_cast hL
  have hle : (qo i:ℝ) ≤ l := by
    dsimp [qo,l]
    push_cast
    linarith
  have ub : 0 ≤ (q23 i:ℝ) := by exact_mod_cast hU
  have hu : log (xq i) ≤ (q23 i:ℝ) := hxlog
  have bound := (Rat.cast_le (K := ℝ)).mpr hRat
  push_cast at bound
  apply le_trans _ bound
  change (2*log (xq i)/l)*(1+1/(2*l)) ≤
    (2*(q23 i:ℝ)/(qo i:ℝ))*(1+1/(2*(qo i:ℝ)))
  apply mul_le_mul _ _ (by positivity [lpos.trans_le hle]) (by positivity)
  · exact (div_le_div_of_nonneg_right (by linarith : 2*log (xq i) ≤ 2*(q23 i:ℝ)) (lpos.le.trans hle)).trans
       (div_le_div_of_nonneg_left (by positivity) lpos hle)
  · gcongr

end A053001.Contamination

namespace A053001.Contamination

open Finset Real

noncomputable def lev (n a : ℝ) := Real.log (Real.sqrt n/(4*a))+1/2
noncomputable def rat (n a : ℝ) := Real.log ((n+1)/a)
noncomputable def qr (n a : ℝ) := (2*rat n a/lev n a)*(1+1/(2*lev n a))
noncomputable def qt (n a : ℝ) := Real.log (16*a)-1+Real.log (1+1/n)

theorem q14 : 9 ≤ log (10000:ℝ) ∧ log (10000:ℝ) ≤ 922/100 := by
  have h := @q7 10000 13 (by norm_num)
  have c : (9:ℚ) ≤ q34 10000 13 ∧ qn 10000 13 ≤ 922/100 := by decide +kernel
  have h1 := (Rat.cast_le (K:=ℝ)).mpr c.1
  have h2 := (Rat.cast_le (K:=ℝ)).mpr c.2
  push_cast at h h1 h2
  exact ⟨h1.trans h.1,h.2.trans h2⟩

theorem q56 : log (4:ℝ) ≤ 7/5 := by
  have h := @q7 4 2 (by norm_num)
  have h2 := (Rat.cast_le (K:=ℝ)).mpr (show qn 4 2 ≤ 7/5 by decide +kernel)
  push_cast at h h2
  exact h.2.trans h2

theorem q75 {n a : ℝ} (hn : 0<n) (ha : 0<a) : rat n a = 2*lev n a + qt n a := by
  have he : n+1 = n*(1+1/n) := by field_simp
  have hp : 0<1+1/n := by positivity
  have h16 : log (16:ℝ)=2*log 4 := by rw [show (16:ℝ)=4^2 by norm_num,log_pow]; norm_num
  dsimp [rat,lev,qt]
  rw [he,log_div (mul_pos hn hp).ne' ha.ne',log_mul hn.ne' hp.ne',
    log_div (sqrt_pos.mpr hn).ne' (mul_pos (by norm_num) ha).ne',
    log_mul (by norm_num : (4:ℝ)≠0) ha.ne',log_mul (by norm_num : (16:ℝ)≠0) ha.ne',log_sqrt hn.le,h16]
  ring

theorem q40 {n m a b : ℝ} (hm : 0 < m) (hn : m≤n) (ha : 1≤a) (hab : a≤b)
    (hL : 0<lev m b) : qr n a ≤ qr m b := by
  have np := hm.trans_le hn
  have ap : 0<a := zero_lt_one.trans_le ha
  have bp := ap.trans_le hab
  have lorder : lev m b ≤ lev n a := by
    unfold lev
    refine add_le_add ?_ le_rfl
    apply log_le_log (by positivity)
    apply (div_le_div_of_nonneg_right (sqrt_le_sqrt hn) (by positivity : 0 ≤ 4*b)).trans
    exact div_le_div_of_nonneg_left (sqrt_nonneg n) (by positivity) (by linarith)
  have he : qt n a ≤ qt m b := by
    apply add_le_add
    · apply sub_le_sub_right
      exact log_le_log (by positivity) (by linarith)
    · exact log_le_log (by positivity) (by linarith [one_div_le_one_div_of_le hm hn])
  have epos : 0 ≤ qt n a := by
    have h16 : 1 ≤ log (16*a) := by
      apply (le_log_iff_exp_le (by positivity)).mpr
      have := exp_one_lt_three
      linarith
    have hp := log_nonneg (show 1≤1+1/n by have := one_div_pos.mpr np; linarith)
    dsimp [qt]
    linarith
  have ratio (x y : ℝ) (xp : 0<x) (yp : 0<y) (hp : 0<lev x y) :
      2*rat x y/lev x y = 4+2*qt x y/lev x y := by rw [q75 xp yp]; field_simp; ring
  dsimp only [qr]
  rw [ratio n a np ap (hL.trans_le lorder),ratio m b hm bp hL]
  apply mul_le_mul
  · refine add_le_add le_rfl ?_
    exact (div_le_div_of_nonneg_left (by positivity) hL lorder).trans (div_le_div_of_nonneg_right (by linarith) hL.le)
  · refine add_le_add le_rfl ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · positivity [hL.trans_le lorder]
  · positivity [epos.trans he]

theorem q57 {n : ℝ} (hn : 10^12 ≤ n) {a : ℕ} (ha : 1 ≤ a) (hau : a ≤ 1600) :
    qr n a ≤ (q5 a:ℝ)/100 := by
  have tab : ∀ d : Fin 1601, 1 ≤ d.val → ∃ i : Fin 9, d.val ≤ qh i ∧ q5 d.val=q5 (qh i) := by decide +kernel
  obtain ⟨i,hi,hb⟩ := tab ⟨a,by omega⟩ ha
  change a ≤ qh i at hi
  change q5 a = q5 (qh i) at hb
  have LL : lev (10^12) (qh i) = log (zq i)+1/2 := by
    dsimp [lev,zq]; push_cast
    norm_num [show sqrt ((10:ℝ)^12)=10^6 by rw [show (10:ℝ)^12=(10^6)^2 by norm_num,sqrt_sq (by norm_num)]]
  have wr := (q7 (q50 i).2.1).1
  have pos := (Rat.cast_lt (K:=ℝ)).mpr (q50 i).2.2.1
  dsimp only [qo] at pos; push_cast at pos
  have ok : 0<lev (10^12) (qh i) := by rw [LL]; linarith
  refine (q40 (m:=(10:ℝ)^12) (b:=qh i) (by norm_num) hn (by exact_mod_cast ha) (by exact_mod_cast hi) ok).trans ?_
  change _ ≤ (q5 a:ℝ)/100
  rw [hb,qr,LL]
  have hx : rat (10^12) (qh i) = log (xq i) := by simp [rat,xq]
  rw [hx]
  exact q52 i

theorem q65 {n t : ℝ} (ht : 10000 ≤ t) (hc : t^3=n) :
    2*log (n+1) ≤ (56/10000)*t := by
  have hp : 0<t := by linarith
  have hn : (10:ℝ)^12 ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10000) ht 3]
  have nz : 0<n := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<10000))
  rw [log_div hp.ne' (by norm_num)] at h
  have hm := log_le_sub_one_of_pos (show 0<1+1/n by positivity)
  have small : 1/n ≤ (1:ℝ)/10^12 := one_div_le_one_div_of_le (by norm_num) hn
  have he : n+1=n*(1+1/n) := by field_simp
  rw [he,log_mul nz.ne' (by positivity)]
  have hpow := log_pow t 3
  rw [hc] at hpow
  push_cast at hpow
  linarith [q14.2]

theorem q16 {n t a : ℝ} (ht : 10000 ≤ t) (hc : t^3=n) (ha : 1≤a) (hat : a≤t) :
    25 ≤ sqrt n/(4*a) ∧ qr n a ≤ 18 := by
  have ap : 0<a := by linarith
  have tp : 0<t := by linarith
  have np : 0<n := hc ▸ pow_pos tp _
  have harg : sqrt t/4 ≤ sqrt n/(4*a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have id : sqrt n=t*sqrt t := by
      rw [←hc,show t^3=t^2*t by ring,sqrt_mul (sq_nonneg _),sqrt_sq tp.le]
    rw [id]
    nlinarith [mul_le_mul_of_nonneg_right hat (sqrt_nonneg t)]
  have hs : 100 ≤ sqrt t := (le_sqrt (by norm_num) tp.le).mpr (by linarith)
  constructor
  · linarith
  · have hlog := log_le_log (show 0<sqrt t/4 by positivity) harg
    rw [log_div (sqrt_pos.mpr tp).ne' (by norm_num),log_sqrt tp.le] at hlog
    have htlog : 9 ≤ log t := q14.1.trans (log_le_log (by norm_num) ht)
    have L : (2/5)*log t ≤ lev n a := by unfold lev; linarith [q56]
    have Lp : 18/5 ≤ lev n a := by linarith
    have L0 : 0<lev n a := by linarith
    have nx := log_le_sub_one_of_pos (show 0<1+1/n by positivity)
    have no : 100 ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10000) ht 3]
    have ni := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) no
    have hrat : rat n a ≤ 3*log t+1/100 := by
      have he : n+1=n*(1+1/n) := by field_simp
      dsimp [rat]
      rw [he,log_div (by positivity) ap.ne',log_mul np.ne' (by positivity)]
      have hnlog := log_pow t 3
      rw [hc] at hnlog
      push_cast at hnlog
      linarith [log_nonneg ha]
    have hh : 2*rat n a/lev n a ≤ 151/10 := (div_le_iff₀ L0).mpr (by linarith)
    have fac : 1+1/(2*lev n a) ≤ 23/20 := by
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<36/5) (show 36/5≤2*lev n a by linarith)
      linarith
    dsimp [qr]
    exact (mul_le_mul hh fac (by positivity) (by norm_num)).trans (by norm_num)

end A053001.Contamination

namespace A053001.ContaminationTail

open Finset Real A053001.Wheel

noncomputable def g (n : ℕ) : ℝ := if n.Coprime 30 then 1/((n:ℝ)-30) else 0
noncomputable def q6 (n : ℕ) : ℝ := ∑ i ∈ range 30, g (n+i+1)

theorem q41 (b : ℕ) : q6 b-q6 (b+1)=g (b+1)-g (b+31) := by
  have h := sum_range_succ (fun i => g (b+i+1)) 30
  rw [sum_range_succ'] at h
  have he : (∑ i ∈ range 30, g (b+(i+1)+1)) = q6 (b+1) := by
    apply sum_congr rfl; intro i _; congr 1; omega
  simp only [he,add_zero] at h
  change (∑ i ∈ range 30, _) - q6 (b+1) = _
  linarith only [h,show g (b+30+1)=g (b+31) by rfl]

theorem q12 {b : ℕ} (hb : 30 ≤ b) :
    30*(if (b+1).Coprime 30 then 1/((b:ℝ)+1)^2 else 0) ≤ q6 b-q6 (b+1) := by
  rw [q41]
  have he : b+31=(b+1)+30 := by omega
  dsimp only [g]
  simp only [he,Nat.coprime_add_self_left]
  split_ifs with h
  · push_cast
    have hh : 0 < (b:ℝ)+1-30 := by
      have h : (30:ℝ)≤b := by exact_mod_cast hb
      linarith
    have rr : 0 < (b:ℝ)+1 := by positivity
    rw [show (b:ℝ)+1+30-30=(b:ℝ)+1 by ring]
    field_simp
    linarith
  · norm_num

theorem q31 {b : ℕ} (hb : 30 ≤ b) : 0 ≤ q6 b := by
  apply sum_nonneg
  intro i _
  dsimp only [g]
  split_ifs
  · have h : 30 < (b+i+1:ℕ) := by omega
    have h' : (30:ℝ) < (b+i+1:ℕ) := by exact_mod_cast h
    exact div_nonneg (by norm_num) (sub_nonneg.mpr h'.le)
  · rfl

theorem q42 {T : ℝ} (ht : 30<T) : q6 ⌊T⌋₊ ≤ 8/(T-30) := by
  let b := ⌊T⌋₊
  have hb := Nat.lt_floor_add_one T
  have h (i : ℕ) (_ : i∈range 30) : g (b+i+1) ≤
      (if (b+i+1).Coprime 30 then (1:ℝ) else 0) * (1/(T-30)) := by
    dsimp only [g]
    split_ifs
    · rw [one_mul]
      apply one_div_le_one_div_of_le (sub_pos.mpr ht)
      dsimp only [b]
      push_cast
      linarith only [hb,show (0:ℝ) ≤ (i:ℝ) from Nat.cast_nonneg _]
    · simp
  have hc : (∑ i ∈ range 30, if (b+i+1).Coprime 30 then (1:ℝ) else 0) = 8 := by
    exact_mod_cast qx b
  have hh := sum_le_sum h
  rw [←sum_mul,hc] at hh
  dsimp only [q6]
  simpa only [div_eq_mul_inv,one_mul] using hh

theorem qk (T : ℝ) (ht : 30<T) (M : ℕ) :
    (∑ a ∈ (Ioc ⌊T⌋₊ M).filter (fun a => a.Coprime 30), 1/(a:ℝ)^2) ≤ (4/15)/(T-30) := by
  let b := ⌊T⌋₊
  have hb : 30≤b := Nat.le_floor (by simpa only [Nat.cast_ofNat] using ht.le)
  by_cases hm : b≤M
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
    have h (k : ℕ) : 30*(∑ a ∈ Ioc b (b+k), if a.Coprime 30 then 1/(a:ℝ)^2 else 0)
        ≤ q6 b-q6 (b+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [←Nat.add_assoc,sum_Ioc_succ_top (by omega),mul_add]
        have dd := q12 (b:=b+k) (by omega)
        simp only [Nat.cast_add_one] 
        linarith
    rw [sum_filter]
    have hw := q42 ht
    have hcn := q31 (b:=b+v) (by omega)
    change (∑ a ∈ Ioc b (b+v), if a.Coprime 30 then 1/(a:ℝ)^2 else 0) ≤ _
    have hr := h v
    change q6 b ≤ 8/(T-30) at hw
    have top : (4/15:ℝ)/(T-30) = (8/(T-30))/30 := by ring
    rw [top]
    linarith only [hr,hcn,hw]
  · have he : Ioc ⌊T⌋₊ M = ∅ := Ioc_eq_empty_of_le (by change M≤b; omega)
    rw [he]; simp; positivity

end A053001.ContaminationTail

namespace A053001.ContaminationPairs

open Finset Real ArithmeticFunction A053001.LiouvilleSieve
open scoped ArithmeticFunction

def q25 (N : ℕ) := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
def qj (N : ℕ) := (Icc 2 (N+1)).filter (fun a => a.Coprime 30)
def q1 (N a : ℕ) := (Ioc (N^2/a^2) ((N^2+2*N)/a^2)).filter (fun p => p.Prime ∧ p.Coprime 30)

noncomputable def raw (k : ℕ) : ℝ := ∑ a ∈ k.divisorsAntidiagonal,
  if IsSquare a.1 ∧ (a.1 ≠ 1 ∨ ¬a.2.Prime) then Λ a.2 else 0

theorem q63 {k : ℕ} (hs : ¬ IsSquare k) : raw k ≤ qc k := by
  rw [q4 hs]
  apply sum_le_sum
  intro b _
  by_cases h : IsSquare b.1 <;> simp only [h,true_and,if_true,false_and,if_false,le_refl]
  split_ifs <;> simp [vonMangoldt_nonneg]

theorem q61 {k : ℕ} (hk : k.Prime) : raw k=0 := by
  apply sum_eq_zero
  rintro ⟨s,m⟩ h
  obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change s*m=k at he
  have hd : s∣k := ⟨m,he.symm⟩
  rcases (Nat.dvd_prime hk).mp hd with rfl|rfl
  · simp only [one_mul] at he
    simp [he,hk]
  · have hm : m=1 := Nat.mul_left_cancel hk.pos (by simpa using he)
    simp [hm]

theorem q15 {N k : ℕ} (hk : k ∈ q25 N) : ¬ IsSquare k := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hk).1
  rintro ⟨r,rfl⟩
  rcases le_or_gt r N with h|h
  · exact (not_le_of_gt hl) (by simpa [pow_two] using Nat.mul_le_mul h h)
  · exact (not_le_of_gt hu) (by simpa [pow_two] using Nat.mul_le_mul h h)

theorem q44 {N k : ℕ} (hk : k∈q25 N) (hp : 0<raw k) :
    ∃ a ∈ qj N, ∃ p ∈ q1 N a, k=p*a^2 := by
  have hs := q15 hk
  obtain ⟨p,a,pp,ha⟩ := (q11 hs).mp (hp.trans_le (q63 hs))
  have hcomp : ¬k.Prime := fun h => (ne_of_gt hp) (q61 h)
  obtain ⟨hsz,hcop⟩ := mem_filter.mp hk
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hsz
  rw [ha,Nat.coprime_mul_iff_left] at hcop
  have ap : 0<a := by
    by_contra! he
    have hz : a=0 := by omega
    simp [hz] at ha
    omega
  have a2 : 2≤a := by
    by_contra! he
    have ho : a=1 := by omega
    simp [ho] at ha
    exact hcomp (ha ▸ pp)
  have cop : a.Coprime 30 := hcop.2.coprime_dvd_left (dvd_pow_self _ (by decide : 2≠0))
  have sqpos := pow_pos ap 2
  have ale : a≤N+1 := by
    by_contra! hh
    have h1 := Nat.pow_le_pow_left hh.le 2
    have h2 := Nat.mul_le_mul_right (a^2) pp.one_le
    nlinarith
  refine ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨a2,ale⟩,cop⟩,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,pp,hcop.1⟩,ha⟩
  · exact (Nat.div_lt_iff_lt_mul sqpos).mpr (ha ▸ hl)
  · apply (Nat.le_div_iff_mul_le sqpos).mpr
    nlinarith

noncomputable def W (N : ℕ) (t : ℝ) (a p : ℕ) : ℝ :=
  if (a:ℝ)≤t then Real.log p else 2*Real.log ((N:ℝ)+1)

theorem q39 {N p : ℕ} (t : ℝ) (a : ℕ) (hp : p.Prime) : 0≤W N t a p := by
  dsimp [W]
  split_ifs
  · exact log_nonneg (by exact_mod_cast hp.one_le)
  · have hh := log_nonneg (show 1≤(N:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) N])
    linarith

theorem q59 {N k a p : ℕ} (t : ℝ) (_tpos : 1≤t) (ht : t^3=N)
    (hk : k∈q25 N) (ha : a∈qj N) (hp : p∈q1 N a) (h : k=p*a^2) :
    raw k ≤ W N t a p := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hk).1
  have pp := (mem_filter.mp hp).2.1
  have ap : 0<a := by have := (mem_Icc.mp (mem_filter.mp ha).1).1; omega
  have hs := q15 hk
  apply (q63 hs).trans
  dsimp only [W]
  split_ifs with small
  · have nd : ¬p∣a := by
      intro dv
      have ple := Nat.le_of_dvd ap dv
      have hbd : k≤a^3 := by rw [h]; nlinarith [Nat.mul_le_mul_right (a^2) ple]
      have ale := pow_le_pow_left₀ (by positivity : (0:ℝ)≤a) small 3
      have kN : k ≤ N := by exact_mod_cast (show (k:ℝ)≤N from (by exact_mod_cast hbd : (k:ℝ)≤(a:ℝ)^3) |>.trans (ale.trans ht.le))
      have hn := Nat.le_self_pow (by decide : 2≠0) N
      omega
    rw [h,qf pp ap.ne' nd]
  · have hl' : 0<(k:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hl
    have hh : (k:ℝ) ≤ ((N:ℝ)+1)^2 := by exact_mod_cast hu.le
    have hlog := log_le_log hl' hh
    rw [log_pow] at hlog
    exact (q19 hs).trans (by simpa using hlog)

theorem q70 (N : ℕ) (t : ℝ) (tpos : 1≤t) (ht : t^3=N) :
    (∑ k ∈ q25 N, raw k) ≤ ∑ a ∈ qj N, ∑ p ∈ q1 N a, W N t a p := by
  classical
  let h (k a p : ℕ) := if k = p*a^2 then W N t a p else 0
  have hp0 (k a p : ℕ) (hp : p∈q1 N a) : 0 ≤ h k a p := by
    dsimp [h]; split_ifs <;> first | exact q39 t a (mem_filter.mp hp).2.1 | rfl
  have ha0 (k a : ℕ) : 0≤∑ p ∈ q1 N a, h k a p := sum_nonneg (fun p hp => hp0 k a p hp)
  have per (k : ℕ) (hk : k∈q25 N) : raw k ≤ ∑ a ∈ qj N, ∑ p ∈ q1 N a, h k a p := by
    by_cases pos : 0<raw k
    · obtain ⟨a,ha,p,hp,he⟩ := q44 hk pos
      have ww : W N t a p = h k a p := by simp [h,he]
      exact (q59 t tpos ht hk ha hp he).trans (ww ▸
        (single_le_sum (fun i hi => hp0 k a i hi) hp).trans (single_le_sum (fun j _ => ha0 k j) ha))
    · exact (le_of_not_gt pos).trans (sum_nonneg fun a _ => ha0 k a)
  refine (sum_le_sum per).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  dsimp only [h]
  rw [sum_ite_eq']
  split_ifs
  · rfl
  · exact q39 t a (mem_filter.mp hp).2.1

end A053001.ContaminationPairs

namespace A053001.Contamination

open Finset Real A053001.ContaminationPairs A053001.ContaminationSieve A053001.ContaminationTail

theorem qb {N a p : ℕ} (ap : 0<a) (hp : p∈q1 N a) :
    N^2 < p*a^2 ∧ p*a^2 ≤ N^2+2*N := by
  have h := mem_Ioc.mp (mem_filter.mp hp).1
  exact ⟨(Nat.div_lt_iff_lt_mul (pow_pos ap 2)).mp h.1,
    (Nat.le_div_iff_mul_le (pow_pos ap 2)).mp h.2⟩

theorem qm (N a : ℕ) :
    Ioc ⌊(N:ℝ)^2/(a:ℝ)^2⌋₊ ⌊(N:ℝ)^2/(a:ℝ)^2+2*N/(a:ℝ)^2⌋₊ =
    Ioc (N^2/a^2) ((N^2+2*N)/a^2) := by
  rw [←add_div]
  have e1 : (N:ℝ)^2=(↑(N^2):ℝ) := by push_cast; rfl
  have e2 : (a:ℝ)^2=(↑(a^2):ℝ) := by push_cast; rfl
  have e3 : (N:ℝ)^2+2*N=(↑(N^2+2*N:ℕ):ℝ) := by push_cast; rfl
  rw [e3,e1,e2]
  simp only [Nat.floor_div_natCast,Nat.floor_natCast]

theorem q66 {N a : ℕ} {t : ℝ} (ht : 10000≤t) (hc : t^3=N)
    (ha : a∈qj N) (hat : (a:ℝ)≤t) :
    (∑ p ∈ q1 N a, Real.log p) ≤ (2*N)*(qr N a)/(a:ℝ)^2 := by
  have ap : 0<a := by have := (mem_Icc.mp (mem_filter.mp ha).1).1; omega
  have a1 : 1≤(a:ℝ) := by exact_mod_cast ap
  have ar : 0<(a:ℝ) := by exact_mod_cast ap
  have nt : t ≤ (N:ℝ) := by nlinarith [mul_nonneg (show 0≤t-1 by linarith) (show 0≤t^2+t by positivity [show 0≤t by linarith])]
  have n1 : 1≤(N:ℝ) := a1.trans (hat.trans nt)
  have nr : 0<(N:ℝ) := by linarith
  let x := (N:ℝ)^2/(a:ℝ)^2
  let y := 2*(N:ℝ)/(a:ℝ)^2
  let z := sqrt N/(4*a)
  have zlb : 25≤z := (q16 ht hc a1 hat).1
  have arm : 1≤(N:ℝ)/a := (le_div_iff₀ ar).mpr (by linarith)
  have zx : z≤x := by
    have hsq : sqrt N ≤ (N:ℝ) := sqrt_le_iff.mpr ⟨nr.le,by nlinarith [mul_nonneg (sub_nonneg.mpr n1) nr.le]⟩
    calc z ≤ (N:ℝ)/a := (div_le_div_of_nonneg_right hsq (by positivity : 0≤4*(a:ℝ))).trans
                            (div_le_div_of_nonneg_left nr.le ar (by linarith))
         _ ≤ ((N:ℝ)/a)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr arm) (zero_le_one.trans arm)]
         _ = x := div_pow _ _ _
  have q2 := qy x y z (by dsimp [x]; positivity) (by dsimp [y]; positivity) (by linarith) zx
  have sub : q1 N a ⊆ (Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter Nat.Prime := by
    dsimp only [x,y]; rw [qm]
    intro p h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have q2' := (show ((q1 N a).card:ℝ) ≤ (((Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter Nat.Prime).card:ℝ)
    by exact_mod_cast card_le_card sub).trans q2
  have logp (p : ℕ) (h : p∈q1 N a) : Real.log p ≤ 2*rat N a := by
    have h1 := (qb ap h).2
    have pp := (mem_filter.mp h).2.1
    have ppos : 0<(p:ℝ) := by exact_mod_cast pp.pos
    have h2 : (p:ℝ)*a^2 ≤ (N:ℝ)^2+2*N := by exact_mod_cast h1
    have hh : (p:ℝ) ≤ (((N:ℝ)+1)/a)^2 := by rw [div_pow]; apply (le_div_iff₀ (sq_pos_of_pos ar)).mpr; nlinarith
    simpa only [log_pow,Nat.cast_ofNat,rat] using log_le_log ppos hh
  have rpos : 0 ≤ rat N a := by apply log_nonneg; apply (le_div_iff₀ ar).mpr; linarith [hat.trans nt]
  have hsum := (q1 N a).sum_le_card_nsmul (fun p => Real.log p) (2*rat N a) logp
  rw [nsmul_eq_mul] at hsum
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_right q2' (by positivity)).trans
  change (y/lev N a+(4*z/lev N a)^2)*(2*rat N a) ≤ _
  have zsq : (4*z)^2 = (N:ℝ)/(a:ℝ)^2 := by
    dsimp [z]
    rw [show 4*(sqrt N/(4*a))=sqrt N/a by ring,div_pow,sq_sqrt nr.le]
  rw [div_pow,zsq]
  dsimp only [qr,y]
  apply le_of_eq
  ring

noncomputable def low (N : ℕ) (t : ℝ) := (qj N).filter (fun a : ℕ => (a:ℝ)≤t)
noncomputable def mid (N : ℕ) (t : ℝ) := (qj N).filter (fun a : ℕ => t < (a:ℝ) ∧ (a:ℝ)≤t^2)
noncomputable def qu (N : ℕ) (t : ℝ) := (qj N).filter (fun a : ℕ => t^2 < (a:ℝ))

theorem q74 {N : ℕ} {t : ℝ} (ht : 10000≤t) (hc : t^3=N) :
    (∑ a ∈ low N t, ∑ p ∈ q1 N a, W N t a p) ≤
      (2*(N:ℝ))*(27302/100000 + 18*(4/15)/(1600-30)) := by
  classical
  let S := low N t
  have nr : (10:ℝ)^12 ≤ N := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10000) ht 3]
  have est (a : ℕ) (ha : a∈S) :
    (∑ p ∈ q1 N a,W N t a p) ≤ (2*(N:ℝ))*
       (if a≤1600 then q5 a/(100*(a:ℝ)^2) else 18/(a:ℝ)^2) := by
    obtain ⟨hA,hat⟩ := mem_filter.mp ha
    have ap : 1≤a := by have := (mem_Icc.mp (mem_filter.mp hA).1).1; omega
    simp only [W,if_pos hat]
    apply (q66 ht hc hA hat).trans
    split_ifs with h
    · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (q57 nr ap h) (by positivity : (0:ℝ)≤2*N)) (sq_nonneg (a:ℝ))
      convert hh using 1; ring
    · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (q16 ht hc (by exact_mod_cast ap) hat).2 (by positivity : (0:ℝ)≤2*N)) (sq_nonneg (a:ℝ))
      convert hh using 1; ring
  refine (sum_le_sum est).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (∑ a ∈ S, if a≤1600 then (q5 a:ℝ)/(100*a^2) else 18/(a:ℝ)^2) =
      (∑ a ∈ S.filter (fun a => a≤1600), (q5 a:ℝ)/(100*a^2)) +
      (∑ a ∈ S.filter (fun a => ¬a≤1600), 18/(a:ℝ)^2) from by
        rw [sum_filter,sum_filter,←sum_add_distrib]; apply sum_congr rfl; intro a _; split_ifs <;> simp]
  apply add_le_add
  · have sub : S.filter (fun a => a≤1600) ⊆ (Icc 2 1600).filter (fun a => a.Coprime 30) := by
      intro a ha; obtain ⟨hs,hu⟩ := mem_filter.mp ha
      obtain ⟨hpair,hcop⟩ := mem_filter.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpair).1,hu⟩,hcop⟩
    have hf := (Rat.cast_lt (K:=ℝ)).mpr q43
    push_cast at hf
    exact (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans hf.le
  · have sub : S.filter (fun a => ¬a≤1600) ⊆ (Ioc 1600 (N+1)).filter (fun a => a.Coprime 30) := by
      intro a ha; obtain ⟨hs,hu⟩ := mem_filter.mp ha
      obtain ⟨hpair,hcop⟩ := mem_filter.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hpair).2⟩,hcop⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (qk 1600 (by norm_num) (N+1)) (by norm_num : (0:ℝ)≤18)
    norm_num only [Nat.floor_ofNat] at h
    rw [mul_sum] at h
    convert h using 1
    · apply sum_congr rfl; intro a _; ring
    · ring

end A053001.Contamination

namespace A053001.Contamination

open Finset Real A053001.ContaminationPairs A053001.ContaminationSieve A053001.ContaminationTail A053001.Wheel

noncomputable def qe (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter (fun a => a.Coprime 30)

theorem qw {x : ℝ} (hx : 0≤x) : ((qe x).card:ℝ) ≤ 4*x/15+1 := by
  have hc := q53 0 ⌊x⌋₊
  rw [zero_add] at hc
  have hh := (abs_le.mp (q32 hx)).2
  rw [hc] at hh
  dsimp only [qe]
  linarith

theorem q47 (N a : ℕ) :
    ((q1 N a).card:ℝ) ≤ 2*(N:ℝ)/(a:ℝ)^2+1 := by
  let x := (N:ℝ)^2/(a:ℝ)^2
  let y := 2*(N:ℝ)/(a:ℝ)^2
  have sub : q1 N a ⊆ Ioc ⌊x⌋₊ ⌊x+y⌋₊ := by
    dsimp only [x,y]; rw [qm]; exact filter_subset _ _
  have hh : ((q1 N a).card:ℝ) ≤ ((Ioc ⌊x⌋₊ ⌊x+y⌋₊).card:ℝ) := by exact_mod_cast card_le_card sub
  have hx : 0≤x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hu := Nat.floor_le (add_nonneg hx hy)
  have hl := Nat.lt_floor_add_one x
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : x≤x+y))] at hh
  change _ ≤ y+1
  linarith

theorem q60 {N : ℕ} {t : ℝ} (ht : 10000≤t) :
    (∑ a ∈ mid N t, ((q1 N a).card:ℝ)) ≤
      (2*(N:ℝ))*(4/15)/(t-30) + (4*(t^2+1)/15+1) := by
  let S := mid N t
  have sub : S ⊆ (Ioc ⌊t⌋₊ (N+1)).filter (fun a => a.Coprime 30) := by
    intro a ha
    obtain ⟨hA,hT,_⟩ := mem_filter.mp ha
    obtain ⟨hpair,hc⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(mem_Icc.mp hpair).2⟩,hc⟩
    have hf := Nat.floor_le (show 0≤t by linarith)
    exact_mod_cast (hf.trans_lt hT)
  have short : S ⊆ qe (t^2+1) := by
    intro a ha
    obtain ⟨hA,_,hT⟩ := mem_filter.mp ha
    obtain ⟨hpair,hc⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Icc.mp hpair).1; omega,Nat.le_floor (by linarith)⟩,hc⟩
  have hcard := (show (S.card:ℝ) ≤ ((qe (t^2+1)).card:ℝ) by exact_mod_cast card_le_card short).trans
    (qw (by positivity))
  have hr := (sum_le_sum_of_subset_of_nonneg (f:=fun a:ℕ => 1/(a:ℝ)^2) sub (by intros; positivity)).trans
    (qk t (by linarith) (N+1))
  have hh := sum_le_sum (fun a (_ : a∈S) => q47 N a)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  have he : (∑ a ∈ S, 2*(N:ℝ)/(a:ℝ)^2) = (2*(N:ℝ))*(∑ a ∈ S, 1/(a:ℝ)^2) := by
    rw [mul_sum]; apply sum_congr rfl; intro a _; ring
  rw [he] at hh
  change (∑ a ∈ S, _) ≤ _
  have bound := add_le_add (mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ)≤2*N)) hcard
  rw [mul_div_assoc]
  exact hh.trans bound

theorem q62 {N a b p : ℕ} (ap : 0<a) (bp : 0<b) (h1 : p∈q1 N a) (h2 : p∈q1 N b)
    (hab : a<b) : False := by
  obtain ⟨hl,_⟩ := qb ap h1
  obtain ⟨_,hu⟩ := qb bp h2
  have pp := (mem_filter.mp h1).2.1
  have pa : N < p*a := by
    by_contra! he
    have hA := Nat.pow_le_pow_left he 2
    have hB := Nat.mul_le_mul_right (p*a^2) pp.one_le
    nlinarith
  have hpow := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (show a+1≤b from hab) 2)
  nlinarith

theorem q58 {N : ℕ} {t : ℝ} (ht : 10000≤t) (hc : t^3=N) :
    (∑ a ∈ qu N t, ((q1 N a).card:ℝ)) ≤ 4*(t^2+1)/15+1 := by
  classical
  let S := (qu N t).sigma (q1 N)
  have qn {a p : ℕ} (ha : a∈qu N t) (hp : p∈q1 N a) : p∈qe (t^2+1) := by
    obtain ⟨hA,hT⟩ := mem_filter.mp ha
    have ap : 0<a := by have := (mem_Icc.mp (mem_filter.mp hA).1).1; omega
    have pp := (mem_filter.mp hp).2.1
    obtain ⟨_,hu⟩ := qb ap hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,Nat.le_floor ?_⟩,(mem_filter.mp hp).2.2⟩
    have hur : (p:ℝ)*a^2 ≤ (N:ℝ)^2+2*N := by exact_mod_cast hu
    rw [←hc] at hur
    have hpow := pow_le_pow_left₀ (sq_nonneg t) hT.le 2
    by_contra! hgt
    have h1 := mul_lt_mul_of_pos_right hgt (by positivity [show 0<t by linarith] : 0 < (t^2)^2)
    have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (p:ℝ) by positivity)
    have h3 := mul_nonneg (show 0≤t-2 by linarith) (show 0≤t^3 by positivity [show 0<t by linarith])
    nlinarith
  have q2 := card_le_card_of_injOn (s:=S) (t:=qe (t^2+1)) (fun b => b.2) (by
    rintro ⟨a,p⟩ h
    exact qn (mem_sigma.mp h).1 (mem_sigma.mp h).2) (by
    rintro ⟨a,p⟩ h ⟨b,q⟩ h' he
    change p=q at he
    subst q
    obtain ⟨hA,h1⟩ := mem_sigma.mp h
    obtain ⟨hB,h2⟩ := mem_sigma.mp h'
    have ap : 0<a := Nat.lt_of_lt_of_le (by decide : 0<2) (mem_Icc.mp (mem_filter.mp (mem_filter.mp hA).1).1).1
    have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) (mem_Icc.mp (mem_filter.mp (mem_filter.mp hB).1).1).1
    rcases lt_trichotomy a b with hab|rfl|hba
    · exact False.elim (q62 ap bp h1 h2 hab)
    · rfl
    · exact False.elim (q62 bp ap h2 h1 hba))
  change ((qu N t).sigma (q1 N)).card ≤ _ at q2
  rw [card_sigma] at q2
  exact (show (∑ a ∈ qu N t, ((q1 N a).card:ℝ)) ≤ ((qe (t^2+1)).card:ℝ) by exact_mod_cast q2).trans
    (qw (by positivity))

end A053001.Contamination

namespace A053001.Contamination

open Finset Real A053001.ContaminationPairs

theorem q45 (N : ℕ) (t : ℝ) (ht : 1≤t) (F : ℕ → ℝ) :
    (∑ a ∈ qj N,F a) = (∑ a ∈ low N t,F a) + (∑ a ∈ mid N t,F a) + (∑ a ∈ qu N t,F a) := by
  classical
  have hT : t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (zero_le_one.trans ht)]
  dsimp only [low,mid,qu]
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : (a:ℝ)≤t
  · simp [h,not_lt.mpr h,not_lt.mpr (h.trans hT)]
  · by_cases h' : (a:ℝ)≤t^2
    · simp [h,h',lt_of_not_ge h,not_lt.mpr h']
    · simp [h,h',lt_of_not_ge h']

theorem q30 {n t : ℝ} (ht : 10000≤t) (hc : t^3=n) :
    ((2*n)*(4/15)/(t-30)+2*(4*(t^2+1)/15+1))*(2*log (n+1)) ≤ (2*n)*(31/10000) := by
  have tp : 0<t := by linarith
  have np : 0<n := hc ▸ pow_pos tp _
  have diff : 0<t-30 := by linarith
  have rat : (4/15:ℝ)/(t-30) ≤ (27/100)/t := by
    apply (div_le_div_iff₀ diff tp).mpr
    linarith
  have c : 2*(4*(t^2+1)/15+1) ≤ (54/100)*t^2 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10000) ht 2]
  have num : (2*n)*(4/15)/(t-30)+2*(4*(t^2+1)/15+1) ≤ (2*n)*((27/100)/t)+(54/100)*t^2 := by
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left rat (by positivity)) c
  have hh := mul_le_mul num (q65 ht hc) (by have := log_nonneg (show 1≤n+1 by linarith); positivity) (by positivity)
  refine hh.trans ?_
  rw [←hc]
  field_simp
  nlinarith only [pow_nonneg tp.le 4, pow_nonneg tp.le 3]

theorem q64 {N : ℕ} {t : ℝ} (ht : 10000≤t) (hc : t^3=N) :
    (∑ k ∈ q25 N, raw k) ≤ 14*(N:ℝ)/25 := by
  have t1 : 1≤t := by linarith
  have t2 : t≤t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (zero_le_one.trans t1)]
  let w := 2*log ((N:ℝ)+1)
  have wp : 0≤w := by dsimp [w]; have h := log_nonneg (show 1≤(N:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) N]); positivity
  have counts (A : Finset ℕ) (h : ∀ a ∈ A, t < (a:ℝ)) :
      (∑ a ∈ A, ∑ p ∈ q1 N a, W N t a p) = (∑ a ∈ A, ((q1 N a).card:ℝ))*w := by
    rw [sum_mul]; apply sum_congr rfl; intro a ha
    simp [W,not_le.mpr (h a ha),w]
  have md := counts (mid N t) (fun a ha => (mem_filter.mp ha).2.1)
  have hi := counts (qu N t) (fun a ha => lt_of_le_of_lt t2 (mem_filter.mp ha).2)
  refine (q70 N t t1 hc).trans ?_
  rw [q45 N t t1,md,hi,add_assoc,←add_mul]
  have cnt := add_le_add (q60 (N:=N) ht) (q58 ht hc)
  have c : (∑ a ∈ mid N t, ((q1 N a).card:ℝ)) + (∑ a ∈ qu N t, ((q1 N a).card:ℝ)) ≤
      (2*(N:ℝ))*(4/15)/(t-30)+2*(4*(t^2+1)/15+1) := by linarith only [cnt]
  have tail := (mul_le_mul_of_nonneg_right c wp).trans (q30 ht hc)
  linarith only [q74 ht hc,tail,Nat.cast_nonneg (α:=ℝ) N]

theorem q18 : OMA.R_oeis_a053001_R2.H3 := by
  intro N hN
  let t := (N:ℝ)^(1/3:ℝ)
  have nn : 0≤(N:ℝ) := by positivity
  have tp : 0≤t := rpow_nonneg nn _
  have cube : t^3=N := by
    dsimp [t]
    rw [←rpow_natCast,←rpow_mul nn]
    norm_num
  have hn : (10:ℝ)^12 ≤ N := by exact_mod_cast hN
  have ht : 10000≤t := by
    by_contra! he
    have smaller := pow_lt_pow_left₀ he tp (by decide : 3≠0)
    nlinarith
  exact q64 ht cube

end A053001.Contamination

theorem OMA.solution : OMA.R_oeis_a053001_R2.H3 :=
  A053001.Contamination.q18
