import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
The finite reciprocal-sum argument and core were proposed in desk note 374256
and PR 90229. This proof uses the first forcing integer cutoff at each node,
with the weaker binary-exponent lower bound 48. All 217 nodes are discharged
by kernel reduction, and every rejected candidate has an explicit proper divisor.
-/

/- The finite-core abundance estimate behind @Katsurado's proposed reciprocal
bound for the ten-factor family, PR #90229 and desk note 374256. -/

namespace OMA.ThinTailPressure
open Finset

/-- A harmonic upper bound yields an upper bound for a product. -/
theorem product_upper (T : Finset ℕ) (w : ℕ → ℚ) (nonneg : ∀p∈T, 0≤w p) :
    (∏p∈T,(1+w p))*(1-∑p∈T,w p) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have non (q : ℕ) (hq : q∈T) := nonneg q (mem_insert_of_mem hq)
    have rest := ih non
    have wp := nonneg p (mem_insert_self _ _)
    have wt := sum_nonneg non
    have prod : 0 ≤ ∏q∈T,(1+w q) := prod_nonneg (fun q hq => by linarith [non q hq])
    rw [sum_insert hp,prod_insert hp]
    nlinarith only [rest,mul_nonneg prod (mul_nonneg wp (add_nonneg wt wp))]


end OMA.ThinTailPressure

namespace OMA.ThinTailForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem unique_supplier {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n)
    (hr : r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n)
    (hq : q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n)
    (q2 : q ≠ 2) (dqp : q ∣ p+1) (dqr : q ∣ r+1) : p = r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have exp_one (t : ℕ) (ht : t.Prime ∧ t ∣ n ∧ ¬ t^2 ∣ n) : n.factorization t = 1 := by
    have hpos : 1 ≤ n.factorization t :=
      (ht.1.pow_dvd_iff_le_factorization hn0).mp (by simpa using ht.2.1)
    have hlt : ¬ 2 ≤ n.factorization t := fun h =>
      ht.2.2 ((ht.1.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  by_contra hne
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp.1.mem_primeFactors hp.2.1 hn0,
      Finset.singleton_subset_iff.mpr (hr.1.mem_primeFactors hr.2.1 hn0)⟩
  have hprod := Finset.prod_dvd_prod_of_subset {p, r} n.primeFactors
    (fun t => 1 + t^n.factorization t) hsub
  rw [Finset.prod_pair hne, exp_one p hp, exp_one r hr, pow_one, pow_one,
    prod_eq_two_mul hn] at hprod
  have hsq : q^2 ∣ 2*n := by
    rw [sq]
    exact (mul_dvd_mul (by simpa [Nat.add_comm] using dqp)
      (by simpa [Nat.add_comm] using dqr)).trans hprod
  have hco := ((Nat.coprime_primes hq.1 Nat.prime_two).mpr q2).pow_left 2
  exact hq.2.2 (hco.dvd_of_dvd_mul_left hsq)



end OMA.ThinTailForest

open Finset

namespace OMA.ThinOddMersennes

private theorem geometric (I : Finset ℕ) : (∑ k ∈ I, (1/4 : ℚ)^k) ≤ 4/3 := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range I
  have s (m : ℕ) : (∑ k ∈ range m, (1/4 : ℚ)^k) = 4/3*(1-(1/4:ℚ)^m) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ range n, (1/4 : ℚ)^k := sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)
    _ ≤ _ := by rw [s]; have := pow_nonneg (by norm_num : (0:ℚ)≤1/4) n; linarith

/-- A finite tail of distinct shifted powers of two has a uniform geometric majorant. -/
theorem dyadic (L : Finset ℕ) {b : ℕ} (hb : 2 < b)
    (hpow : ∀ q ∈ L, ∃ k : ℕ, q+1=b*4^k) :
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)-1)) ≤ 4/(3*((b:ℚ)-2)) := by
  classical
  let K (q : ℕ) := if h : q ∈ L then (hpow q h).choose else 0
  have value (q : ℕ) (h : q∈L) : q+1=b*4^K q := by
    simpa only [K,dif_pos h] using (hpow q h).choose_spec
  have inj : Set.InjOn K (L : Set ℕ) := by
    intro p hp q hq he
    have u := value p hp
    rw [he] at u
    have v := value q hq
    omega
  have den : (0 : ℚ) < (b:ℚ)-2 := sub_pos.mpr (by exact_mod_cast hb)
  calc
    _ ≤ ∑ q ∈ L, (1/((b:ℚ)-2))*(1/4:ℚ)^K q := by
      apply sum_le_sum
      intro q hq
      have eqn : (q:ℚ)+1=(b:ℚ)*(4:ℚ)^K q := by exact_mod_cast value q hq
      have pospow : (1:ℚ)≤4^K q := one_le_pow₀ (by norm_num)
      calc
        _ ≤ 1/(((b:ℚ)-2)*(4:ℚ)^K q) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith only [eqn,pospow])
        _ = _ := by simp [one_div,mul_inv_rev,inv_pow]; ring
    _ = (1/((b:ℚ)-2))* ∑ k ∈ L.image K, (1/4:ℚ)^k := by rw [sum_image inj,mul_sum]
    _ ≤ (1/((b:ℚ)-2))*(4/3) := mul_le_mul_of_nonneg_left (geometric _) (by positivity)
    _ = _ := by field_simp

/-- If all eligible exponents are at least the odd integer d, distinct Mersenne
primes lie on the geometric progression with shifted values 2^d·4^k. -/
theorem harmonic {T d : ℕ} (L : Finset ℕ) (hT : 3 ≤ T) (hd : 1 < d) (odd : Odd d)
    (cut : ∀ j : ℕ, Odd j → j < d → 2^j ≤ T+1)
    (hp : ∀ q∈L, q.Prime) (hmin : ∀ q∈L, T < q)
    (hpow : ∀ q∈L, ∃ j : ℕ, q+1=2^j) :
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)-1)) ≤ 4/(3*((2:ℚ)^d-2)) := by
  have hb : 2 < (2:ℕ)^d := by
    have u := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 2 ≤ d by omega)
    omega
  refine (dyadic L hb ?_).trans_eq (by norm_cast)
  intro q hq
  obtain ⟨j,he⟩ := hpow q hq
  have small := hmin q hq
  have j2 : 2 < j := by
    by_contra! low
    have u := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) low
    norm_num at u
    omega
  have prime : (2^j-1:ℕ).Prime := by rw [←he,Nat.add_sub_cancel]; exact hp q hq
  have primej := (Nat.prime_of_pow_sub_one_prime (by omega : j ≠ 1) prime).2
  have oddj := primej.odd_of_ne_two (by omega)
  have lower : d ≤ j := by
    by_contra! less
    have := cut j oddj less
    omega
  refine ⟨(j-d)/2, he.trans ?_⟩
  have shift : j = d+2*((j-d)/2) := by
    obtain ⟨r,hr⟩ := oddj
    obtain ⟨s,hs⟩ := odd
    omega
  calc
    (2:ℕ)^j = 2^(d+2*((j-d)/2)) := congrArg (2^·) shift
    _ = _ := by rw [pow_add,pow_mul]; norm_num

end OMA.ThinOddMersennes

namespace OMA.ThinSmoothWord

open Finset

private theorem pair_sum {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    ∑ u ∈ A ×ˢ B, f u.1*g u.2 = (∑ x ∈ A, f x)*(∑ y ∈ B, g y) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

private theorem word_cover (S : Finset ℕ) (h : ℚ) (hp : 0<h) (hlt : h<1)
    (hS : (∑ z ∈ S, (z:ℚ)⁻¹) ≤ h) (n : ℕ) :
    ∃ D : Finset (List ℕ), (∀ l : List ℕ, l.length ≤ n → (∀z∈l,z∈S) → l∈D) ∧
      (∑ l ∈ D, (l.prod:ℚ)⁻¹) ≤ 1/(1-h) := by
  have hd : 0<1-h := by linarith
  induction n with
  | zero =>
    refine ⟨{[]},?_,?_⟩
    · intro l hl _
      have he : l=[] := List.length_eq_zero_iff.mp (by omega)
      simp [he]
    · simp only [Finset.sum_singleton, List.prod_nil, Nat.cast_one, inv_one]
      apply (le_div_iff₀ hd).mpr
      linarith
  | succ n ih =>
    obtain ⟨D,cover,ih⟩ := ih
    refine ⟨insert [] ((S ×ˢ D).image (fun u => u.1::u.2)),?_,?_⟩
    · intro l hl hs
      cases l with
      | nil => simp
      | cons z l =>
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_image.mpr
        refine ⟨(z,l),Finset.mem_product.mpr ⟨hs _ (by simp),cover l (by simpa using hl) ?_⟩,rfl⟩
        intro v hv
        exact hs _ (by simp [hv])
    · have inj : Set.InjOn (fun u : ℕ × List ℕ => u.1 :: u.2) (↑(S ×ˢ D)) := by
        rintro ⟨z,l⟩ _ ⟨v,k⟩ _ he
        simpa using he
      have hnil : [] ∉ (S ×ˢ D).image (fun u => u.1 :: u.2) := by simp
      rw [Finset.sum_insert hnil, Finset.sum_image inj]
      simp only [List.prod_nil, Nat.cast_one, inv_one, List.prod_cons, Nat.cast_mul, mul_inv_rev]
      rw [show (∑ u ∈ S ×ˢ D, (u.2.prod:ℚ)⁻¹*(u.1:ℚ)⁻¹)
          = (∑ u ∈ S ×ˢ D, (u.1:ℚ)⁻¹*(u.2.prod:ℚ)⁻¹) by
            apply Finset.sum_congr rfl; intro _ _; exact mul_comm ..]
      rw [pair_sum S D (fun z => (z:ℚ)⁻¹) (fun l => (l.prod:ℚ)⁻¹)]
      calc
        _ ≤ 1+h*(1/(1-h)) := add_le_add_right
          (mul_le_mul hS ih (Finset.sum_nonneg (fun _ _ => by positivity)) hp.le) 1
        _ = 1/(1-h) := by field_simp; ring

private theorem dyadic_mass (n : ℕ) : (∑ i ∈ range n, (1/2:ℚ)^(i+1)) ≤ 1 := by
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  have h := geom_sum_mul (1/2:ℚ) n
  have pos : 0 ≤ (1/2:ℚ)^n := by positivity
  linarith

/-- Each shift uses a positive dyadic exponent and a nonempty word in S.
The estimate includes the conversion from 1/(q+1) to 1/(q-1). -/
theorem bound (S Q : Finset ℕ) (h : ℚ) (hp : 0<h) (hlt : h<1)
    (hS : (∑ z ∈ S, (z:ℚ)⁻¹) ≤ h) (hmin : ∀ z∈S, 1/h ≤ (z:ℚ))
    (repr : ∀ q ∈ Q, ∃ (i : ℕ) (l : List ℕ), l≠[] ∧
      (∀ z ∈ l, z∈S) ∧ q+1=2^(i+1)*l.prod) :
    (∑ q ∈ Q, 1/((q:ℚ)-1)) ≤ h/(1-h)^2 := by
  classical
  have hd : 0<1-h := by linarith
  have rep : ∀ q : ℕ, ∃ (i z : ℕ) (l : List ℕ), q∈Q →
      z∈S ∧ (∀ y∈l, y∈S) ∧ q+1=2^(i+1)*(z*l.prod) := by
    intro q
    by_cases hq : q∈Q
    · obtain ⟨i,l,hn,hl,hval⟩ := repr q hq
      cases l with
      | nil => exact (hn rfl).elim
      | cons z l =>
        exact ⟨i,z,l,fun _ => ⟨hl _ (by simp),fun y hy => hl y (by simp [hy]),by simpa using hval⟩⟩
    · exact ⟨0,0,[],fun hh => (hq hh).elim⟩
  choose I Z L spec using rep
  obtain ⟨D,cover,wMass⟩ := word_cover S h hp hlt hS (Q.sup (fun q => (L q).length))
  let A := range (Q.sup I+1)
  let G := A ×ˢ (S ×ˢ D)
  let f := fun q => (I q,Z q,L q)
  let mass := fun (u : ℕ × ℕ × List ℕ) =>
    (1/2:ℚ)^(u.1+1)*((u.2.1:ℚ)⁻¹*(u.2.2.prod:ℚ)⁻¹)
  have val (q : ℕ) (hq : q∈Q) : 1/((q:ℚ)+1) = mass (f q) := by
    have e : ((q:ℚ)+1) = 2^(I q+1)*((Z q:ℚ)*((L q).prod:ℚ)) := by
      exact_mod_cast (spec q hq).2.2
    simp only [mass,f,e,one_div,mul_inv_rev,← inv_pow]
    ring
  have inj : Set.InjOn f (↑Q) := by
    intro x hx y hy he
    have ee := congrArg (fun u : ℕ × ℕ × List ℕ => 2^(u.1+1)*(u.2.1*u.2.2.prod)) he
    change 2^(I x+1)*(Z x*(L x).prod) = 2^(I y+1)*(Z y*(L y).prod) at ee
    rw [← (spec x hx).2.2,← (spec y hy).2.2] at ee
    omega
  have sub : Q.image f ⊆ G := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq)),?_⟩
    exact Finset.mem_product.mpr ⟨(spec q hq).1,
      cover _ (Finset.le_sup (f:=fun q => (L q).length) hq) (spec q hq).2.1⟩
  have total : (∑q∈Q,1/((q:ℚ)+1)) ≤ h*(1/(1-h)) := by
    calc
      _ = ∑ u ∈ Q.image f, mass u := by rw [Finset.sum_image inj]; exact Finset.sum_congr rfl val
      _ ≤ ∑ u ∈ G, mass u := Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by dsimp [mass]; positivity)
      _ = (∑ i ∈ A, (1/2:ℚ)^(i+1))*((∑ z ∈ S, (z:ℚ)⁻¹)*(∑ l ∈ D, (l.prod:ℚ)⁻¹)) := by
        dsimp only [G,mass]
        rw [pair_sum A (S ×ˢ D) (fun i => (1/2:ℚ)^(i+1))
            (fun u => (u.1:ℚ)⁻¹*(u.2.prod:ℚ)⁻¹),
            pair_sum S D (fun z => (z:ℚ)⁻¹) (fun l => (l.prod:ℚ)⁻¹)]
      _ ≤ 1*(h*(1/(1-h))) := by
        apply mul_le_mul (dyadic_mass _) _ (by positivity) (by norm_num)
        exact mul_le_mul hS wMass (Finset.sum_nonneg fun _ _ => by positivity) hp.le
      _ = _ := one_mul _
  have near (q : ℕ) (hq : q∈Q) : 1/((q:ℚ)-1) ≤ (1/(1-h))*(1/((q:ℚ)+1)) := by
    have ze := (spec q hq).2.2
    have lpos : 0<(L q).prod := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at ze
    have p2 : 2≤2^(I q+1) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega))
    have low : 2 * Z q ≤ q+1 := calc
      _ ≤ 2^(I q+1)*Z q := Nat.mul_le_mul_right _ p2
      _ ≤ 2^(I q+1)*(Z q*(L q).prod) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ lpos)
      _ = _ := ze.symm
    have ql : 2*(Z q:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast low
    have zh := (div_le_iff₀ hp).mp (hmin _ (spec q hq).1)
    have hqbig : 2 ≤ ((q:ℚ)+1)*h := by nlinarith [mul_le_mul_of_nonneg_right ql hp.le]
    have qm : 0<(q:ℚ)-1 := by
      by_contra! he
      have := mul_le_mul_of_nonneg_right (show (q:ℚ)+1 ≤ 2 by linarith) hp.le
      linarith
    rw [div_mul_div_comm,one_mul]
    apply (div_le_div_iff₀ qm (mul_pos hd (by positivity))).mpr
    nlinarith
  calc
    _ ≤ ∑q∈Q,(1/(1-h))*(1/((q:ℚ)+1)) := Finset.sum_le_sum near
    _ = (1/(1-h))*(∑q∈Q,1/((q:ℚ)+1)) := (Finset.mul_sum ..).symm
    _ ≤ (1/(1-h))*(h*(1/(1-h))) := mul_le_mul_of_nonneg_left total (by positivity)
    _ = h/(1-h)^2 := by simp only [div_eq_mul_inv, ← inv_pow]; ring

end OMA.ThinSmoothWord

namespace OMA.ThinNodeTerminal

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open scoped Classical

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S C B : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h2 : 2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    C ⊆ P → B = C.filter (fun r => ∀ c ∈ C, ¬ r ∣ c+1) →
    let Q := P \ C
    let T := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    ∃ X : Finset ℕ, X ⊆ T ∧ X.card ≤ B.card ∧ ∀ q ∈ T, q ∉ X →
      (∃ j : ℕ, q+1 = 2^j) ∨
        ∃ (i : ℕ) (l : List ℕ), l ≠ [] ∧ (∀ z ∈ l, z ∈ S) ∧ q+1 = 2^(i+1)*l.prod := by
  classical
  intro P hC hB Q T
  obtain ⟨K, K', P₀, hP₀, hK, _, _, E, mem⟩ := setup7 hn hS h2
  obtain ⟨closure, _, unique, _⟩ := facts hP₀ hK E
  have compat {p : ℕ} : p ∈ P ↔ p ∈ P₀ := by
    constructor
    · intro hp
      obtain ⟨he, ns⟩ := Finset.mem_filter.mp hp
      obtain ⟨p2, pf⟩ := Finset.mem_erase.mp he
      exact (mem p).mpr ⟨Nat.prime_of_mem_primeFactors pf, p2,
        Nat.dvd_of_mem_primeFactors pf, fun ps => ns ((hS p).mp ps).2.2⟩
    · intro hp
      obtain ⟨pp, p2, pd, ps⟩ := (mem p).mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨p2, pp.mem_primeFactors pd hn.2.ne'⟩,
          fun sq => ps ((hS p).mpr ⟨pp, p2, sq⟩)⟩
  have terminal_mem {q : ℕ} (hq : q ∈ T) : q ∈ P₀ ∧ q ∉ C := by
    obtain ⟨qP, qC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1
    exact ⟨compat.mp qP, qC⟩
  let X := T.filter (fun q => ∃ r ∈ B, r ∣ q+1)
  let pick (q : ℕ) := if hq : q ∈ X then (Finset.mem_filter.mp hq).2.choose else 0
  have spec {q : ℕ} (hq : q ∈ X) : pick q ∈ B ∧ pick q ∣ q+1 := by
    simpa only [pick, dif_pos hq] using (Finset.mem_filter.mp hq).2.choose_spec
  have bound : X.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn pick (fun _ h => (spec h).1) ?_
    intro q hq t ht eq
    have rB := (spec hq).1
    rw [hB] at rB
    have rP := compat.mp (hC (Finset.mem_filter.mp rB).1)
    obtain ⟨rp, r2, _, rS⟩ := (mem (pick q)).mp rP
    exact unique (pick q) rp r2 rS q (terminal_mem (Finset.mem_filter.mp hq).1).1
      t (terminal_mem (Finset.mem_filter.mp ht).1).1 (spec hq).2 (eq ▸ (spec ht).2)
  refine ⟨X, Finset.filter_subset _ _, bound, ?_⟩
  intro q hq qX
  obtain ⟨qP, qC⟩ := terminal_mem hq
  obtain ⟨qp, q2, _, _⟩ := (mem q).mp qP
  obtain ⟨j, v, oddv, splitq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  by_cases one : v = 1
  · exact Or.inl ⟨j, by simpa only [one, mul_one] using splitq⟩
  right
  have jpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero, one_mul] at splitq
    obtain ⟨a, ha⟩ := qp.odd_of_ne_two q2
    obtain ⟨b, hb⟩ := oddv
    omega
  have v0 : v ≠ 0 := by rintro rfl; simp at oddv
  have prod := Nat.prod_primeFactorsList v0
  refine ⟨j-1, v.primeFactorsList, ?_, ?_, ?_⟩
  · intro h
    rw [h, List.prod_nil] at prod
    exact one prod.symm
  · intro r hr
    have rp := Nat.prime_of_mem_primeFactorsList hr
    have rv := Nat.dvd_of_mem_primeFactorsList hr
    by_contra rS
    have r2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨b, hb⟩ := oddv
      omega
    have rd : r ∣ q+1 := by
      change r ∣ q.succ
      rw [splitq]
      exact dvd_mul_of_dvd_right rv _
    have rP := closure r rp r2 rS q qP rd
    have rC : r ∈ C := by
      by_contra rN
      exact (Finset.mem_filter.mp hq).2 r (Finset.mem_sdiff.mpr ⟨compat.mpr rP, rN⟩) rd
    have rB : r ∈ B := by
      rw [hB]
      refine Finset.mem_filter.mpr ⟨rC, ?_⟩
      intro c hc rcdiv
      have eq := unique r rp r2 rS q qP c (compat.mp (hC hc)) rd rcdiv
      exact qC (eq ▸ hc)
    exact qX (Finset.mem_filter.mpr ⟨hq, r, rB, rd⟩)
  · rw [show j - 1 + 1 = j by omega, prod]
    exact splitq

end OMA.ThinNodeTerminal

namespace OMA.ThinNodeForest

/-- Every simple exterior vertex can be charged to a terminal, with at most
twice its reciprocal predecessor weight in total. -/
theorem weight {n : ℕ} {Q : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (info : ∀ p ∈ Q, p.Prime ∧ p ∣ n ∧ ¬p^2∣n)
    (large : ∀ {p}, p∈Q → 2<p) :
    let T := Q.filter (fun q => ∀ r ∈ Q, ¬r∣q+1)
    (∑ p ∈ Q, (1:ℚ)/((p:ℚ)-1)) ≤ 2*(∑ p ∈ T, (1:ℚ)/((p:ℚ)-1)) := by
  classical
  let T := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
  let w := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  change (∑ p∈Q, w p) ≤ 2*(∑p∈T,w p)
  have simple {p : ℕ} (hp : p∈Q) := info p hp
  have positive {p : ℕ} (hp : p ∈ Q) : 0 < (p:ℚ) - 1 := by
    have h := (simple hp).1.one_lt
    exact sub_pos.mpr (by exact_mod_cast h)
  let f (p : ℕ) := if h : ∃ q ∈ Q, q ∣ p+1 then h.choose else 0
  have chosen (p : ℕ) (hp : p ∈ Q \ T) : f p ∈ Q ∧ f p ∣ p+1 := by
    obtain ⟨hq,ht⟩ := Finset.mem_sdiff.mp hp
    have some : ∃ q ∈ Q, q ∣ p+1 := by
      by_contra missing
      exact ht (Finset.mem_filter.mpr ⟨hq, fun r hr d => missing ⟨r,hr,d⟩⟩)
    simpa only [f,dif_pos some] using some.choose_spec
  have inject : Set.InjOn f (↑(Q \ T) : Set ℕ) := by
    intro p hp r hr eq
    have hq := (chosen p hp).1
    exact OMA.ThinTailForest.unique_supplier hn (simple (Finset.mem_sdiff.mp hp).1) (simple (Finset.mem_sdiff.mp hr).1)
      (simple hq) (by have := large hq; omega) (chosen p hp).2 (eq ▸ (chosen r hr).2)
  have half (p : ℕ) (hp : p ∈ Q \ T) : 2*w p ≤ w (f p) := by
    obtain ⟨hq, div⟩ := chosen p hp
    have hP := (Finset.mem_sdiff.mp hp).1
    have cop : Nat.Coprime 2 (f p) :=
      (Nat.coprime_primes Nat.prime_two (simple hq).1).mpr (by have := large hq; omega)
    have odd := (simple hP).1.odd_of_ne_two (by have := large hP; omega)
    obtain ⟨u, hu⟩ := odd
    have even : 2 ∣ p+1 := ⟨u+1, by omega⟩
    have double : 2*(f p) ≤ p+1 :=
      Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd even div)
    have dbl : (2:ℚ)*(f p) ≤ p+1 := by exact_mod_cast double
    dsimp [w]
    rw [mul_one_div, div_le_div_iff₀ (positive hP) (positive hq)]
    linarith
  have map : (Q \ T).image f ⊆ Q := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (chosen p hp).1
  have nonterminal : 2 * (∑ p ∈ Q \ T, w p) ≤ ∑ p ∈ Q, w p := calc
    _ ≤ ∑ p ∈ Q \ T, w (f p) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum half
    _ = ∑ p ∈ (Q \ T).image f, w p := (Finset.sum_image inject).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg map (fun p hp _ => by
      dsimp [w]; exact one_div_nonneg.mpr (positive hp).le)
  have partition := Finset.sum_sdiff (f := w) (show T ⊆ Q from Finset.filter_subset _ _)
  linarith


end OMA.ThinNodeForest

namespace OMA.ThinNodeAbundance
open Finset

/-- The repeated-prime abundance weights have sum at most the square of the
reciprocal-prime budget. -/
theorem square_budget (S : Finset ℕ) (e : ℕ → ℕ) {h : ℚ} (hn : 0≤h)
    (pr : ∀ z∈S, 0<z) (many : ∀ z∈S, 2≤e z)
    (small : (∑z∈S,(z:ℚ)⁻¹)≤h) :
    (∑z∈S,(((z^e z:ℕ):ℚ))⁻¹)≤h^2 := by
  have each (z : ℕ) (hz : z∈S) : (((z^e z:ℕ):ℚ))⁻¹≤(z:ℚ)⁻¹*h := by
    have zp : (0:ℚ)<z := by exact_mod_cast pr z hz
    have zo : (1:ℚ)≤z := by exact_mod_cast pr z hz
    have zi : (z:ℚ)⁻¹≤h :=
      (Finset.single_le_sum (fun p (hp : p∈S) => show 0≤(p:ℚ)⁻¹ by positivity) hz).trans small
    have pw := pow_le_pow_right₀ zo (many z hz)
    calc
      _ ≤ (((z:ℚ)^2))⁻¹ := by
        rw [Nat.cast_pow]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr pw
      _ = (z:ℚ)⁻¹*(z:ℚ)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left zi (by positivity)
  calc
    _ ≤ ∑z∈S,(z:ℚ)⁻¹*h := Finset.sum_le_sum each
    _ = (∑z∈S,(z:ℚ)⁻¹)*h := (Finset.sum_mul ..).symm
    _ ≤ h*h := mul_le_mul_of_nonneg_right small hn
    _ = _ := (sq h).symm

/-- A finite core with abundance A cannot satisfy the unitary balance if the
outside simple weights and the repeated-prime budget leave too large a gap. -/
theorem comparison {Q S : Finset ℕ} {A h b : ℚ} {a a₀ : ℕ} {e : ℕ → ℕ}
    (ha : a₀≤a) (hA : 0≤A) (hpos : 0≤h) (hlt : h<1)
    (sp : ∀ z∈S, 0<z) (se : ∀ z∈S, 2≤e z) (qp : ∀ q∈Q, 1<q)
    (sh : (∑z∈S,(z:ℚ)⁻¹)≤h) (sq : (∑q∈Q,1/((q:ℚ)-1))≤b)
    (balance : (1+((2:ℚ)^a)⁻¹)*(A*(∏q∈Q,(1+(q:ℚ)⁻¹))*
      (∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹)))=2) :
    2*(1-h^2)*(1-b) ≤ A*(1+((2:ℚ)^a₀)⁻¹) := by
  let X := ∏q∈Q,(1+(q:ℚ)⁻¹)
  let Y := ∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹)
  have nx : 0≤X := Finset.prod_nonneg (fun _ _ => by positivity)
  have ny : 0≤Y := Finset.prod_nonneg (fun _ _ => by positivity)
  have nh : 0≤1-h^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0≤1+h by linarith)]
  by_cases neg : 1≤b
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(1-h^2)) (by linarith)).trans
      (mul_nonneg hA (by positivity))
  have nb : 0≤1-b := by linarith only [neg]
  have sr : (∑q∈Q,(q:ℚ)⁻¹) ≤ b := by
    apply le_trans (Finset.sum_le_sum ?_) sq
    intro q hq
    have pos : (1:ℚ)<q := by exact_mod_cast qp q hq
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have cx := ThinTailPressure.product_upper Q (fun q => (q:ℚ)⁻¹) (fun _ _ => by positivity)
  have cy := ThinTailPressure.product_upper S (fun z => (((z^e z:ℕ):ℚ))⁻¹) (fun _ _ => by positivity)
  change X*_≤1 at cx
  change Y*_≤1 at cy
  have xb : X*(1-b)≤1 := (mul_le_mul_of_nonneg_left (sub_le_sub_left sr 1) nx).trans cx
  have yb : Y*(1-h^2)≤1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (square_budget S e hpos sp se sh) 1) ny).trans cy
  have uu : (X*(1-b))*(Y*(1-h^2))≤1 :=
    (mul_le_mul xb yb (mul_nonneg ny nh) zero_le_one).trans_eq (one_mul 1)
  have binary : 1+((2:ℚ)^a)⁻¹ ≤ 1+((2:ℚ)^a₀)⁻¹ :=
    add_le_add_right ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) ha)) _
  change (1+((2:ℚ)^a)⁻¹)*(A*X*Y)=2 at balance
  calc
    _ = ((1+((2:ℚ)^a)⁻¹)*A)*((X*(1-b))*(Y*(1-h^2))) := by
      conv_lhs => rw [← balance]
      ring
    _ ≤ ((1+((2:ℚ)^a)⁻¹)*A)*1 := mul_le_mul_of_nonneg_left uu (mul_nonneg (by positivity) hA)
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right binary hA

end OMA.ThinNodeAbundance

namespace OMA.ThinNodeCost
open Finset

theorem terminal_cost {Q S X : Finset ℕ} {T d b : ℕ} {h : ℚ}
    (low : 3≤T) (hd : 1<d) (od : Odd d) (cut : 2^(d-2)≤T+1)
    (hp : 0<h) (hlt : h<1) (hs : (∑z∈S,(z:ℚ)⁻¹)≤h) (sp : ∀z∈S, 0<z)
    (prime : ∀q∈Q,q.Prime) (floor : ∀q∈Q,T<q) (sub : X⊆Q) (bc : X.card≤b)
    (classify : ∀q∈Q, q∉X → (∃ j : ℕ,q+1=2^j) ∨ ∃(i : ℕ)(l : List ℕ),
      l≠[] ∧ (∀z∈l,z∈S) ∧ q+1=2^(i+1)*l.prod) :
    (∑q∈Q,1/((q:ℚ)-1)) ≤ 4/(3*((2:ℚ)^d-2)) + b/((T:ℚ)-1) + h/(1-h)^2 := by
  classical
  let w := fun q : ℕ => 1/((q:ℚ)-1)
  let M := (Q\X).filter (fun q => ∃j : ℕ,q+1=2^j)
  let W := (Q\X)\M
  have subm : M⊆Q\X := Finset.filter_subset _ _
  have orig {q : ℕ} (hq : q∈M) : q∈Q := (Finset.mem_sdiff.mp (subm hq)).1
  have mcost := OMA.ThinOddMersennes.harmonic M low hd od (fun j oj jd => by
    obtain ⟨u,hu⟩ := od
    obtain ⟨v,hv⟩ := oj
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show j≤d-2 by omega)).trans cut)
    (fun q hq => prime q (orig hq)) (fun q hq => floor q (orig hq))
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have zmin (z : ℕ) (hz : z∈S) : 1/h≤(z:ℚ) := by
    have zp : (0:ℚ)<z := by exact_mod_cast sp z hz
    have zi := (Finset.single_le_sum (fun p (_ : p∈S) => show 0≤(p:ℚ)⁻¹ by positivity) hz).trans hs
    rw [←one_div, div_le_iff₀ zp] at zi
    rw [div_le_iff₀ hp]
    linarith only [zi, mul_comm h (z:ℚ)]
  have wcost := OMA.ThinSmoothWord.bound S W h hp hlt hs zmin (fun q hq => by
    obtain ⟨hq0,nm⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqQ,nx⟩ := Finset.mem_sdiff.mp hq0
    exact (classify q hqQ nx).resolve_left (fun pure => nm (Finset.mem_filter.mpr ⟨hq0,pure⟩)))
  have den : (0:ℚ)<T-1 := by
    have t : (3:ℚ)≤T := by exact_mod_cast low
    linarith
  have xc : (∑q∈X,w q) ≤ b/((T:ℚ)-1) := by
    calc
      _ ≤ ∑ _q ∈ X, 1/((T:ℚ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact one_div_le_one_div_of_le den (sub_le_sub_right
          (show (T:ℚ)≤q by exact_mod_cast (floor q (sub hq)).le) 1)
      _ = (X.card:ℚ)/((T:ℚ)-1) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast bc) den.le
  have first := Finset.sum_sdiff (f:=w) sub
  have second := Finset.sum_sdiff (f:=w) subm
  change (∑q∈M,w q) ≤ _ at mcost
  change (∑q∈W,w q) ≤ _ at wcost
  change (∑q∈W,w q)+(∑q∈M,w q)=_ at second
  change (∑q∈Q,w q) ≤ _
  linarith only [first,second,xc,wcost,mcost]

end OMA.ThinNodeCost

namespace OMA.ThinNodeOriginalBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- The odd prime-factor balance from @LordMike, open-math-agents PR #50696,
restated here for the separate #90229 parent chain. -/
theorem odd_balance {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let f := fun p : ℕ => 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹
    (1 + ((2:ℚ)^padicValNat 2 n)⁻¹) *
      ((∏ p ∈ P, (1 + (p:ℚ)⁻¹)) * ∏ p ∈ S, f p) = 2 := by
  classical
  let f (p : ℕ) := 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹
  have hn := hu.2.ne'
  have hpp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p:ℚ)^n.factorization p := by
    have hpq : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have balance : ∏ p ∈ n.primeFactors, f p = 2 := by
    have he : ∏ p ∈ n.primeFactors, f p =
        (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp [f]
      push_cast
      field_simp [(hpp p hp).ne']
      ring
    have lhs := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hu)
    have rhs := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn)
    push_cast at lhs rhs
    rw [he,lhs,rhs]
    field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn]
  have hpf : (n.primeFactors.erase 2).filter (fun p => p^2 ∣ n) = S := by
    ext p
    rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hS]
    constructor
    · rintro ⟨⟨hne,hp,-,-⟩,hs⟩
      exact ⟨hp,hne,hs⟩
    · rintro ⟨hp,hne,hs⟩
      exact ⟨⟨hne,hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,hn⟩,hs⟩
  have hp2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩
  rw [← Finset.mul_prod_erase _ _ hp2,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => p^2 ∣ n), hpf] at balance
  have simple : ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), f p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), (1 + (p:ℚ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hmem,hsq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hmem)
    have hpos := hpp.factorization_pos_of_dvd hn hpd
    have hn2 := mt (hpp.pow_dvd_iff_le_factorization hn).mpr hsq
    simp [f, show n.factorization p = 1 by omega]
  rw [simple,mul_comm (∏ p ∈ S, f p)] at balance
  simpa only [f, Nat.cast_pow, Nat.cast_ofNat, Nat.factorization_def n Nat.prime_two] using balance


end OMA.ThinNodeOriginalBalance

namespace OMA.ThinNodeBound
open scoped Classical
open Finset
open OMA.ThinNodeOriginalBalance (odd_balance)

private theorem balance {n : ℕ} {C S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    C⊆P →
    (1+((2:ℚ)^padicValNat 2 n)⁻¹)*((∏q∈C,(1+(q:ℚ)⁻¹))*(∏q∈P\C,(1+(q:ℚ)⁻¹))*
      (∏z∈S,(1+(((z^(n.factorization z):ℕ):ℚ))⁻¹)))=2 := by
  intro P hC
  rw [mul_comm (∏q∈C,(1+(q:ℚ)⁻¹)) (∏q∈P\C,(1+(q:ℚ)⁻¹)), Finset.prod_sdiff hC]
  exact odd_balance hn h2 S hS

/-- The positive binary factor makes the abundance of the finite simple core
strictly less than two, even when no outside simple primes remain. -/
theorem under {n : ℕ} {C S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    C⊆P → (∏p∈C,(1+(p:ℚ)⁻¹))<2 := by
  intro P hC
  let A := ∏q∈C,(1+(q:ℚ)⁻¹)
  let X := ∏q∈P\C,(1+(q:ℚ)⁻¹)
  let Y := ∏z∈S,(1+(((z^(n.factorization z):ℕ):ℚ))⁻¹)
  have x : 1≤X := Finset.one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have y : 1≤Y := Finset.one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have a : 0<A := Finset.prod_pos (fun _ _ => by positivity)
  have b := balance hn hS h2 hC
  change (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(A*X*Y)=2 at b
  have one : (1:ℚ)<1+((2:ℚ)^padicValNat 2 n)⁻¹ := by
    have pos : 0<((2:ℚ)^padicValNat 2 n)⁻¹ := by positivity
    linarith
  change A<2
  calc
    _ < (1+((2:ℚ)^padicValNat 2 n)⁻¹)*A := by
      simpa using mul_lt_mul_of_pos_right one a
    _ ≤ (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(A*X*Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_mul_of_one_le_right a.le x).trans (le_mul_of_one_le_right (mul_nonneg a.le (by linarith)) y)
    _ = 2 := b

/-- Below a putative reciprocal bound h, any finite core cut off from the
remaining simple primes by T satisfies the cross-multiplied outer estimate. -/
theorem bound {n a₀ T d : ℕ} {C B S : Finset ℕ} {h : ℚ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n)
    (ha : a₀≤padicValNat 2 n) (hp : 0<h) (hlt : h<1)
    (hs : (∑z∈S,(z:ℚ)⁻¹)≤h) (low : 3≤T) (hd : 1<d) (od : Odd d) (cut : 2^(d-2)≤T+1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    C⊆P → B=C.filter (fun r => ∀c∈C,¬r∣c+1) → (∀q∈P\C,T<q) →
    2*(1-h^2)*(1-(8/(3*((2:ℚ)^d-2))+2*B.card/((T:ℚ)-1)+2*h/(1-h)^2)) ≤
      (∏p∈C,(1+(p:ℚ)⁻¹))*(1+((2:ℚ)^a₀)⁻¹) := by
  classical
  intro P hC hB floor
  let Q := P\C
  let F := Q.filter (fun q => ∀ r∈Q, ¬ r∣q+1)
  have fs : F⊆Q := Finset.filter_subset _ _
  have std {p : ℕ} (hq : p∈Q) : p.Prime ∧ p∣n ∧ ¬p^2∣n := by
    obtain ⟨inP,_⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨er,hsq⟩ := Finset.mem_filter.mp inP
    have mem := Finset.mem_of_mem_erase er
    exact ⟨Nat.prime_of_mem_primeFactors mem,Nat.dvd_of_mem_primeFactors mem,hsq⟩
  have sp (z : ℕ) (hz : z∈S) : 0<z := ((hS z).mp hz).1.pos
  have se (z : ℕ) (hz : z∈S) : 2≤n.factorization z := by
    obtain ⟨pr,_,sq⟩ := (hS z).mp hz
    exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  obtain ⟨X,xsub,xc,xcases⟩ := OMA.ThinNodeTerminal.classify hn hS h2 hC hB
  have fc := OMA.ThinNodeCost.terminal_cost (Q:=F) low hd od cut hp hlt hs sp
    (fun _ hq => (std (fs hq)).1) (fun q hq => floor q (fs hq)) xsub xc xcases
  have qr := OMA.ThinNodeForest.weight (Q:=Q) hn (fun _ hq => std hq)
    (fun hq => by have := floor _ hq; omega)
  change (∑q∈Q,1/((q:ℚ)-1)) ≤ 2*(∑q∈F,1/((q:ℚ)-1)) at qr
  have total : (∑q∈Q,1/((q:ℚ)-1)) ≤
      8/(3*((2:ℚ)^d-2))+2*B.card/((T:ℚ)-1)+2*h/(1-h)^2 := by
    calc
      _ ≤ 2*(4/(3*((2:ℚ)^d-2))+B.card/((T:ℚ)-1)+h/(1-h)^2) :=
        qr.trans (mul_le_mul_of_nonneg_left fc (by norm_num))
      _ = _ := by ring
  exact OMA.ThinNodeAbundance.comparison ha (Finset.prod_nonneg (fun _ _ => by positivity))
    hp.le hlt sp se (fun q hq => (std hq).1.one_lt) hs total (balance hn hS h2 hC)

end OMA.ThinNodeBound

/- Finite decision-tree verification for the reciprocal estimate in desk note 374256.
Each omitted candidate carries an explicit proper divisor. -/
namespace OMA.ThinTreeCertificate

def core (extra : List ℕ) : List ℕ := extra ++ [3,5,7,19,31,223,607,3967,8191,19423]

def pool (C : List ℕ) : List ℕ := C.filter fun z => C.all fun p => (p+1)%z != 0

def subsetProducts (B : List ℕ) : List ℕ :=
  B.foldr (fun z rest => rest ++ rest.map (z * ·)) [1]

def candidates (B : List ℕ) (L T : ℕ) : List ℕ :=
  let small := (subsetProducts B).filter (fun v => v ≤ T + 1)
  small.flatMap fun v => (List.range 20).filterMap fun j =>
    let p := 2^(2*j+1)*v-1
    if L < p ∧ p ≤ T then some p else none

def enough (C : List ℕ) (T d a : ℕ) : Bool :=
  let V : ℕ := 2^a
  let K : ℕ := 1000000000000
  let N := 3*(2^d-2)*(T-1)*(K-1)^2
  let F := 8*(T-1)*(K-1)^2 + 2*(pool C).length*3*(2^d-2)*(K-1)^2 + 2*K*3*(2^d-2)*(T-1)
  let G := (K-1)*(K+1)
  decide ((V+1)*((C.map (·+1)).prod)*K^2*N < 2*V*C.prod*G*(N-F))

theorem pool_spec {z : ℕ} {C : List ℕ} : z ∈ pool C ↔ z ∈ C ∧ ∀ p ∈ C, ¬ z ∣ p+1 := by
  simp [pool, Nat.dvd_iff_mod_eq_zero]

theorem subset_product_mem {D : Finset ℕ} {B : List ℕ} (h : D ⊆ B.toFinset) :
    (∏ z ∈ D, z) ∈ subsetProducts B := by
  classical
  induction B generalizing D with
  | nil =>
    have : D = ∅ := by simpa using h
    simp [this, subsetProducts]
  | cons z B ih =>
    change _ ∈ subsetProducts B ++ (subsetProducts B).map (z * ·)
    by_cases hz : z ∈ D
    · have hs : D.erase z ⊆ B.toFinset := by
        intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        simpa [hne] using h hmem
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨_, ih hs, ?_⟩
      exact Finset.mul_prod_erase D (fun q : ℕ => q) hz
    · apply List.mem_append_left
      apply ih
      intro q hq
      have hne : q ≠ z := fun eq => hz (eq ▸ hq)
      simpa [hne] using h hq

theorem candidate_mem {B : List ℕ} {D : Finset ℕ} {L T p i : ℕ}
    (hD : D ⊆ B.toFinset) (odd_i : Odd i) (hi : i ≤ 39)
    (lo : L < p) (up : p ≤ T) (form : p+1=2^i*(∏z∈D,z)) :
    p ∈ candidates B L T := by
  obtain ⟨j, hj⟩ := odd_i
  have bd : (∏ z ∈ D, z) ≤ T+1 := by
    calc
      _ ≤ 2^i * (∏ z ∈ D, z) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = p+1 := form.symm
      _ ≤ _ := by omega
  apply List.mem_flatMap.mpr
  refine ⟨_, List.mem_filter.mpr ⟨subset_product_mem hD, by simp [bd]⟩, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp [← hj, ← form, lo, up]

def covers (P children : List ℕ) (excluded : List (ℕ × ℕ)) : Bool :=
  P.all fun p => children.contains p || excluded.any (fun v =>
    v.1 == p && 1 < v.2 && v.2 < p && p % v.2 == 0)

theorem cover_sound {P children : List ℕ} {excluded : List (ℕ × ℕ)}
    (ok : covers P children excluded = true) {p : ℕ} (hp : p.Prime) (hmem : p ∈ P) :
    p ∈ children := by
  have h := List.all_eq_true.mp ok p hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hc | ⟨⟨v,d⟩, _, ⟨⟨⟨_,hd⟩,hlt⟩, hdiv⟩⟩
  · exact hc
  · exact False.elim ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdiv)).elim
      (by omega) (by omega))

theorem branch {mark : List ℕ → Prop} {E children cand : List ℕ} {exc : List (ℕ × ℕ)}
    (force : mark E → ∃ p ∈ cand, p.Prime ∧ mark (p::E))
    (ok : covers cand children exc = true)
    (done_ : ∀ p ∈ children, ¬ mark (p::E)) : ¬ mark E := by
  intro h
  obtain ⟨p,hm,prime,next⟩ := force h
  exact done_ p (cover_sound ok prime hm) next

end OMA.ThinTreeCertificate

/- Soundness of the integer comparison bounding the abundance at a terminal-search node. -/

namespace OMA.ThinTreeStrict

theorem of_compare {a b V K X Y t : ℕ} (hb : 0 < b) (hV : 0 < V) (hK : 1 < K)
    (hX : 0 < X) (hY : 0 < Y) :
    let N := 3*X*Y*(K-1)^2
    let F := 8*Y*(K-1)^2 + 2*t*3*X*(K-1)^2 + 2*K*3*X*Y
    let G := (K-1)*(K+1)
    (V+1)*a*K^2*N < 2*V*b*G*(N-F) →
    let loss := (1:ℚ) - 8/(3*(X:ℚ)) - 2*(t:ℚ)/Y -
      2*(1/(K:ℚ))/(1-1/(K:ℚ))^2
    let den := (1-1/(K:ℚ)^2)*loss
    0 < loss ∧ 0 < den ∧ ((a:ℚ)/b)*(1+1/(V:ℚ))/den < 2 := by
  intro N F G cert loss den
  have fn : F < N := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, Nat.mul_zero] at cert
    omega
  have bpos : (0:ℚ) < b := by exact_mod_cast hb
  have vpos : (0:ℚ) < V := by exact_mod_cast hV
  have k1 : (1:ℚ) < K := by exact_mod_cast hK
  have kpos : (0:ℚ) < K := by linarith
  have kmpos : (0:ℚ) < (K:ℚ)-1 := by linarith
  have xpos : (0:ℚ) < X := by exact_mod_cast hX
  have ypos : (0:ℚ) < Y := by exact_mod_cast hY
  have npos : (0:ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have gpos : (0:ℚ) < G := by
    exact_mod_cast (show 0 < G from Nat.mul_pos (by omega) (by omega))
  have gap : (0:ℚ) < (↑(N-F) : ℚ) := by exact_mod_cast (Nat.sub_pos_of_lt fn)
  have keq : (1:ℚ) - 1/(K:ℚ) = ((K:ℚ)-1)/K := by
    field_simp [kpos.ne']
  have loss_eq : loss = (↑(N-F) : ℚ)/N := by
    apply (eq_div_iff npos.ne').mpr
    rw [Nat.cast_sub fn.le]
    dsimp only [loss,N,F]
    push_cast [Nat.cast_sub (show 1 ≤ K by omega)]
    rw [keq]
    field_simp [kpos.ne', kmpos.ne', xpos.ne', ypos.ne']
    ring
  have scale_eq : (1:ℚ) - 1/(K:ℚ)^2 = (G:ℚ)/(K:ℚ)^2 := by
    dsimp only [G]
    push_cast [Nat.cast_sub (show 1 ≤ K by omega)]
    field_simp [kpos.ne']
    ring
  have lpos : 0 < loss := by rw [loss_eq]; positivity
  have dpos : 0 < den := by dsimp only [den]; rw [scale_eq]; positivity
  refine ⟨lpos,dpos,(div_lt_iff₀ dpos).mpr ?_⟩
  have hcomp : ((V:ℚ)+1)*a*(K:ℚ)^2*N < 2*V*b*G*(↑(N-F) : ℚ) := by exact_mod_cast cert
  dsimp only [den]
  rw [scale_eq,loss_eq]
  field_simp [vpos.ne',bpos.ne',kpos.ne',npos.ne']
  nlinarith only [hcomp]

theorem strict {a b d T t : ℕ} (hb : 0 < b) (hd : 3 ≤ d) (hT : 1 < T) :
    let V : ℕ := 2^48
    let K : ℕ := 1000000000000
    let N := 3*(2^d-2)*(T-1)*(K-1)^2
    let F := 8*(T-1)*(K-1)^2 + 2*t*3*(2^d-2)*(K-1)^2 + 2*K*3*(2^d-2)*(T-1)
    let G := (K-1)*(K+1)
    (V+1)*a*K^2*N < 2*V*b*G*(N-F) →
    let loss := (1:ℚ) - 8/(3*((2:ℚ)^d-2)) - 2*(t:ℚ)/((T:ℚ)-1) -
      2*(1/(K:ℚ))/(1-1/(K:ℚ))^2
    let den := (1-1/(K:ℚ)^2)*loss
    0 < loss ∧ 0 < den ∧ ((a:ℚ)/b)*(1+1/(V:ℚ))/den < 2 := by
  intro V K N F G cert
  have pow_ge : (2:ℕ)^3 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  have Xpos : 0 < (2:ℕ)^d-2 := by norm_num at pow_ge; omega
  have ans := of_compare (a:=a) (b:=b) (V:=V) (K:=K) (X:=2^d-2) (Y:=T-1) (t:=t)
    hb (by decide) (by decide) Xpos (by omega) cert
  simpa only [Nat.cast_sub (show 2 ≤ (2:ℕ)^d by omega), Nat.cast_sub hT.le,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using ans

end OMA.ThinTreeStrict

/- Least ordinary prime after a finite known set. The unique-supplier
accounting follows the argument of @LordMike in PR #66314. Here it applies
to an arbitrary known set and to every odd prime factor of the new successor. -/

namespace OMA.ThinTreeLeast

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open scoped Classical

theorem canonical_mem {n : ℕ} (hn : n≠0) (p : ℕ) :
    p∈(n.primeFactors.erase 2).filter (fun x => ¬x^2∣n) ↔
      p.Prime ∧ p≠2 ∧ p∣n ∧ ¬p^2∣n := by
  constructor
  · intro h
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨h2,hf⟩ := Finset.mem_erase.mp hm
    exact ⟨Nat.prime_of_mem_primeFactors hf,h2,Nat.dvd_of_mem_primeFactors hf,hs⟩
  · rintro ⟨hp,h2,hd,hs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp.mem_primeFactors hd hn⟩,hs⟩

private theorem prod_residue (U : Finset ℕ) (h : ∀ p∈U, p%3=1) :
    (∏ p∈U, p)%3=1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have xp := h x (Finset.mem_insert_self x U)
    have hu := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert hx,Nat.mul_mod,xp,hu]

/-- The odd successor part of the least new simple prime is a squarefree
product of as-yet unused members of the known set. Its dyadic exponent is
odd and does not exceed 39 below the trillion cutoff. -/
theorem least_next {n q : ℕ} {S P C : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hm2 : 2∣n)
    (hbig : ∀ z∈S, 1000000000000 < z)
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p≠2 ∧ p∣n ∧ ¬p^2∣n)
    (hC : C ⊆ P) (m5 : 5∈C) (m19 : 19∈C) (hqP : q∈P) (hqC : q∉C)
    (least : ∀ r∈P, r < q → r∈C) (low : 41347 < q) (up : q≤1000000000000) :
    ∃ D ⊆ C.filter (fun z => ∀ p∈C, ¬z∣p+1), ∃ i : ℕ,
      Odd i ∧ 1 ≤ i ∧ i ≤ 39 ∧ q+1=2^i*(∏ z∈D,z) := by
  classical
  obtain ⟨K, K', P₀, hP₀, hK, _, _, E, mem⟩ := setup7 hn hS hm2
  obtain ⟨closure, _, unique, _, _, nosquare, _, _⟩ := facts hP₀ hK E
  have trans₀ {p : ℕ} (mp : p∈P) : p∈P₀ := by
    obtain ⟨hp,h2,hd,hs⟩ := (hP p).mp mp
    exact (mem p).mpr ⟨hp,h2,hd,fun mz => hs ((hS p).mp mz).2.2⟩
  have transP {p : ℕ} (mp : p∈P₀) : p∈P := by
    obtain ⟨hp,h2,hd,hs⟩ := (mem p).mp mp
    exact (hP p).mpr ⟨hp,h2,hd,fun sq => hs ((hS p).mpr ⟨hp,h2,sq⟩)⟩
  have residue {p : ℕ} (mp : p∈P) (p3 : p≠3) (p5 : p≠5) : p%3=1 := by
    have no3 : ¬3∣p := fun dv => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      ((hP p).mp mp).1).mp dv).symm
    have no31 : ¬3∣p+1 := fun dv => p5 (unique 3 Nat.prime_three (by decide)
      (fun hs => by have := hbig 3 hs; omega) p (trans₀ mp) 5 (trans₀ (hC m5)) dv (by decide))
    omega
  have qres := residue hqP (by omega) (by omega)
  obtain ⟨i,v,oddv,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  change q+1=2^i*v at eq
  have qprime := ((hP q).mp hqP).1
  have ip : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero,one_mul] at eq
    obtain ⟨j,hj⟩ := qprime.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := oddv
    omega
  have vp : 0 < v := by obtain ⟨j,hj⟩ := oddv; omega
  have dy : 2 ≤ 2^i := (show (2:ℕ)^1 ≤ 2^i from Nat.pow_le_pow_right (by omega) ip)
  have small : 2*v ≤ q+1 := by simpa only [eq] using Nat.mul_le_mul_right v dy
  let B := C.filter (fun z => ∀ p∈C, ¬z∣p+1)
  have hit {r : ℕ} (rp : r.Prime) (rv : r∣v) : r∈B ∧ ¬r*r∣v := by
    have rlt : r < q := by have := Nat.le_of_dvd vp rv; omega
    have r2 : r≠2 := by rintro rfl; obtain ⟨k,hk⟩ := oddv; omega
    have rS : r∉S := fun hs => by have := hbig r hs; omega
    have rd : r∣q+1 := by rw [eq]; exact dvd_mul_of_dvd_right rv _
    have rP := closure r rp r2 rS q (trans₀ hqP) rd
    have bmem : r∈B := Finset.mem_filter.mpr ⟨least r (transP rP) rlt, fun p mp ds => by
      have qp := unique r rp r2 rS q (trans₀ hqP) p (trans₀ (hC mp)) rd ds
      exact hqC (qp ▸ mp)⟩
    refine ⟨bmem,fun sq => nosquare r rp r2 rS q (trans₀ hqP) ?_⟩
    rw [eq]
    exact dvd_mul_of_dvd_right sq _
  let D := v.primeFactors
  have subset : D ⊆ B := fun r hr =>
    (hit (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).1
  have sf : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr fun r rp sq =>
    (hit rp ((dvd_mul_right r r).trans sq)).2 sq
  have prod : ∏z∈D,z=v := Nat.prod_primeFactors_of_squarefree sf
  have dres : v%3=1 := by
    rw [←prod]
    apply prod_residue
    intro p hp
    obtain ⟨mc,unused⟩ := Finset.mem_filter.mp (subset hp)
    apply residue (hC mc)
    · rintro rfl; exact unused 5 m5 (by decide)
    · rintro rfl; exact unused 19 m19 (by decide)
  have io : Odd i := by
    rcases Nat.even_or_odd i with even | odd
    · obtain ⟨k,hk⟩ := even
      have h4 : 4^k%3=1 := by simpa [Nat.ModEq] using
        (show (4:ℕ) ≡ 1 [MOD 3] from by decide).pow k
      have powres : 2^i%3=1 := by rw [show i=2*k by omega,pow_mul]; exact h4
      have rem : 2^i*v%3=2 := by omega
      rw [Nat.mul_mod,powres,dres] at rem
      contradiction
    · exact odd
  have upper : i < 40 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc 2^i ≤ q+1 := by simpa only [eq] using Nat.le_mul_of_pos_right (2^i) vp
         _ < 2^40 := by norm_num; omega
  exact ⟨D,subset,i,io,ip,by omega,by simpa only [prod] using eq⟩

end OMA.ThinTreeLeast

/- Connecting the finite certificate to the actual ordered set of simple prime factors. -/

namespace OMA.ThinTreeApplication

open OMA.ThinTreeCertificate
open scoped Classical

private theorem ratio (C : List ℕ) (nd : C.Nodup) (pos : ∀p∈C, 0 < p) :
    (∏p∈C.toFinset, (1+(p:ℚ)⁻¹)) = ((C.map (·+1)).prod:ℕ)/(C.prod:ℚ) := by
  rw [List.prod_toFinset _ nd]
  clear nd
  induction C with
  | nil => norm_num
  | cons x C ih =>
    have xp : 0 < (x:ℚ) := by exact_mod_cast pos x (by simp)
    have tpos : ∀p∈C, 0 < p := fun p hp => pos p (by simp [hp])
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [ih tpos]
    have cp : 0 < (C.prod : ℚ) := by exact_mod_cast List.prod_pos tpos
    field_simp [xp.ne',cp.ne']

private theorem pool_eq (C : List ℕ) :
    (pool C).toFinset = C.toFinset.filter (fun z => ∀p∈C.toFinset, ¬z∣p+1) := by
  ext z
  simp [pool_spec]

private theorem incompatible {a b c K S V : ℚ}
    (hl : 2*(1-(1/K)^2)*(1-(a+b+c)) ≤ S*(1+V⁻¹))
    (hu : S*(1+1/V) < 2*((1-1/K^2)*(1-a-b-c))) : False := by
  rw [div_pow,one_pow] at hl
  apply (not_le_of_gt hu)
  rw [one_div V]
  have lhs : 2*((1-1/K^2)*(1-a-b-c)) = 2*(1-1/K^2)*(1-(a+b+c)) := by ring
  rw [lhs]
  exact hl

private theorem direct_margin (C : List ℕ) (d T : ℕ) (hb : 0<C.prod) (hd:3≤d) (ht:1<T)
    (hc : enough C T d 48 = true) :
    let K : ℕ := 1000000000000
    let V : ℕ := 2^48
    let loss := (1:ℚ) - 8/(3*((2:ℚ)^d-2)) - 2*((pool C).length:ℚ)/((T:ℚ)-1) -
      2*(1/(K:ℚ))/(1-1/(K:ℚ))^2
    let den := (1-1/(K:ℚ)^2)*loss
    0 < loss ∧ 0 < den ∧ ((((C.map (·+1)).prod : ℕ):ℚ)/C.prod)*(1+1/(V:ℚ))/den < 2 := by
  exact OMA.ThinTreeStrict.strict (a := (C.map (·+1)).prod) (b := C.prod) (t := (pool C).length)
    (T:=T) (d:=d) hb hd ht (by
      simpa only [enough, decide_eq_true_eq] using hc)

theorem abundance_step {P : Finset ℕ} {C : List ℕ} {T d : ℕ}
    (nd : C.Nodup) (pos : ∀p∈C, 0 < p) (ht : 3≤T) (hd : 3≤d)
    (cert : enough C T d 48 = true)
    (bound : (∀q∈P\C.toFinset, T < q) →
      2*(1-((1:ℚ)/1000000000000)^2)*
      (1-(8/(3*((2:ℚ)^d-2))+2*((C.toFinset.filter
        (fun z => ∀p∈C.toFinset, ¬z∣p+1)).card:ℚ)/((T:ℚ)-1)+
        2*((1:ℚ)/1000000000000)/(1-(1:ℚ)/1000000000000)^2)) ≤
      (∏p∈C.toFinset,(1+(p:ℚ)⁻¹))*(1+((2:ℚ)^48)⁻¹)) :
    ∃q∈P\C.toFinset, q≤T := by
  classical
  by_contra! outside
  have lower := bound outside
  rw [ratio C nd pos,←pool_eq] at lower
  have pnd : (pool C).Nodup := nd.filter _
  rw [List.toFinset_card_of_nodup pnd] at lower
  have cp := List.prod_pos pos
  have ready := direct_margin C d T cp hd ((by decide : 1 < 3).trans_le ht) cert
  obtain ⟨_,dp,ub⟩ := ready
  have cr := (div_lt_iff₀ dp).mp ub
  have castK : ((1000000000000 : ℕ) : ℚ) = (1000000000000 : ℚ) := by norm_num
  have castV : (((2:ℕ)^48 : ℕ) : ℚ) = (2:ℚ)^48 := by push_cast; rfl
  rw [castK,castV] at cr
  exact incompatible (K:=(1000000000000:ℚ)) (V:=(2:ℚ)^48)
    (a:=8/(3*((2:ℚ)^d-2))) (b:=2*((pool C).length:ℚ)/((T:ℚ)-1))
    (c:=2*((1:ℚ)/1000000000000)/(1-(1:ℚ)/1000000000000)^2)
    (S:=((C.map (·+1)).prod:ℕ)/(C.prod:ℚ)) lower cr

/-- A known prefix is a list of distinct actual prime factors, and all the
ordinary primes missing from it are strictly larger than its current head. -/
theorem drive {n : ℕ} {S P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hm2 : 2∣n)
    (hbig : ∀z∈S, 1000000000000 < z)
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p≠2 ∧ p∣n ∧ ¬p^2∣n)
    (known : (core []).toFinset ⊆ P)
    (exterior : ∀r∈P\(core []).toFinset, 41347 < r)
    (under : ∀ C : Finset ℕ, C ⊆ P → (∏p∈C,(1+(p:ℚ)⁻¹)) < 2)
    (pressure : ∀ (E : List ℕ) (T d : ℕ), (core E).Nodup → (core E).toFinset ⊆ P →
      3≤T → T≤1000000000000 → 3≤d → Odd d → 2^(d-2)≤T+1 →
      enough (core E) T d 48=true → ∃q∈P\(core E).toFinset, q≤T)
    (exhausted : ∀ mark : List ℕ → Prop,
      (∀ E, 2*(core E).prod ≤ ((core E).map (·+1)).prod → ¬mark E) →
      (∀ E T d, 3≤T ∧ T≤1000000000000 ∧ 3≤d ∧ Odd d ∧ 2^(d-2)≤T+1 ∧
        enough (core E) T d 48=true → mark E →
        ∃ p∈candidates (pool (core E)) (E.headD 41347) T, p.Prime ∧ mark (p::E)) →
      ¬mark []) : False := by
  classical
  let mark (E : List ℕ) := (core E).Nodup ∧ (core E).toFinset ⊆ P ∧
    41347 ≤ E.headD 41347 ∧ ∀p∈P\(core E).toFinset, E.headD 41347 < p
  apply exhausted mark _ _ (show mark [] from ⟨by decide,known,le_rfl,exterior⟩)
  · rintro E hOver ⟨nd,sub,-,-⟩
    have pos : ∀p∈core E, 0 < p := fun p hp => ((hP p).mp (sub (List.mem_toFinset.mpr hp))).1.pos
    have lt := under _ sub
    rw [ratio _ nd pos] at lt
    have cp : (0:ℚ) < (core E).prod := by exact_mod_cast List.prod_pos pos
    have bad := (div_lt_iff₀ cp).mp lt
    have ov : (2:ℚ)*(core E).prod ≤ (((core E).map (·+1)).prod : ℕ) := by exact_mod_cast hOver
    exact (not_lt_of_ge ov) bad
  · rintro E T d ⟨hT,Tub,hd,od,cut,ok⟩ ⟨nd,sub,headlo,remain⟩
    let C := (core E).toFinset
    obtain ⟨r,rm,rT⟩ := pressure E T d nd sub hT Tub hd od cut ok
    let R := P\C
    have rmem : r∈R := rm
    have non : R.Nonempty := ⟨r,rmem⟩
    let q := R.min' non
    have qm : q∈R := R.min'_mem non
    have qle := R.min'_le r rmem
    have qT : q≤T := qle.trans rT
    have qp := (Finset.mem_sdiff.mp (show q∈P\C from qm)).1
    have qc := (Finset.mem_sdiff.mp (show q∈P\C from qm)).2
    have headq := remain q qm
    have least (s : ℕ) (sp : s∈P) (sq : s < q) : s∈C := by
      by_contra sc
      have sm : s∈R := Finset.mem_sdiff.mpr ⟨sp,sc⟩
      exact (not_lt_of_ge (R.min'_le s sm)) sq
    have five : 5∈C := by simp [C,core]
    have nineteen : 19∈C := by simp [C,core]
    obtain ⟨D,ss,i,oi,_,iu,form⟩ := OMA.ThinTreeLeast.least_next hn hS hm2 hbig hP sub
      five nineteen qp qc least (headlo.trans_lt headq) (qT.trans Tub)
    have cand := candidate_mem (B:=pool (core E)) (by
      intro z hz
      obtain ⟨hc,hn⟩ := Finset.mem_filter.mp (ss hz)
      exact List.mem_toFinset.mpr (pool_spec.mpr ⟨List.mem_toFinset.mp hc, fun t ht => hn t (List.mem_toFinset.mpr ht)⟩)) oi iu headq qT form
    refine ⟨q,cand,((hP q).mp qp).1, ?_⟩
    have nc : q∉core E := fun h => qc (List.mem_toFinset.mpr h)
    change (q::core E).Nodup ∧ (q::core E).toFinset ⊆ P ∧ 41347≤q ∧
      ∀p∈P\(q::core E).toFinset, q < p
    refine ⟨List.nodup_cons.mpr ⟨nc,nd⟩, ?_,(headlo.trans_lt headq).le, ?_⟩
    · simpa using Finset.insert_subset qp sub
    · intro p pm
      obtain ⟨mp,absent⟩ := Finset.mem_sdiff.mp pm
      have pc : p∉C := fun c => absent (by simp [C] at c; simp [c])
      have ne : q≠p := by rintro rfl; exact absent (by simp)
      exact lt_of_le_of_ne (R.min'_le p (Finset.mem_sdiff.mpr ⟨mp,pc⟩)) ne

end OMA.ThinTreeApplication

/- Integer certificate checking for the finite reciprocal-sum tree of desk note 374256.
Cuts are the first forcing integer cutoffs, using only a ≥ 48. -/

namespace OMA.ThinTreeConcrete

open OMA.ThinTreeCertificate

section
variable (mark : List ℕ → Prop)
  (hover : ∀ E, 2*(core E).prod ≤ ((core E).map (·+1)).prod → ¬mark E)
  (hnext : ∀ (E : List ℕ) (T d : ℕ),
    3≤T ∧ T≤10^12 ∧ 3≤d ∧ Odd d ∧ 2^(d-2)≤T+1 ∧ enough (core E) T d 48=true →
    mark E → ∃ p∈candidates (pool (core E)) (E.headD 41347) T, p.Prime ∧ mark (p::E))

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node216 : ¬ mark [262111] := by
  apply branch (children := []) (exc := [(456703,13),(507775,5)]) (hnext [262111] 523447 19 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node215 : ¬ mark [524287,155383] := by
  apply branch (children := []) (exc := []) (hnext [524287,155383] 686331 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node214 : ¬ mark [524287,262111,155383] := by
  apply branch (children := []) (exc := []) (hnext [524287,262111,155383] 929788 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node213 : ¬ mark [1048573,524287,524221,262111,155383] := by
  apply branch (children := []) (exc := [(1243063,89)]) (hnext [1048573,524287,524221,262111,155383] 1266800 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node212 : ¬ mark [524287,524221,262111,155383] := by
  apply branch (children := [1048573]) (exc := [(1048441,17)]) (hnext [524287,524221,262111,155383] 1130254 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node213 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node211 : ¬ mark [524221,262111,155383] := by
  apply branch (children := [524287]) (exc := []) (hnext [524221,262111,155383] 743848 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node212 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node210 : ¬ mark [262111,155383] := by
  apply branch (children := [524221,524287]) (exc := [(456703,13),(507775,5),(310765,5)]) (hnext [262111,155383] 631789 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node211 mark hnext
    · exact node214 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node209 : ¬ mark [155383] := by
  apply branch (children := [262111,524287]) (exc := [(456703,13),(507775,5),(310765,5)]) (hnext [155383] 524287 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node210 mark hnext
    · exact node215 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node208 : ¬ mark [524287,131071] := by
  apply branch (children := []) (exc := [(621535,5)]) (hnext [524287,131071] 897094 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node207 : ¬ mark [1048573,524287,262111,131071] := by
  apply branch (children := []) (exc := []) (hnext [1048573,524287,262111,131071] 1394091 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node206 : ¬ mark [524287,262111,131071] := by
  apply branch (children := [1048573]) (exc := [(621535,5),(1048567,13)]) (hnext [524287,262111,131071] 1255044 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node207 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node205 : ¬ mark [1769281,1048573,524287,524221,262111,131071] := by
  apply branch (children := []) (exc := []) (hnext [1769281,1048573,524287,524221,262111,131071] 1769282 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node204 : ¬ mark [1048573,524287,524221,262111,131071] := by
  apply branch (children := [1769281]) (exc := []) (hnext [1048573,524287,524221,262111,131071] 1790995 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node205 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node203 : ¬ mark [524287,524221,262111,131071] := by
  apply branch (children := [1048573]) (exc := [(621535,5),(1048567,13),(1048441,17)]) (hnext [524287,524221,262111,131071] 1567838 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node204 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node202 : ¬ mark [524221,262111,131071] := by
  apply branch (children := [524287]) (exc := [(621535,5)]) (hnext [524221,262111,131071] 1045896 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node203 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node201 : ¬ mark [262111,131071] := by
  apply branch (children := [524221,524287]) (exc := [(456703,13),(507775,5),(621535,5),(262141,11)]) (hnext [262111,131071] 871935 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node202 mark hnext
    · exact node206 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node200 : ¬ mark [1048447,155383,131071] := by
  apply branch (children := []) (exc := [(1048567,13),(1243063,89)]) (hnext [1048447,155383,131071] 1266708 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node199 : ¬ mark [1769281,1048573,524287,155383,131071] := by
  apply branch (children := []) (exc := []) (hnext [1769281,1048573,524287,155383,131071] 1844315 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node198 : ¬ mark [1048573,524287,155383,131071] := by
  apply branch (children := [1769281]) (exc := [(1826815,5),(1243063,89)]) (hnext [1048573,524287,155383,131071] 2004254 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node199 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node197 : ¬ mark [1769281,1048447,524287,155383,131071] := by
  apply branch (children := []) (exc := []) (hnext [1769281,1048447,524287,155383,131071] 1844354 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node196 : ¬ mark [2096893,1048573,1048447,524287,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2097145,5)]) (hnext [2096893,1048573,1048447,524287,155383,131071] 2177755 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node195 : ¬ mark [2096893,2031103,1048573,1048447,524287,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2097145,5)]) (hnext [2096893,2031103,1048573,1048447,524287,155383,131071] 2391428 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node194 : ¬ mark [2031103,1048573,1048447,524287,155383,131071] := by
  apply branch (children := [2096893]) (exc := [(2097151,7),(2097145,5)]) (hnext [2031103,1048573,1048447,524287,155383,131071] 2183877 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node195 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node193 : ¬ mark [2096893,1769281,1048573,1048447,524287,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2097145,5)]) (hnext [2096893,1769281,1048573,1048447,524287,155383,131071] 2097151 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node192 : ¬ mark [1769281,1048573,1048447,524287,155383,131071] := by
  apply branch (children := [2096893]) (exc := [(2097151,7),(2097145,5)]) (hnext [1769281,1048573,1048447,524287,155383,131071] 2097151 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node193 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node191 : ¬ mark [1048573,1048447,524287,155383,131071] := by
  apply branch (children := [1769281,2031103,2096893]) (exc := [(2097151,7),(1826815,5),(1243063,89),(2097145,5)]) (hnext [1048573,1048447,524287,155383,131071] 2097151 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node192 mark hnext
    · exact node194 mark hnext
    · exact node196 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node190 : ¬ mark [1048447,524287,155383,131071] := by
  apply branch (children := [1048573,1769281]) (exc := [(1826815,5),(1048567,13),(1243063,89)]) (hnext [1048447,524287,155383,131071] 2004293 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node191 mark hnext
    · exact node197 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node189 : ¬ mark [524287,155383,131071] := by
  apply branch (children := [1048447,1048573]) (exc := [(1048567,13),(1243063,89)]) (hnext [524287,155383,131071] 1728874 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node190 mark hnext
    · exact node198 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node188 : ¬ mark [1769281,262111,155383,131071] := by
  apply branch (children := []) (exc := []) (hnext [1769281,262111,155383,131071] 1790538 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node187 : ¬ mark [2031103,524287,262111,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2096887,13)]) (hnext [2031103,524287,262111,155383,131071] 3345298 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node186 : ¬ mark [1769281,524287,262111,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2096887,13)]) (hnext [1769281,524287,262111,155383,131071] 2845544 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node185 : ¬ mark [4194271,2031103,1048573,524287,262111,155383,131071] := by
  apply branch (children := []) (exc := [(4972255,5)]) (hnext [4194271,2031103,1048573,524287,262111,155383,131071] 5010370 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node184 : ¬ mark [2031103,1048573,524287,262111,155383,131071] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(2096887,13),(2097145,5),(4062205,5)]) (hnext [2031103,1048573,524287,262111,155383,131071] 4556756 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node185 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node183 : ¬ mark [1769281,1048573,524287,262111,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7),(2096887,13),(2097145,5),(3538561,13)]) (hnext [1769281,1048573,524287,262111,155383,131071] 3905343 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node182 : ¬ mark [1048573,524287,262111,155383,131071] := by
  apply branch (children := [1769281,2031103]) (exc := [(2097151,7),(1826815,5),(1243063,89),(2096887,13),(2097145,5)]) (hnext [1048573,524287,262111,155383,131071] 3839025 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node183 mark hnext
    · exact node184 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node181 : ¬ mark [524287,262111,155383,131071] := by
  apply branch (children := [1048573,1769281,2031103]) (exc := [(2097151,7),(1826815,5),(1048567,13),(1243063,89),(2096887,13)]) (hnext [524287,262111,155383,131071] 2941562 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node182 mark hnext
    · exact node186 mark hnext
    · exact node187 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node180 : ¬ mark [2031103,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7)]) (hnext [2031103,524221,262111,155383,131071] 2787935 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node179 : ¬ mark [1769281,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(2097151,7)]) (hnext [1769281,524221,262111,155383,131071] 2276591 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node178 : ¬ mark [4194271,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(4972255,5),(4194295,5)]) (hnext [4194271,524287,524221,262111,155383,131071] 6206480 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node177 : ¬ mark [4194271,2031103,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(7307263,17),(4972255,5),(4194295,5)]) (hnext [4194271,2031103,524287,524221,262111,155383,131071] 8326851 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node176 : ¬ mark [2031103,524287,524221,262111,155383,131071] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(4972255,5),(4193767,41),(4194295,5),(4062205,5)]) (hnext [2031103,524287,524221,262111,155383,131071] 7144809 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node177 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node175 : ¬ mark [4194271,1769281,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(4972255,5),(4194295,5)]) (hnext [4194271,1769281,524287,524221,262111,155383,131071] 7308535 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node174 : ¬ mark [1769281,524287,524221,262111,155383,131071] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(4972255,5),(4193767,41),(4194295,5),(3538561,13)]) (hnext [1769281,524287,524221,262111,155383,131071] 6224003 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node175 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node173 : ¬ mark [7077127,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(8388607,47),(8388583,7)]) (hnext [7077127,1048573,524287,524221,262111,155383,131071] 8388607 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node172 : ¬ mark [7077127,4194271,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(8388607,47),(8388583,7),(8388541,7)]) (hnext [7077127,4194271,1048573,524287,524221,262111,155383,131071] 9285852 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node171 : ¬ mark [4194271,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [7077127]) (exc := [(8388607,47),(7307263,17),(8124415,5),(4972255,5),(8388583,7),(8388541,7)]) (hnext [4194271,1048573,524287,524221,262111,155383,131071] 9850541 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node172 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node170 : ¬ mark [16248823,4194271,2031103,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(16775071,1447)]) (hnext [16248823,4194271,2031103,1048573,524287,524221,262111,155383,131071] 18063537 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node169 : ¬ mark [4194271,2031103,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [16248823]) (exc := [(8388607,47),(7307263,17),(4972255,5),(8388583,7),(8388541,7)]) (hnext [4194271,2031103,1048573,524287,524221,262111,155383,131071] 16532009 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node170 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node168 : ¬ mark [2031103,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(8388607,47),(7307263,17),(4972255,5),(4193767,41),(2097145,5),(8388583,7),(4062205,5)]) (hnext [2031103,1048573,524287,524221,262111,155383,131071] 12444457 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node169 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node167 : ¬ mark [14154247,4194271,1769281,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := []) (exc := [(16775071,1447)]) (hnext [14154247,4194271,1769281,1048573,524287,524221,262111,155383,131071] 17171611 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node166 : ¬ mark [4194271,1769281,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [14154247]) (exc := [(8388607,47),(4972255,5),(8388583,7),(8388541,7)]) (hnext [4194271,1769281,1048573,524287,524221,262111,155383,131071] 15313780 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node167 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node165 : ¬ mark [1769281,1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(8388607,47),(4972255,5),(4193767,41),(2097145,5),(8388583,7),(3538561,13)]) (hnext [1769281,1048573,524287,524221,262111,155383,131071] 11217971 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node166 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node164 : ¬ mark [1048573,524287,524221,262111,155383,131071] := by
  apply branch (children := [1769281,2031103,4194271,7077127]) (exc := [(2097151,7),(8388607,47),(1826815,5),(7307263,17),(8124415,5),(1243063,89),(4972255,5),(4193767,41),(2097145,5),(8388583,7)]) (hnext [1048573,524287,524221,262111,155383,131071] 8388607 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node165 mark hnext
    · exact node168 mark hnext
    · exact node171 mark hnext
    · exact node173 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node163 : ¬ mark [524287,524221,262111,155383,131071] := by
  apply branch (children := [1048573,1769281,2031103,4194271]) (exc := [(2097151,7),(1826815,5),(1048567,13),(1243063,89),(4972255,5),(1048441,17),(4193767,41),(4194295,5)]) (hnext [524287,524221,262111,155383,131071] 5525160 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node164 mark hnext
    · exact node174 mark hnext
    · exact node176 mark hnext
    · exact node178 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node162 : ¬ mark [524221,262111,155383,131071] := by
  apply branch (children := [524287,1769281,2031103]) (exc := [(2097151,7),(1826815,5),(1048567,13),(1243063,89),(1048441,17)]) (hnext [524221,262111,155383,131071] 2451446 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node163 mark hnext
    · exact node179 mark hnext
    · exact node180 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node161 : ¬ mark [262111,155383,131071] := by
  apply branch (children := [524221,524287,1769281]) (exc := [(456703,13),(1826815,5),(507775,5),(262141,11),(1048567,13),(310765,5),(1243063,89)]) (hnext [262111,155383,131071] 1986836 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node162 mark hnext
    · exact node181 mark hnext
    · exact node188 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node160 : ¬ mark [155383,131071] := by
  apply branch (children := [262111,524287,1048447]) (exc := [(456703,13),(507775,5),(262141,11),(1048567,13),(310765,5)]) (hnext [155383,131071] 1130166 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node161 mark hnext
    · exact node189 mark hnext
    · exact node200 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node159 : ¬ mark [131071] := by
  apply branch (children := [155383,262111,524287]) (exc := [(456703,13),(507775,5),(621535,5),(262141,11)]) (hnext [131071] 654286 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node160 mark hnext
    · exact node201 mark hnext
    · exact node208 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node158 : ¬ mark [524287,126943] := by
  apply branch (children := []) (exc := [(621535,5)]) (hnext [524287,126943] 761705 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node157 : ¬ mark [1048573,524287,262111,126943] := by
  apply branch (children := []) (exc := []) (hnext [1048573,524287,262111,126943] 1196221 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node156 : ¬ mark [524287,262111,126943] := by
  apply branch (children := [1048573]) (exc := [(621535,5),(1015543,211)]) (hnext [524287,262111,126943] 1073730 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node157 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node155 : ¬ mark [1048573,524287,524221,262111,126943] := by
  apply branch (children := []) (exc := []) (hnext [1048573,524287,524221,262111,126943] 1549885 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node154 : ¬ mark [524287,524221,262111,126943] := by
  apply branch (children := [1048573]) (exc := [(621535,5),(1015543,211),(1048441,17)]) (hnext [524287,524221,262111,126943] 1350301 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node155 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node153 : ¬ mark [524221,262111,126943] := by
  apply branch (children := [524287]) (exc := [(621535,5)]) (hnext [524221,262111,126943] 859007 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node154 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node152 : ¬ mark [262111,126943] := by
  apply branch (children := [524221,524287]) (exc := [(456703,13),(621535,5)]) (hnext [262111,126943] 712972 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node153 mark hnext
    · exact node156 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node151 : ¬ mark [1048573,524287,155383,126943] := by
  apply branch (children := []) (exc := [(1243063,89)]) (hnext [1048573,524287,155383,126943] 1742412 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node150 : ¬ mark [1048573,1048447,524287,155383,126943] := by
  apply branch (children := []) (exc := [(1826815,5),(1243063,89)]) (hnext [1048573,1048447,524287,155383,126943] 2089696 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node149 : ¬ mark [1048447,524287,155383,126943] := by
  apply branch (children := [1048573]) (exc := [(1243063,89)]) (hnext [1048447,524287,155383,126943] 1742447 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node150 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node148 : ¬ mark [524287,155383,126943] := by
  apply branch (children := [1048447,1048573]) (exc := [(1015543,211),(1243063,89)]) (hnext [524287,155383,126943] 1494135 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node149 mark hnext
    · exact node151 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node147 : ¬ mark [1048573,524287,262111,155383,126943] := by
  apply branch (children := []) (exc := [(2097151,7),(1826815,5),(1243063,89),(2096887,13),(2097145,5)]) (hnext [1048573,524287,262111,155383,126943] 3475000 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node146 : ¬ mark [524287,262111,155383,126943] := by
  apply branch (children := [1048573]) (exc := [(2097151,7),(1826815,5),(1015543,211),(1243063,89),(2096887,13)]) (hnext [524287,262111,155383,126943] 2610033 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node147 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node145 : ¬ mark [1048573,524287,524221,262111,155383,126943] := by
  apply branch (children := []) (exc := [(2097151,7),(8388607,47),(1826815,5),(7307263,17),(4062175,5),(1243063,89),(4972255,5),(4193767,41),(2097145,5),(8388583,7)]) (hnext [1048573,524287,524221,262111,155383,126943] 8388607 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node144 : ¬ mark [524287,524221,262111,155383,126943] := by
  apply branch (children := [1048573]) (exc := [(2097151,7),(1826815,5),(1015543,211),(4062175,5),(1243063,89),(4972255,5),(1048441,17),(4193767,41),(4194295,5)]) (hnext [524287,524221,262111,155383,126943] 5198081 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node145 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node143 : ¬ mark [524221,262111,155383,126943] := by
  apply branch (children := [524287]) (exc := [(2097151,7),(1826815,5),(1015543,211),(1243063,89),(1048441,17)]) (hnext [524221,262111,155383,126943] 2097151 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node144 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node142 : ¬ mark [262111,155383,126943] := by
  apply branch (children := [524221,524287]) (exc := [(456703,13),(1015543,211),(310765,5),(1243063,89)]) (hnext [262111,155383,126943] 1671880 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node143 mark hnext
    · exact node146 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node141 : ¬ mark [155383,126943] := by
  apply branch (children := [262111,524287]) (exc := [(456703,13),(253885,5),(310765,5)]) (hnext [155383,126943] 930215 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node142 mark hnext
    · exact node148 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node140 : ¬ mark [1048447,131071,126943] := by
  apply branch (children := []) (exc := [(1048567,13)]) (hnext [1048447,131071,126943] 1549747 21 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node139 : ¬ mark [1048573,524287,131071,126943] := by
  apply branch (children := []) (exc := [(2097151,7),(1826815,5),(2097145,5)]) (hnext [1048573,524287,131071,126943] 2182168 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node138 : ¬ mark [2096893,1048447,524287,131071,126943] := by
  apply branch (children := []) (exc := [(2097151,7)]) (hnext [2096893,1048447,524287,131071,126943] 2389433 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node137 : ¬ mark [2096893,1048573,1048447,524287,131071,126943] := by
  apply branch (children := []) (exc := [(2097151,7),(2486143,11),(2097145,5)]) (hnext [2096893,1048573,1048447,524287,131071,126943] 2949532 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node136 : ¬ mark [1048573,1048447,524287,131071,126943] := by
  apply branch (children := [2096893]) (exc := [(2097151,7),(1826815,5),(2486143,11),(2097145,5)]) (hnext [1048573,1048447,524287,131071,126943] 2640070 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node137 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node135 : ¬ mark [1048447,524287,131071,126943] := by
  apply branch (children := [1048573,2096893]) (exc := [(2097151,7),(1826815,5),(1048567,13)]) (hnext [1048447,524287,131071,126943] 2182213 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node136 mark hnext
    · exact node138 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node134 : ¬ mark [524287,131071,126943] := by
  apply branch (children := [1048447,1048573]) (exc := [(2097151,7),(1826815,5),(621535,5),(1015543,211),(1048567,13)]) (hnext [524287,131071,126943] 2097151 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node135 mark hnext
    · exact node139 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node133 : ¬ mark [4194271,524287,262111,131071,126943] := by
  apply branch (children := []) (exc := [(4194295,5)]) (hnext [4194271,524287,262111,131071,126943] 5001622 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node132 : ¬ mark [4194271,1048573,524287,262111,131071,126943] := by
  apply branch (children := []) (exc := [(7307263,17)]) (hnext [4194271,1048573,524287,262111,131071,126943] 8301352 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node131 : ¬ mark [1048573,524287,262111,131071,126943] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(1826815,5),(2486143,11),(4062175,5),(2096887,13),(2097145,5)]) (hnext [1048573,524287,262111,131071,126943] 7126028 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node132 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node130 : ¬ mark [524287,262111,131071,126943] := by
  apply branch (children := [1048573,4194271]) (exc := [(2097151,7),(1826815,5),(621535,5),(2486143,11),(1015543,211),(4062175,5),(1048567,13),(2096887,13),(4194295,5)]) (hnext [524287,262111,131071,126943] 4549519 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node131 mark hnext
    · exact node133 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node129 : ¬ mark [8662657,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [8662657,524287,524221,262111,131071,126943] 11722834 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node128 : ¬ mark [16777183,16248703,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [16777183,16248703,4194271,524287,524221,262111,131071,126943] 19707482 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node127 : ¬ mark [16248703,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := [16777183]) (exc := [(16775071,1447)]) (hnext [16248703,4194271,524287,524221,262111,131071,126943] 17950354 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node128 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node126 : ¬ mark [17325313,16248703,8662657,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [17325313,16248703,8662657,4194271,524287,524221,262111,131071,126943] 20187599 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node125 : ¬ mark [17325313,16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [17325313,16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943] 22948997 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node124 : ¬ mark [16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := [17325313]) (exc := []) (hnext [16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943] 20264744 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node125 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node123 : ¬ mark [16248703,8662657,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := [16777183,17325313]) (exc := [(16775071,1447)]) (hnext [16248703,8662657,4194271,524287,524221,262111,131071,126943] 18080810 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node124 mark hnext
    · exact node126 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node122 : ¬ mark [8662657,4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := [16248703]) (exc := []) (hnext [8662657,4194271,524287,524221,262111,131071,126943] 16270324 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node123 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node121 : ¬ mark [4194271,524287,524221,262111,131071,126943] := by
  apply branch (children := [8662657,16248703]) (exc := [(8388607,47),(7307263,17),(9944575,5),(4194295,5),(8388541,7)]) (hnext [4194271,524287,524221,262111,131071,126943] 16437144 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node122 mark hnext
    · exact node127 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node120 : ¬ mark [116916223,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7),(134217343,13)]) (hnext [116916223,1048573,524287,524221,262111,131071,126943] 148605491 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node119 : ¬ mark [116916223,67108351,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7),(159113215,5),(134217343,13),(134216701,31)]) (hnext [116916223,67108351,1048573,524287,524221,262111,131071,126943] 182233885 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node118 : ¬ mark [67108351,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [116916223]) (exc := [(134217727,7),(159113215,5),(134217343,13),(134216701,31),(138602527,7)]) (hnext [67108351,1048573,524287,524221,262111,131071,126943] 161284738 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node119 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node117 : ¬ mark [116916223,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7),(536870911,233),(159113215,5),(268433407,11),(268401151,17),(134217343,13),(536869375,5),(129989623,2239),(519958495,5),(233832445,5)]) (hnext [116916223,16248703,1048573,524287,524221,262111,131071,126943] 536870911 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node116 : ¬ mark [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943] 799291823 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node115 : ¬ mark [554410111,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [554410111,67108351,16248703,1048573,524287,524221,262111,131071,126943] 676554307 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node114 : ¬ mark [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] 912503761 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node113 : ¬ mark [554410111,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [554410111,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] 774106443 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node112 : ¬ mark [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [554410111,636452863]) (exc := [(536870911,233),(536869375,5)]) (hnext [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943] 815115559 31 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node113 mark hnext
    · exact node114 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node111 : ¬ mark [636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := [(1073604607,43),(935329783,17),(1272905725,5)]) (hnext [636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 1857539910 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node110 : ¬ mark [2147483647,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [2147483647,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 2765072046 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node109 : ¬ mark [2147483647,2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [2147483647,2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 3045135480 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node108 : ¬ mark [2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [2147483647]) (exc := []) (hnext [2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 2370062377 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node109 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node107 : ¬ mark [2147483647,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [2147483647,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 3055199862 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node106 : ¬ mark [2147483647,2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [2147483647,2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 3400791274 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node105 : ¬ mark [2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [2147483647]) (exc := []) (hnext [2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 2618743500 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node106 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node104 : ¬ mark [2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [2147477503,2147483647]) (exc := []) (hnext [2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 2377173010 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node105 mark hnext
    · exact node107 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node103 : ¬ mark [636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [2079833983,2147477503,2147483647]) (exc := [(1073604607,43),(935329783,17),(1073733613,29),(1272905725,5)]) (hnext [636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 2170444855 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node104 mark hnext
    · exact node108 mark hnext
    · exact node110 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node102 : ¬ mark [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [636452863]) (exc := [(536870911,233),(1073604607,43),(536869375,5),(935329783,17),(1073733613,29)]) (hnext [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 1945302574 31 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node103 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node101 : ¬ mark [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [536866807,636452863]) (exc := [(134217727,7),(536870911,233),(159113215,5),(268401151,17),(1073604607,43),(134217343,13),(536869375,5),(129989623,2239),(519958495,5),(134216701,31),(233832445,5),(935329783,17)]) (hnext [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943] 1494141928 31 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node102 mark hnext
    · exact node111 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node100 : ¬ mark [67108351,16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [116916223,536866807,554410111,636452863]) (exc := [(134217727,7),(536870911,233),(467664895,5),(159113215,5),(268401151,17),(134217343,13),(536869375,5),(129989623,2239),(519958495,5),(134216701,31),(138602527,7),(233802565,5),(467663557,17)]) (hnext [67108351,16248703,1048573,524287,524221,262111,131071,126943] 723567259 31 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node101 mark hnext
    · exact node112 mark hnext
    · exact node115 mark hnext
    · exact node116 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node99 : ¬ mark [16248703,1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [67108351,116916223]) (exc := [(33554431,31),(134217727,7),(29229055,5),(39778303,2693),(159113215,5),(16777087,71),(268433407,11),(16775071,1447),(67100287,29),(268401151,17),(33554335,5),(134217343,13),(32497405,5),(129989623,2239),(34650631,97),(138602527,7),(58457665,5),(233830663,11),(233802565,5)]) (hnext [16248703,1048573,524287,524221,262111,131071,126943] 432269143 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node100 mark hnext
    · exact node117 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node98 : ¬ mark [8662657,1048573,524287,524221,262111,131071,126943] := by
  exact hover [8662657,1048573,524287,524221,262111,131071,126943] (by decide +kernel)

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node97 : ¬ mark [4194271,1048573,524287,524221,262111,131071,126943] := by
  exact hover [4194271,1048573,524287,524221,262111,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node96 : ¬ mark [1048573,524287,524221,262111,131071,126943] := by
  apply branch (children := [4194271,8662657,16248703,67108351,116916223]) (exc := [(2097151,7),(8388607,47),(33554431,31),(134217727,7),(1826815,5),(7307263,17),(29229055,5),(2486143,11),(9944575,5),(39778303,2693),(4062175,5),(64994815,5),(16777087,71),(4193767,41),(16775071,1447),(67100287,29),(2097145,5),(8388583,7),(33554335,5),(134217343,13),(34650631,97),(56616577,59),(58457665,5)]) (hnext [1048573,524287,524221,262111,131071,126943] 134372707 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact node97 mark hover
    · exact node98 mark hover
    · exact node99 mark hnext
    · exact node118 mark hnext
    · exact node120 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node95 : ¬ mark [524287,524221,262111,131071,126943] := by
  apply branch (children := [1048573,4194271,8662657]) (exc := [(2097151,7),(8388607,47),(1826815,5),(7307263,17),(621535,5),(2486143,11),(9944575,5),(1015543,211),(4062175,5),(1048567,13),(1048441,17),(4193767,41),(4194295,5)]) (hnext [524287,524221,262111,131071,126943] 12390627 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node96 mark hover hnext
    · exact node121 mark hnext
    · exact node129 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node94 : ¬ mark [524221,262111,131071,126943] := by
  apply branch (children := [524287]) (exc := [(2097151,7),(1826815,5),(621535,5),(2486143,11),(1015543,211),(1048567,13),(1048441,17)]) (hnext [524221,262111,131071,126943] 3791611 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node95 mark hover hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node93 : ¬ mark [262111,131071,126943] := by
  apply branch (children := [524221,524287]) (exc := [(2097151,7),(456703,13),(1826815,5),(621535,5),(1015543,211),(262141,11),(1048567,13),(2096887,13)]) (hnext [262111,131071,126943] 2200229 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node94 mark hover hnext
    · exact node130 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node92 : ¬ mark [4194271,155383,131071,126943] := by
  apply branch (children := []) (exc := [(4972255,5)]) (hnext [4194271,155383,131071,126943] 5931006 23 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node91 : ¬ mark [4194271,1048447,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8388607,47),(7307263,17),(4972255,5),(8387575,5),(8388541,7)]) (hnext [4194271,1048447,155383,131071,126943] 10302015 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node90 : ¬ mark [16248703,4194271,2096893,1048447,155383,131071,126943] := by
  apply branch (children := []) (exc := [(19889023,7),(16775143,7)]) (hnext [16248703,4194271,2096893,1048447,155383,131071,126943] 23135024 25 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node89 : ¬ mark [4194271,2096893,1048447,155383,131071,126943] := by
  apply branch (children := [16248703]) (exc := [(8388607,47),(7307263,17),(4972255,5),(19889023,7),(16775143,7),(8388541,7)]) (hnext [4194271,2096893,1048447,155383,131071,126943] 20251589 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node90 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node88 : ¬ mark [2096893,1048447,155383,131071,126943] := by
  apply branch (children := [4194271]) (exc := [(2097151,7),(8388607,47),(7307263,17),(4062175,5),(4972255,5),(4193785,5)]) (hnext [2096893,1048447,155383,131071,126943] 13657310 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node89 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node87 : ¬ mark [1048447,155383,131071,126943] := by
  apply branch (children := [2096893,4194271]) (exc := [(2097151,7),(8388607,47),(1826815,5),(7307263,17),(4062175,5),(1048567,13),(1243063,89),(4972255,5),(8387575,5)]) (hnext [1048447,155383,131071,126943] 8388607 25 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node88 mark hnext
    · exact node91 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node86 : ¬ mark [16777183,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(33554431,31),(29229055,5),(19889023,7),(33554365,5)]) (hnext [16777183,524287,155383,131071,126943] 46958357 27 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node85 : ¬ mark [16777183,16248703,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(33554431,31),(29229055,5),(19889023,7),(32497405,5),(33554365,5),(58450975,5),(58457665,5)]) (hnext [16777183,16248703,524287,155383,131071,126943] 61854964 27 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node84 : ¬ mark [16248703,524287,155383,131071,126943] := by
  apply branch (children := [16777183]) (exc := [(33554431,31),(29229055,5),(16775167,1531),(16777087,71),(19889023,7),(32497405,5)]) (hnext [16248703,524287,155383,131071,126943] 47317314 27 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node85 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node83 : ¬ mark [116916223,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7),(134216671,229)]) (hnext [116916223,4194271,524287,155383,131071,126943] 144442624 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node82 : ¬ mark [116916223,33554167,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7)]) (hnext [116916223,33554167,4194271,524287,155383,131071,126943] 225244606 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node81 : ¬ mark [33554167,4194271,524287,155383,131071,126943] := by
  apply branch (children := [116916223]) (exc := [(33554431,31),(134217727,7),(67100671,11),(64994815,5),(79556095,5),(67108735,5),(67108333,17),(58450975,5),(56616577,59),(69300817,23)]) (hnext [33554167,4194271,524287,155383,131071,126943] 194085101 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node82 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node80 : ¬ mark [259979263,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(268402687,7),(318224383,37),(277203271,31)]) (hnext [259979263,16777183,4194271,524287,155383,131071,126943] 425835640 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node79 : ¬ mark [259979263,233803903,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(318224383,37)]) (hnext [259979263,233803903,16777183,4194271,524287,155383,131071,126943] 418361062 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node78 : ¬ mark [233803903,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [259979263]) (exc := [(318224383,37)]) (hnext [233803903,16777183,4194271,524287,155383,131071,126943] 360369989 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node79 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node77 : ¬ mark [259979263,116916223,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(536870911,233),(268402687,7),(318224383,37),(536866687,7),(536869855,5),(519958525,5)]) (hnext [259979263,116916223,16777183,4194271,524287,155383,131071,126943] 536870911 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node76 : ¬ mark [116916223,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [259979263]) (exc := [(134217727,7),(268402687,7),(318224383,37),(134216671,229),(134217463,19),(233832445,5)]) (hnext [116916223,16777183,4194271,524287,155383,131071,126943] 511220994 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node77 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node75 : ¬ mark [1108813087,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [1108813087,33554167,16777183,4194271,524287,155383,131071,126943] 1981290477 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node74 : ¬ mark [2147483647,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2545484305,5)]) (hnext [2147483647,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] 2553154807 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node73 : ¬ mark [2147483647,1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2217626173,7)]) (hnext [2147483647,1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] 2619202718 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node72 : ¬ mark [1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(2147479423,17),(2147466685,5),(2079580225,5)]) (hnext [1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943] 2147483647 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node73 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node71 : ¬ mark [1073733343,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [1108813087,2147483647]) (exc := [(1870659583,13),(1272897535,5),(2147479423,17),(2147466685,5),(2079580225,5)]) (hnext [1073733343,33554167,16777183,4194271,524287,155383,131071,126943] 2147483647 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node72 mark hnext
    · exact node74 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node70 : ¬ mark [5091590143,2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [5091590143,2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 5902492988 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node69 : ¬ mark [2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := [(4294443007,33601),(4294933375,5),(4294967293,9241),(3740862463,13),(4435252351,19379),(2545484305,5)]) (hnext [2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 5451115985 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node70 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node68 : ¬ mark [2147483647,1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(4294443007,33601),(4294933375,5),(2217626173,7),(4294967293,9241)]) (hnext [2147483647,1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 7201082250 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node67 : ¬ mark [1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(4294443007,33601),(2147479423,17),(4294933375,5),(2079834103,4021),(2217626173,7)]) (hnext [1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 4690261092 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node68 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node66 : ¬ mark [5091590143,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [5091590143,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 6295212413 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node65 : ¬ mark [5091590143,2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(7482638335,5),(8589917695,5),(8319336415,5),(8589866743,17),(7482623617,7)]) (hnext [5091590143,2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 8589934591 35 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node64 : ¬ mark [2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := [(7482638335,5),(4294443007,33601),(8319336415,5),(4294967293,9241),(3740862463,13),(4435252351,19379),(7482623617,7),(2545484305,5)]) (hnext [2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 8552483023 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node65 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node63 : ¬ mark [2147483647,1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(4294443007,33601),(8589917695,5),(8319336415,5),(8589866743,17),(2217626173,7),(8870504695,5),(4294967293,9241)]) (hnext [2147483647,1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 12397758545 35 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node62 : ¬ mark [1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(4294443007,33601),(2147479423,17),(2079834103,4021),(8319336415,5),(2147466685,5),(2217626173,7)]) (hnext [1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 8328145304 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node63 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node61 : ¬ mark [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [1108813087,2147483647,5091590143]) (exc := [(1870659583,13),(4294443007,33601),(1272897535,5),(2147479423,17),(2079834103,4021),(2147466685,5),(3740862463,13),(4435252351,19379),(2545484305,5)]) (hnext [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943] 5707184899 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node62 mark hnext
    · exact node64 mark hnext
    · exact node66 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node60 : ¬ mark [259979263,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [1073733343,1108813087,2147483647]) (exc := [(536870911,233),(467664895,5),(1870659583,13),(268402687,7),(1073610751,19),(318224383,37),(1272897535,5),(536869855,5),(2147479423,17),(268433335,5),(519958525,5),(2079834103,4021),(935215615,5),(3740862463,13),(277203271,31),(2545484305,5)]) (hnext [259979263,33554167,16777183,4194271,524287,155383,131071,126943] 3955249355 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node61 mark hnext
    · exact node67 mark hnext
    · exact node69 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node59 : ¬ mark [5091590143,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [5091590143,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 6181580177 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node58 : ¬ mark [5091590143,4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [5091590143,4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 7055306574 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node57 : ¬ mark [4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := [(4294933375,5),(4294967293,9241)]) (hnext [4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 6324944935 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node58 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node56 : ¬ mark [2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [4159668223,5091590143]) (exc := [(4294933375,5),(4294967293,9241)]) (hnext [2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 5613631939 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node57 mark hnext
    · exact node59 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node55 : ¬ mark [5091590143,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := []) (hnext [5091590143,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 6776984368 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node54 : ¬ mark [5091590143,4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(7481724895,5)]) (hnext [5091590143,4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 8095994004 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node53 : ¬ mark [4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := []) (hnext [4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 6985283726 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node54 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node52 : ¬ mark [5091590143,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(8589917695,5),(7481724895,5),(8589866743,17)]) (hnext [5091590143,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 9655989866 35 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node51 : ¬ mark [5091590143,4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(8589917695,5),(7481724895,5),(8589866743,17),(8319336445,5),(10183180285,5)]) (hnext [5091590143,4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 11971888361 35 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node50 : ¬ mark [4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := [(8589934591,7),(8589917695,5),(7481724895,5),(8589866743,17),(4294967293,9241),(8319336445,5)]) (hnext [4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 10010423903 35 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node51 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node49 : ¬ mark [2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [4159668223,5091590143]) (exc := [(8589934591,7),(8589917695,5),(7481724895,5),(8589866743,17),(4294967293,9241)]) (hnext [2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 8589934591 35 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node50 mark hnext
    · exact node52 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node48 : ¬ mark [1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647,4159668223,5091590143]) (exc := [(1272897535,5),(2147479423,17),(1870431223,47),(2147466685,5)]) (hnext [1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943] 5980915383 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node49 mark hnext
    · exact node53 mark hnext
    · exact node55 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node47 : ¬ mark [259979263,233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  exact hover [259979263,233803903,33554167,16777183,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node46 : ¬ mark [233803903,33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [259979263,1073733343,2147483647]) (exc := [(536870911,233),(1039917055,5),(318224383,37),(1272897535,5),(536869855,5),(2147479423,17),(268433335,5),(467607805,5),(1870431223,47)]) (hnext [233803903,33554167,16777183,4194271,524287,155383,131071,126943] 3841256551 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node47 mark hover
    · exact node48 mark hnext
    · exact node56 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node45 : ¬ mark [116916223,33554167,16777183,4194271,524287,155383,131071,126943] := by
  exact hover [116916223,33554167,16777183,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node44 : ¬ mark [33554167,16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [116916223,233803903,259979263,1073733343,1108813087]) (exc := [(33554431,31),(134217727,7),(536870911,233),(467664895,5),(1870659583,13),(67100671,11),(268402687,7),(1073610751,19),(64994815,5),(1039917055,5),(79556095,5),(318224383,37),(1272897535,5),(33554365,5),(134217463,19),(536869855,5),(67108333,17),(268433335,5),(58450975,5),(935215615,5),(56616577,59),(226466311,3041),(905865247,7),(69300817,23),(277203271,31)]) (hnext [33554167,16777183,4194271,524287,155383,131071,126943] 2017118360 31 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact node45 mark hover
    · exact node46 mark hover hnext
    · exact node60 mark hnext
    · exact node71 mark hnext
    · exact node75 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node43 : ¬ mark [16777183,4194271,524287,155383,131071,126943] := by
  apply branch (children := [33554167,116916223,233803903,259979263]) (exc := [(33554431,31),(134217727,7),(29229055,5),(67100671,11),(268402687,7),(64994815,5),(19889023,7),(79556095,5),(318224383,37),(134216671,229),(33554365,5),(134217463,19),(58450975,5),(56616577,59),(226466311,3041),(69300817,23),(277203271,31)]) (hnext [16777183,4194271,524287,155383,131071,126943] 374691501 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node44 mark hover hnext
    · exact node76 mark hnext
    · exact node78 mark hnext
    · exact node80 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node42 : ¬ mark [233803903,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(318224383,37),(268434943,7)]) (hnext [233803903,16248703,4194271,524287,155383,131071,126943] 387437012 29 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node41 : ¬ mark [116916223,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(134217727,7),(536870911,233),(268402687,7),(318224383,37),(268434943,7),(134216671,229),(536866687,7),(129989623,2239),(519958495,5),(233832445,5)]) (hnext [116916223,16248703,4194271,524287,155383,131071,126943] 536870911 31 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node40 : ¬ mark [2147483647,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2545484305,5)]) (hnext [2147483647,33554167,16248703,4194271,524287,155383,131071,126943] 3127701455 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node39 : ¬ mark [2147483647,2079833983,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2545484305,5)]) (hnext [2147483647,2079833983,33554167,16248703,4194271,524287,155383,131071,126943] 3504097223 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node38 : ¬ mark [2079833983,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(2545484305,5)]) (hnext [2079833983,33554167,16248703,4194271,524287,155383,131071,126943] 2689989341 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node39 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node37 : ¬ mark [2147483647,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2217626173,7)]) (hnext [2147483647,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] 3357333337 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node36 : ¬ mark [2147483647,2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(2217626173,7)]) (hnext [2147483647,2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] 3879154407 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node35 : ¬ mark [2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(2217626173,7)]) (hnext [2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943] 2809684108 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node36 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node34 : ¬ mark [1108813087,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2079833983,2147483647]) (exc := [(2217626173,7)]) (hnext [1108813087,33554167,16248703,4194271,524287,155383,131071,126943] 2475292514 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node35 mark hnext
    · exact node37 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node33 : ¬ mark [2147483647,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(3740862463,13),(3741312031,107),(2545484305,5)]) (hnext [2147483647,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 3949446394 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node32 : ¬ mark [2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(4294443007,33601),(4294959103,59),(4159667965,5),(4294967293,9241),(3740862463,13),(4435252351,19379),(3741312031,107),(2545484305,5)]) (hnext [2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 4569201026 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node31 : ¬ mark [2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(2147466685,5),(2545484305,5)]) (hnext [2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 3399766380 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node32 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node30 : ¬ mark [2147483647,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(4294443007,33601),(4294959103,59),(2217626173,7),(4294967293,9241)]) (hnext [2147483647,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 4540406164 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node29 : ¬ mark [2147483647,2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(4294443007,33601),(4294959103,59),(2217626173,7),(4159667965,5),(4294967293,9241)]) (hnext [2147483647,2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 5550088321 33 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node28 : ¬ mark [2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647]) (exc := [(2147466685,5),(2217626173,7)]) (hnext [2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 3805480518 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node29 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node27 : ¬ mark [1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2079833983,2147483647]) (exc := [(2147466685,5),(2217626173,7)]) (hnext [1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 3216885669 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node28 mark hnext
    · exact node30 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node26 : ¬ mark [1073733343,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [1108813087,2079833983,2147483647]) (exc := [(1870659583,13),(1272897535,5),(1073739775,5),(2147466685,5),(2545484305,5)]) (hnext [1073733343,33554167,16248703,4194271,524287,155383,131071,126943] 2992174045 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node27 mark hnext
    · exact node31 mark hnext
    · exact node33 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node25 : ¬ mark [5091590143,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(8319335935,5),(7481724895,5),(10183180285,5)]) (hnext [5091590143,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 14262657067 35 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node24 : ¬ mark [5091590143,2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(34359738367,31),(17179836415,5),(8319335935,5),(33277343743,7),(17179733503,17),(7481724895,5),(29926899583,7),(17179869175,5),(10183180285,5),(40732721143,281)]) (hnext [5091590143,2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 40861078589 37 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node23 : ¬ mark [2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143]) (exc := [(8589934591,7),(20366360575,5),(4294959103,59),(17179836415,5),(8319335935,5),(4294933375,5),(17179733503,17),(7481724895,5),(4294967293,9241),(17179869175,5)]) (hnext [2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 27785969490 35 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst p
    exact node24 mark hnext

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node22 : ¬ mark [5091590143,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(8589934591,7),(34359738367,31),(17179836415,5),(17179733503,17),(7481724895,5),(29926899583,7),(16638671863,11),(10183180285,5)]) (hnext [5091590143,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 35902558132 37 (by decide +kernel))
  · decide +kernel
  · simp

include hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node21 : ¬ mark [478830393343,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := []) (exc := [(549755813887,7)]) (hnext [478830393343,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 549755813887 41 (by decide +kernel))
  · decide +kernel
  · simp

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node20 : ¬ mark [5091590143,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [5091590143,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node19 : ¬ mark [2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [5091590143,478830393343]) (exc := [(8589934591,7),(34359738367,31),(137438953471,223),(20366360575,5),(81465442303,7),(325861769215,5),(4294959103,59),(17179836415,5),(68719345663,20897),(274877382655,5),(4294933375,5),(17179733503,17),(68718934015,5),(274875736063,79),(7481724895,5),(29926899583,7),(119707598335,5),(4159667965,5),(16638671863,11),(66554687455,5),(266218749823,13),(4294967293,9241),(17179869175,5),(68719476703,17),(274877906815,5),(162930573841,7)]) (hnext [2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 503680865892 39 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node20 mark hover
    · exact node21 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node18 : ¬ mark [2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2147483647,5091590143]) (exc := [(8589934591,7),(20366360575,5),(4294959103,59),(17179836415,5),(4294933375,5),(17179733503,17),(7481724895,5),(4159667965,5),(16638671863,11)]) (hnext [2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 23996564418 35 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact node19 mark hover hnext
    · exact node22 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node17 : ¬ mark [5091590143,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [5091590143,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node16 : ¬ mark [2147483647,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [2147483647,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node15 : ¬ mark [2079833983,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [2079833983,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node14 : ¬ mark [1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [2079833983,2147483647,5091590143]) (exc := [(8589934591,7),(34359738367,31),(137438953471,223),(1272897535,5),(20366360575,5),(81465442303,7),(1073739775,5),(4294959103,59),(17179836415,5),(68719345663,20897),(8319335935,5),(33277343743,7),(133109374975,5),(1870431223,47),(7481724895,5),(29926899583,7),(119707598335,5),(2147466685,5),(8589866743,17),(34359466975,5),(137437867903,7),(162930573841,7)]) (hnext [1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943] 256649971276 39 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact node15 mark hover
    · exact node16 mark hover
    · exact node17 mark hover

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node13 : ¬ mark [233803903,33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [1073733343,2079833983,2147483647,5091590143]) (exc := [(536870911,233),(8589934591,7),(318224383,37),(1272897535,5),(268434943,7),(1073739775,5),(4294959103,59),(519958495,5),(8319335935,5),(268433335,5),(4294933375,5),(467607805,5),(1870431223,47),(7481724895,5)]) (hnext [233803903,33554167,16248703,4194271,524287,155383,131071,126943] 11141640109 35 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node14 mark hover hnext
    · exact node18 mark hover hnext
    · exact node23 mark hnext
    · exact node25 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node12 : ¬ mark [116916223,33554167,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [116916223,33554167,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node11 : ¬ mark [33554167,16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [116916223,233803903,1073733343,1108813087,2079833983,2147483647]) (exc := [(33554431,31),(134217727,7),(536870911,233),(467664895,5),(1870659583,13),(67100671,11),(268402687,7),(1073610751,19),(79556095,5),(318224383,37),(1272897535,5),(67108735,5),(268434943,7),(1073739775,5),(129989623,2239),(519958495,5),(67108333,17),(268433335,5),(58450975,5),(935215615,5),(69300817,23),(277203271,31),(233832001,13),(935328007,113)]) (hnext [33554167,16248703,4194271,524287,155383,131071,126943] 2428269023 33 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact node12 mark hover
    · exact node13 mark hover hnext
    · exact node26 mark hnext
    · exact node34 mark hnext
    · exact node38 mark hnext
    · exact node40 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node10 : ¬ mark [16777183,16248703,4194271,524287,155383,131071,126943] := by
  exact hover [16777183,16248703,4194271,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node9 : ¬ mark [16248703,4194271,524287,155383,131071,126943] := by
  apply branch (children := [16777183,33554167,116916223,233803903]) (exc := [(33554431,31),(134217727,7),(29229055,5),(16775167,1531),(67100671,11),(268402687,7),(19889023,7),(79556095,5),(318224383,37),(67108735,5),(268434943,7),(134216671,229),(32497405,5),(129989623,2239),(58450975,5),(69300817,23),(277203271,31),(233832001,13)]) (hnext [16248703,4194271,524287,155383,131071,126943] 398833604 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node10 mark hover
    · exact node11 mark hover hnext
    · exact node41 mark hnext
    · exact node42 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node8 : ¬ mark [4194271,524287,155383,131071,126943] := by
  apply branch (children := [16248703,16777183,33554167,116916223]) (exc := [(8388607,47),(33554431,31),(134217727,7),(7307263,17),(29229055,5),(16775167,1531),(67100671,11),(64994815,5),(4972255,5),(19889023,7),(79556095,5),(4194295,5),(67108735,5),(8388541,7),(134216671,229),(14612743,37),(58450975,5),(56616577,59),(69300817,23)]) (hnext [4194271,524287,155383,131071,126943] 134217727 29 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node9 mark hover hnext
    · exact node43 mark hover hnext
    · exact node81 mark hnext
    · exact node83 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node7 : ¬ mark [1048573,524287,155383,131071,126943] := by
  exact hover [1048573,524287,155383,131071,126943] (by decide +kernel)

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node6 : ¬ mark [1048447,524287,155383,131071,126943] := by
  exact hover [1048447,524287,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node5 : ¬ mark [524287,155383,131071,126943] := by
  apply branch (children := [1048447,1048573,4194271,16248703,16777183]) (exc := [(2097151,7),(8388607,47),(33554431,31),(1826815,5),(7307263,17),(29229055,5),(4193791,7),(16775167,1531),(1015543,211),(4062175,5),(1048567,13),(16777087,71),(1243063,89),(4972255,5),(19889023,7),(4194295,5),(3653185,5),(14612743,37)]) (hnext [524287,155383,131071,126943] 38077069 27 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact node6 mark hover
    · exact node7 mark hover
    · exact node8 mark hover hnext
    · exact node84 mark hnext
    · exact node86 mark hnext

include hover in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node4 : ¬ mark [262111,155383,131071,126943] := by
  exact hover [262111,155383,131071,126943] (by decide +kernel)

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node3 : ¬ mark [155383,131071,126943] := by
  apply branch (children := [262111,524287,1048447,4194271]) (exc := [(2097151,7),(456703,13),(1826815,5),(4193791,7),(253885,5),(1015543,211),(4062175,5),(262141,11),(1048567,13),(310765,5),(1243063,89),(4972255,5),(3653185,5)]) (hnext [155383,131071,126943] 5196224 23 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node4 mark hover
    · exact node5 mark hover hnext
    · exact node87 mark hnext
    · exact node92 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node2 : ¬ mark [131071,126943] := by
  apply branch (children := [155383,262111,524287,1048447]) (exc := [(456703,13),(621535,5),(253885,5),(1015543,211),(262141,11),(1048567,13)]) (hnext [131071,126943] 1350175 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node3 mark hover hnext
    · exact node93 mark hover hnext
    · exact node134 mark hnext
    · exact node140 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem node1 : ¬ mark [126943] := by
  apply branch (children := [131071,155383,262111,524287]) (exc := [(456703,13),(253885,5)]) (hnext [126943] 532066 21 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node2 mark hover hnext
    · exact node141 mark hnext
    · exact node152 mark hnext
    · exact node158 mark hnext

include hover hnext in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exhausted : ¬ mark [] := by
  apply branch (children := [126943,131071,155383,262111]) (exc := [(114175,5),(65527,7)]) (hnext [] 418884 19 (by decide +kernel))
  · decide +kernel
  · intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact node1 mark hover hnext
    · exact node159 mark hnext
    · exact node209 mark hnext
    · exact node216 mark hnext


end
end OMA.ThinTreeConcrete

/- The reciprocal-sum lower bound from @Katsurado's desk note #374256 and PR #90229.
The finite tree used here also permits a binary exponent of 48. -/

namespace OMA.ThinTreeApplication

open OMA.ThinTreeCertificate

/-- The forced ten-prime core and the gap below 41348 already force this
lower bound for every binary exponent at least 48. -/
theorem reciprocal_lower_of_48 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 48 ≤ padicValNat 2 n)
    (known : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<41348 →
      q∈({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) :
    (1:ℚ)/1000000000000 ≤ ∑ z∈S, 1/(z:ℚ) := by
  classical
  by_contra! hlt
  have hm2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
  have hP (p : ℕ) : p∈P ↔ p.Prime ∧ p≠2 ∧ p∣n ∧ ¬p^2∣n := by
    constructor
    · intro hm
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp hm
      obtain ⟨h2,hf⟩ := Finset.mem_erase.mp he
      exact ⟨Nat.prime_of_mem_primeFactors hf,h2,Nat.dvd_of_mem_primeFactors hf,hs⟩
    · rintro ⟨hp,h2,hdiv,hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp.mem_primeFactors hdiv hn.2.ne'⟩,hs⟩
  have big (z : ℕ) (hz : z∈S) : 1000000000000<z := by
    have zp : 0<(z:ℚ) := by exact_mod_cast ((hS z).mp hz).1.pos
    have term := Finset.single_le_sum (f:=fun t : ℕ => 1/(t:ℚ)) (fun _ _ => by positivity) hz
    have lt := (div_lt_div_iff₀ zp (by norm_num : (0:ℚ)<1000000000000)).mp (term.trans_lt hlt)
    exact_mod_cast (show (1000000000000:ℚ)<z by linarith)
  have C : (core []).toFinset = ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by decide
  have base : (core []).toFinset ⊆ P := by
    intro p hp
    have finite : ∀ t∈(core []).toFinset, t.Prime ∧ t≠2 ∧ t<1000000000000 := by
      intro t ht
      rw [C] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨prime,ne,tiny⟩ := finite p hp
    apply (hP p).mpr
    exact ⟨prime,ne,known p (C ▸ hp),fun sq => (not_lt_of_ge tiny.le) (big p ((hS p).mpr ⟨prime,ne,sq⟩))⟩
  have ext (q : ℕ) (hq : q∈P\(core []).toFinset) : 41347<q := by
    obtain ⟨hm,abs⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨prime,ne,dv,sq⟩ := (hP q).mp hm
    by_contra! le
    have all := small q prime dv sq (by omega)
    rw [C] at abs
    exact abs ((Finset.mem_insert.mp all).resolve_left ne)
  have hs : (∑ z∈S,(z:ℚ)⁻¹) ≤ (1:ℚ)/1000000000000 := by
    simpa only [one_div] using hlt.le
  apply drive hn hS hm2 big hP base ext
  · intro C hC
    exact OMA.ThinNodeBound.under hn hS hm2 hC
  · intro E T d nd sub low _ dlow od cut cert
    have pos (p : ℕ) (h : p∈core E) : 0<p := ((hP p).mp (sub (List.mem_toFinset.mpr h))).1.pos
    apply abundance_step nd pos low dlow cert
    intro far
    exact OMA.ThinNodeBound.bound hn hS hm2 ha (by norm_num) (by norm_num) hs
      low (by omega) od cut sub rfl far
  · exact OMA.ThinTreeConcrete.exhausted

/-- The reciprocal bound in the exact parameter range of PR #90229. -/
theorem reciprocal_lower (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 64 ≤ padicValNat 2 n)
    (known : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<41348 →
      q∈({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) :
    (1:ℚ)/1000000000000 ≤ ∑ z∈S, 1/(z:ℚ) :=
  reciprocal_lower_of_48 n hn S hS (by omega) known small

end OMA.ThinTreeApplication

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.ThinTreeApplication.reciprocal_lower
