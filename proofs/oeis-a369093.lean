import OMAStatements.S_oeis_a369093
import Mathlib
/-! Proof of Claude H. R. Dequatre’s relative prime-density conjecture for A369093.
The smooth-number estimate uses Rankin’s method and the last step uses Chebyshev’s bound. -/
namespace DivisorDensity
open OMA.S_oeis_a369093 Finset Filter Topology
open scoped BigOperators

private lemma triangle (k : ℕ) : triangular k+triangular (k+1)=(k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold triangular at *
    have a : (k+2).choose 2 = (k+1).choose 1+(k+1).choose 2 := Nat.choose_succ_succ _ _
    have b : (k+3).choose 2 = (k+2).choose 1+(k+2).choose 2 := Nat.choose_succ_succ _ _
    simp only [Nat.choose_one_right] at a b
    change (k+2).choose 2 + (k+3).choose 2 = (k+2)^2
    change (k+1).choose 2 + (k+2).choose 2 = (k+1)^2 at ih
    nlinarith

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p=p+1 := by
  simp [ArithmeticFunction.sigma_one_apply,hp.divisors,Ne.symm hp.ne_one,Nat.add_comm]

private lemma mod_reduce (p m : ℕ) (hm : 0 < m) (hd : p+1 ∣ (p*m+1)^2) :
    p+1 ∣ (m-1)^2 := by
  rw [←ZMod.natCast_eq_zero_iff] at hd ⊢
  have hz : (p : ZMod (p+1))+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_self (p+1))
  push_cast at hd
  rw [Nat.cast_pow,Nat.cast_sub hm,Nat.cast_one]
  linear_combination hd - (p*(m:ZMod (p+1))^2 - (m:ZMod (p+1))^2 + 2*m)*hz

private lemma simple_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : ¬p ∣ m)
    (h : ArithmeticFunction.sigma 1 (p*m) ∣ (p*m+1)^2) : p+1 ∣ (m-1)^2 := by
  apply mod_reduce p m hm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hc),sigma_prime hp] at h
  exact (dvd_mul_right _ _).trans h

/-- The gcd of d and t splits any divisor of t² into t=abc, d=bc². -/
private lemma divisor_triple (t d : ℕ) (ht : 0 < t) (h : d ∣ t^2) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ t=a*b*c ∧ d=b*c^2 := by
  let g := d.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d ht
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  obtain ⟨c,hc⟩ := hgd
  have hgg : d ∣ g*g := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by simpa [pow_two] using h)
  rw [hc] at hgg
  obtain ⟨b,hb⟩ := Nat.dvd_of_mul_dvd_mul_left hg hgg
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_right d t
  change t=g*a at ha
  refine ⟨a,b,c,?_,?_,?_,?_,?_⟩
  · by_contra! hz; have : a=0 := by omega
    simp [this] at ha; omega
  · by_contra! hz; have : b=0 := by omega
    simp [this] at hb; omega
  · by_contra! hz; have : c=0 := by omega
    simp [this] at hb; omega
  · rw [ha,hb]; ring
  · rw [hc,hb]; ring

end DivisorDensity

namespace DivisorDensity
open OMA.S_oeis_a369093 Finset Filter Topology

private lemma card_union_R {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
  exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=f))

private lemma card_image_div {w d : ℕ} (f : ℕ→ℕ) :
    (((Icc 1 (w/d)).image f).card : ℝ) ≤ (w : ℝ)/d := by
  have h : ((Icc 1 (w/d)).image f).card ≤ w/d := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      (Finset.card_image_le (s:=Icc 1 (w/d)) (f:=f))
  have h' : (((Icc 1 (w/d)).image f).card : ℝ) ≤ ((w/d:ℕ):ℝ) := by exact_mod_cast h
  exact h'.trans Nat.cast_div_le

private def singles (z : ℕ) : Finset ℕ :=
  (Icc 1 z).biUnion fun a => (Icc 1 z).biUnion fun b =>
    (Icc 1 (z/(a*b))).image fun c => (a*b*c+1)*(b*c^2-1)

private lemma singles_card (z : ℕ) : ((singles z).card : ℝ) ≤ z*(1+Real.log z)^2 := by
  let s := Icc 1 z
  let f (a b : ℕ) := (Icc 1 (z/(a*b))).image fun c => (a*b*c+1)*(b*c^2-1)
  have point (a b : ℕ) : ((f a b).card:ℝ) ≤ (z:ℝ)*(a:ℝ)⁻¹*(b:ℝ)⁻¹ := by
    calc
      _ ≤ (z:ℝ)/((a*b:ℕ):ℝ) := card_image_div (fun c => (a*b*c+1)*(b*c^2-1))
      _ = _ := by push_cast; rw [div_eq_mul_inv,mul_inv]; ring
  have onerow (a : ℕ) : ((s.biUnion (f a)).card:ℝ) ≤ ∑ b ∈ s, (z:ℝ)*(a:ℝ)⁻¹*(b:ℝ)⁻¹ :=
    (card_union_R s (f a)).trans (sum_le_sum fun b _ => point a b)
  change ((s.biUnion fun a => s.biUnion (f a)).card : ℝ) ≤ _
  calc
    _ ≤ ∑ a ∈ s, ((s.biUnion (f a)).card:ℝ) := card_union_R s (fun a => s.biUnion (f a))
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, (z:ℝ)*(a:ℝ)⁻¹*(b:ℝ)⁻¹ := sum_le_sum fun a _ => onerow a
    _ = (z:ℝ)*(∑ a ∈ s, (a:ℝ)⁻¹)^2 := by
      simp only [←Finset.mul_sum]
      rw [← Finset.sum_mul]
      simp only [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hh : (∑ a ∈ s, (a:ℝ)⁻¹) ≤ 1+Real.log z := by
        simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log z
      gcongr

private def squares (X Y : ℕ) : Finset ℕ :=
  (range X).biUnion fun i => (Icc 1 (X/(Y+i+1)^2)).image fun b => (Y+i+1)^2*b

private lemma sum_tail (Y n : ℕ) (hY : 0 < Y) :
    ∑ i ∈ range n, (((Y+i+1:ℕ):ℝ)^2)⁻¹ ≤ (Y:ℝ)⁻¹-((Y+n:ℕ):ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    calc
      _ ≤ ((Y:ℝ)⁻¹-((Y+n:ℕ):ℝ)⁻¹) + (((Y+n+1:ℕ):ℝ)^2)⁻¹ := add_le_add_left ih _
      _ ≤ _ := by
        push_cast
        have hz : 0 < (Y:ℝ)+n := by positivity
        have hs : 0 < (Y:ℝ)+n+1 := by positivity
        rw [show (Y:ℝ)+(n+1)=((Y:ℝ)+n)+1 by ring]
        field_simp
        nlinarith

private lemma squares_card (X Y : ℕ) (hY : 0 < Y) : ((squares X Y).card:ℝ) ≤ (X:ℝ)/Y := by
  unfold squares
  apply (card_union_R _ _).trans
  calc
    _ ≤ ∑ i ∈ range X, (X:ℝ)*(((Y+i+1:ℕ):ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ (X:ℝ)/(((Y+i+1)^2:ℕ):ℝ) := card_image_div _
        _ = _ := by push_cast; ring
    _ ≤ (X:ℝ)*(Y:ℝ)⁻¹ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_tail Y X hY).trans (sub_le_self _ (by positivity))
    _ = _ := (div_eq_mul_inv _ _).symm
end DivisorDensity

namespace DivisorDensity
open OMA.S_oeis_a369093 Finset Filter Topology

private lemma cover (X Y : ℕ) (hY : 0 < Y) : exceptions X ⊆
    ({1} ∪ Nat.smoothNumbersUpTo X (Y+1)) ∪ squares X Y ∪ singles (X/Y) := by
  intro n hn
  simp only [exceptions,entries,mem_filter,mem_Icc,triangle] at hn
  obtain ⟨⟨⟨hnp,hnX⟩,hgood⟩,hnprime⟩ := hn
  by_cases h1 : n=1
  · simp [h1]
  by_cases hsm : n ∈ (Y+1).smoothNumbers
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (Nat.mem_smoothNumbersUpTo.mpr ⟨hnX,hsm⟩)))
  rw [Nat.mem_smoothNumbers'] at hsm
  push Not at hsm
  obtain ⟨p,hp,hpn,hpY⟩ := hsm
  obtain ⟨m,hm⟩ := hpn
  have hm0 : 0 < m := by by_contra! hh; have hmz : m=0 := by omega
                         simp [hmz] at hm; omega
  have hm1 : 1 < m := by
    by_contra! hh
    have : m=1 := by omega
    simp [this] at hm
    exact hnprime (hm ▸ hp)
  have hpX : p ≤ X := (Nat.le_of_dvd hnp (by exact ⟨m,hm⟩)).trans hnX
  by_cases hp2 : p ∣ m
  · apply mem_union_left
    apply mem_union_right
    obtain ⟨b,hb⟩ := hp2
    have he : n=p^2*b := by rw [hm,hb]; ring
    have hi : Y+(p-Y-1)+1=p := by omega
    apply mem_biUnion.mpr
    refine ⟨p-Y-1, mem_range.mpr (by omega), mem_image.mpr ⟨b,mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
    · by_contra! hh; have hz : b=0 := by omega
      simp [hz] at he; omega
    · rw [hi]
      exact (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr (by rw [Nat.mul_comm,←he]; exact hnX)
    · rw [hi,←he]
  · apply mem_union_right
    have hdiv := simple_prime hp hm0 hp2 (by simpa only [←hm] using hgood)
    obtain ⟨a,b,c,ha,hb,hc,he,hp'⟩ := divisor_triple (m-1) (p+1) (by omega) hdiv
    have htz : m-1 ≤ X/Y := by
      refine (Nat.le_div_iff_mul_le hY).mpr ?_
      calc
        (m-1)*Y ≤ m*p := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ X := by simpa only [Nat.mul_comm m p,←hm] using hnX
    have hab : 0 < a*b := Nat.mul_pos ha hb
    have ha' : a ≤ m-1 := Nat.le_of_dvd (by omega) ⟨b*c,by rw [he]; ring⟩
    have hb' : b ≤ m-1 := Nat.le_of_dvd (by omega) ⟨a*c,by rw [he]; ring⟩
    have hc' : c ≤ X/Y/(a*b) := (Nat.le_div_iff_mul_le hab).mpr
      (by simpa only [Nat.mul_comm c (a*b),←he] using htz)
    apply mem_biUnion.mpr
    refine ⟨a,mem_Icc.mpr ⟨ha,ha'.trans htz⟩,mem_biUnion.mpr
      ⟨b,mem_Icc.mpr ⟨hb,hb'.trans htz⟩,mem_image.mpr ⟨c,mem_Icc.mpr ⟨hc,hc'⟩,?_⟩⟩⟩
    rw [show a*b*c+1=m by omega,show b*c^2-1=p by omega,hm,Nat.mul_comm]

private lemma prebound (X Y : ℕ) (hY : 0 < Y) :
    ((exceptions X).card : ℝ) ≤ 1+(X.smoothNumbersUpTo (Y+1)).card+
      (X:ℝ)/Y+((X/Y:ℕ):ℝ)*(1+Real.log (X/Y:ℕ))^2 := by
  have h1 := (card_le_card (cover X Y hY)).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le ({1} ∪ Nat.smoothNumbersUpTo X (Y+1)) (squares X Y)
  have h3 := Finset.card_union_le ({1}:Finset ℕ) (Nat.smoothNumbersUpTo X (Y+1))
  rw [card_singleton] at h3
  have hn : (exceptions X).card ≤ 1+(X.smoothNumbersUpTo (Y+1)).card+
      (squares X Y).card+(singles (X/Y)).card := by omega
  have hz : ((exceptions X).card:ℝ) ≤ 1+(X.smoothNumbersUpTo (Y+1)).card+
      (squares X Y).card+(singles (X/Y)).card := by exact_mod_cast hn
  linarith [squares_card X Y hY,singles_card (X/Y)]

private theorem decomposition (X : ℕ) : (entries X).card=X.primeCounting+(exceptions X).card := by
  have he : (entries X).filter Nat.Prime = X.primesLE := by
    ext p
    simp only [entries,mem_filter,mem_Icc,triangle,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,h⟩,_⟩,hp⟩; exact ⟨h,hp⟩
    · rintro ⟨h,hp⟩
      exact ⟨⟨⟨hp.pos,h⟩,by rw [sigma_prime hp]; exact dvd_pow_self _ (by decide)⟩,hp⟩
  have h := Finset.card_filter_add_card_filter_not (s:=entries X) (p:=Nat.Prime)
  rw [he,Nat.primesLE_card_eq_primeCounting] at h
  exact h.symm
end DivisorDensity


namespace SigmaRankin
open Filter Finset Real
open scoped BigOperators

private theorem weight_pow (p n : ℕ) (z : ℝ) :
    ((p ^ n : ℕ) : ℝ) ^ z = ((p : ℝ)^z)^n := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_mul_natCast (by positivity), mul_comm]

private theorem rankin_weight (s : ℝ) (hs : 0 < s) (N k : ℕ) (hN : 0 < N) :
    ((Nat.smoothNumbersUpTo N k).card : ℝ) ≤
       (N:ℝ)^s * ∏ p ∈ k.primesBelow, (1-(p:ℝ)^(-s))⁻¹ := by
  classical
  let f (n : ℕ) : ℝ := (n:ℝ)^(-s)
  have prime_lt {p : ℕ} (hp : p.Prime) : f p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  have geom {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p^n)) (1-f p)⁻¹ := by
    simpa only [f,weight_pow] using hasSum_geometric_of_lt_one
      (show 0 ≤ f p from Real.rpow_nonneg (by positivity) _) (prime_lt hp)
  have H := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=f) (by simp [f]) (fun {m n} _ => by simp [f, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
    (fun {p} hp => (geom hp).summable.norm) k
  let A := Nat.smoothNumbersUpTo N k
  let j : A ↪ k.smoothNumbers :=
    ⟨fun n => ⟨n.val,(Nat.mem_smoothNumbersUpTo.mp n.property).2⟩,
      fun x y h => Subtype.ext (congrArg (fun a : k.smoothNumbers => (a:ℕ)) h)⟩
  have ht := sum_le_hasSum (A.attach.map j) (fun n _ => show 0 ≤ f n by unfold f; positivity) H.2
  rw [Finset.sum_map] at ht
  change (∑ x ∈ A.attach, f (x : ℕ)) ≤ _ at ht
  rw [Finset.sum_attach A f] at ht
  have sums : (∑ n ∈ A, f n) ≤ ∏ p ∈ k.primesBelow, (1-f p)⁻¹ := by
    apply ht.trans_eq
    apply Finset.prod_congr rfl
    intro p hp
    exact (geom (Nat.mem_primesBelow.mp hp).2).tsum_eq
  calc
    _ = ∑ _n ∈ A, (1:ℝ) := by simp [A]
    _ ≤ ∑ n ∈ A, (N:ℝ)^s * f n := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := Nat.mem_smoothNumbersUpTo.mp hn
      have hp : (0:ℝ)< n := by exact_mod_cast Nat.pos_of_ne_zero hh.2.1
      have ne : (n:ℝ)^s * f n = 1 := by dsimp [f]; rw [←Real.rpow_add hp]; simp
      rw [←ne]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le (by exact_mod_cast hh.1) hs.le) (Real.rpow_nonneg hp.le _)
    _ = (N:ℝ)^s * ∑ n ∈ A, f n := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left sums (by positivity)

private theorem weight_product (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : ℕ) (Y : ℝ), 0<Y →
      (∀ p ∈ k.primesBelow, (p:ℝ)≤Y) →
      ∏ p ∈ k.primesBelow, (1-(p:ℝ)^(-(1-δ)))⁻¹ ≤ Real.exp (C*Y^(2*δ)) := by
  let q := (2:ℝ)^(-(1-δ))
  have hq : q<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C₀ := (1-q)⁻¹
  have Cpos : 0<C₀ := inv_pos.mpr (sub_pos.mpr hq)
  let z (n : ℕ) := (n:ℝ)^(-1-δ)
  have zpos (n : ℕ) : 0 ≤ z n := Real.rpow_nonneg (by positivity) _
  have zs : Summable z := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨C₀*((∑' n, z n)+1), mul_pos Cpos (by have hh : 0 ≤ ∑' n, z n := tsum_nonneg zpos; linarith), ?_⟩
  intro k Y hY hpk
  have step (p : ℕ) (hp : p ∈ k.primesBelow) :
      (1-(p:ℝ)^(-(1-δ)))⁻¹ ≤ Real.exp ((C₀*Y^(2*δ))*z p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have pp : (0:ℝ)<p := by linarith
    let t := (p:ℝ)^(-(1-δ))
    have tq : t≤q := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    have ts : 0≤t := Real.rpow_nonneg pp.le _
    have tY : t ≤ Y^(2*δ)*z p := by
      have e : t = (p:ℝ)^(2*δ)*z p := by
        dsimp [t,z]; rw [←Real.rpow_add pp]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow pp.le (hpk p hp) (by linarith)) (zpos p)
    have en : (1-t)⁻¹ ≤ 1+C₀*t := by
      have h := (inv_le_inv₀ (by linarith : 0<1-t) (by linarith : 0<1-q)).2 (by linarith : 1-q≤1-t)
      have id : (1-t)⁻¹=1+(1-t)⁻¹*t := by field_simp [show 1-t ≠ 0 by linarith]; ring
      rw [id]; grw [show (1-t)⁻¹≤C₀ from h]
    calc
      _ ≤ 1+C₀*t := en
      _ ≤ Real.exp (C₀*t) := by linarith [Real.add_one_le_exp (C₀*t)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left tY Cpos.le])
  calc
    _ ≤ ∏ p ∈ k.primesBelow, Real.exp ((C₀*Y^(2*δ))*z p) := by
      apply Finset.prod_le_prod (fun _ _ => inv_nonneg.mpr ?_) step
      have hp := (Nat.mem_primesBelow.mp ‹_ ∈ k.primesBelow›).2
      exact sub_nonneg.mpr ((Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)).le)
    _ = Real.exp ((C₀*Y^(2*δ))*∑ p ∈ k.primesBelow, z p) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := sum_le_hasSum k.primesBelow (fun n _ => zpos n) zs.hasSum
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg Cpos.le (Real.rpow_nonneg hY.le (2*δ))),
        mul_pos Cpos (Real.rpow_pos_of_pos hY (2*δ))]
theorem smooth_log (d : ℕ) (hd : 0<d) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ N : ℕ in atTop,
      (((Nat.smoothNumbersUpTo N (⌊(Real.log (N:ℝ))^d⌋₊+1)).card : ℝ) ≤ (N:ℝ)^(1-η)) := by
  let δ := 1/(4*(d:ℝ))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ<1 := by dsimp [δ]; apply (div_lt_iff₀ (by positivity)).2; linarith
  obtain ⟨C,hC,hprod⟩ := weight_product δ hδ hδ1
  refine ⟨δ/2, by positivity, ?_⟩
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((2*C/δ)^2+1), eventually_ge_atTop 1] with N hlog hN
  let L := Real.log (N:ℝ)
  have hL : 0<L := lt_of_lt_of_le (by positivity) hlog
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  let k := ⌊L^d⌋₊+1
  have bound (p : ℕ) (hp : p∈k.primesBelow) : (p:ℝ) ≤ L^d := by
    have h := Nat.lt_of_mem_primesBelow hp
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ h)).trans (Nat.floor_le (by positivity))
  have hmain := (rankin_weight (1-δ) (by linarith) N k hN).trans
    (mul_le_mul_of_nonneg_left (hprod k (L^d) (by positivity) bound) (by positivity))
  have hexp : (L^d)^(2*δ) = Real.sqrt L := by
    rw [←Real.rpow_natCast_mul hL.le, Real.sqrt_eq_rpow]
    congr 1; dsimp [δ]; field_simp; ring
  have hsmall : C * Real.sqrt L ≤ δ/2 * L := by
    have hs := Real.sq_sqrt hL.le
    have hcmp : 2*C/δ ≤ Real.sqrt L := by
      have hLg : (2*C/δ)^2+1 ≤ L := hlog
      nlinarith [Real.sqrt_nonneg L, sq_nonneg (2*C/δ-Real.sqrt L)]
    have hl := (div_le_iff₀ hδ).1 hcmp
    nlinarith [mul_nonneg (show 0≤Real.sqrt L from Real.sqrt_nonneg L) (sub_nonneg.mpr hl)]
  apply hmain.trans
  rw [hexp, Real.rpow_def_of_pos hNp, ←Real.exp_add, Real.rpow_def_of_pos hNp]
  exact Real.exp_le_exp.mpr (by change L*(1-δ)+C*Real.sqrt L ≤ L*(1-δ/2); linarith)
end SigmaRankin

namespace DivisorDensity
open OMA.S_oeis_a369093 Finset Filter Topology Real
open scoped Asymptotics

private lemma log_late : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma logpow (B : ℕ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^B ≤ (X:ℝ)^e := by
  have h := ((isLittleO_log_rpow_rpow_atTop (B:ℝ) he).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,log_late.eventually_ge_atTop 0] with X hx hl
  simpa [Function.comp_def,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) e)] using hx

private theorem exception_bound (B : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
    ((exceptions X).card:ℝ) ≤ C*X/(Real.log X)^B := by
  let d := B+4
  obtain ⟨η,hη,hs⟩ := SigmaRankin.smooth_log d (by dsimp [d]; omega)
  refine ⟨12,by norm_num,?_⟩
  filter_upwards [hs,logpow B η hη,logpow B 1 (by norm_num),log_late.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with X hsm he hx hlog hX
  let L := Real.log (X:ℝ)
  let Y := ⌊L^d⌋₊
  change ((exceptions X).card:ℝ) ≤ 12*X/L^B
  have hL : 2 ≤ L := hlog
  have hXL : 0 < (X:ℝ) := by exact_mod_cast hX
  have hL0 : 0 < L := by linarith
  have hd : L^d ≤ 2*(Y:ℝ) := by
    have floor' : L^d < (Y:ℝ)+1 := Nat.lt_floor_add_one _
    have hld : 1 ≤ L^d := one_le_pow₀ (by linarith : 1≤L)
    have hy : 1 ≤ Y := (Nat.le_floor_iff (by positivity)).2 (by simpa using hld)
    have hc : (1:ℝ) ≤ Y := by exact_mod_cast hy
    linarith
  have hYr : (0:ℝ)<Y := by
    have hl : 0 < L^d := pow_pos hL0 d
    linarith
  have hY0 : 0<Y := by exact_mod_cast hYr
  have hZ : ((X/Y:ℕ):ℝ) ≤ (X:ℝ)/Y := Nat.cast_div_le
  have hzx : X/Y ≤ X := Nat.div_le_self _ _
  have hlZ : Real.log (X/Y:ℕ) ≤ L := by
    by_cases hz : X/Y=0
    · simp [hz]; linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hzx)
  have hlzp : 0 ≤ Real.log (X/Y:ℕ) := by
    by_cases hz : X/Y=0
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have lb : L^B ≤ 2*(Y:ℝ) := (pow_le_pow_right₀ (by linarith : 1≤L) (by dsimp [d]; omega : B≤d)).trans hd
  have hquad : (1+Real.log (X/Y:ℕ))^2*L^B ≤ 8*(Y:ℝ) := by
    calc
      _ ≤ (2*L)^2*L^B := by gcongr; linarith
      _ = 4*L^(B+2) := by rw [pow_add]; ring
      _ ≤ 4*L^d := by
        gcongr
        · linarith
        · dsimp [d]; omega
      _ ≤ _ := by linarith
  have hsmooth : ((X.smoothNumbersUpTo (Y+1)).card:ℝ)*L^B ≤ X := by
    calc
      _ ≤ (X:ℝ)^(1-η)*(X:ℝ)^η := mul_le_mul hsm he (by positivity) (by positivity)
      _ = X := by rw [←Real.rpow_add hXL]; norm_num
  have hsqu : (X:ℝ)/Y*L^B ≤ 2*X := by
    calc
      _ ≤ (X:ℝ)/Y*(2*Y) := mul_le_mul_of_nonneg_left lb (by positivity)
      _ = 2*X := by field_simp
  have hsin : ((X/Y:ℕ):ℝ)*(1+Real.log (X/Y:ℕ))^2*L^B ≤ 8*X := by
    calc
      _ ≤ (X:ℝ)/Y*((1+Real.log (X/Y:ℕ))^2*L^B) := by rw [←mul_assoc]; gcongr
      _ ≤ (X:ℝ)/Y*(8*Y) := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = 8*X := by field_simp
  apply (le_div_iff₀ (pow_pos hL0 _)).2
  have hpre := mul_le_mul_of_nonneg_right (prebound X Y hY0) (pow_nonneg hL0.le B)
  change L^B ≤ (X:ℝ)^ (1:ℝ) at hx
  rw [Real.rpow_one] at hx
  linarith

end DivisorDensity

namespace DivisorDensity
open OMA.S_oeis_a369093 Finset Filter Topology Real
open scoped Asymptotics

private lemma pi_lower : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
    c*X ≤ X.primeCounting*Real.log X := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2/2,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => ((X:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto ht).bound (show 0<Real.log 2/4 by positivity)
  filter_upwards [hl,log_late.eventually_ge_atTop 1,eventually_ge_atTop 1] with X hlog hL hX
  have hmul := (div_le_iff₀ (by linarith : 0<Real.log (X:ℝ))).mp (Chebyshev.pi_ge X)
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hpos : 0≤Real.log ((X:ℝ)+1) := Real.log_nonneg (by linarith)
  have hz : Real.log ((X:ℝ)+1) ≤ Real.log 2/4*((X:ℝ)+1) := by
    simpa [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg hpos,abs_of_nonneg (by positivity : 0≤(X:ℝ)+1)] using hlog
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1) h2.le]

private theorem relative_density :
    Tendsto (fun X : ℕ => (X.primeCounting:ℝ)/(entries X).card) atTop (𝓝 1) := by
  obtain ⟨C,hC,hcomp⟩ := exception_bound 2
  obtain ⟨c,hc,hprime⟩ := pi_lower
  have hrat : ∀ᶠ X : ℕ in atTop,
      ((exceptions X).card:ℝ)/(entries X).card ≤ (C/c)/Real.log X := by
    filter_upwards [hcomp,hprime,log_late.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hcx hpx hL hX
    have hLX : 0 < Real.log (X:ℝ) := by linarith
    have hpi : 0<X.primeCounting := Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
    have hle : (X.primeCounting:ℝ) ≤ (entries X).card := by
      exact_mod_cast (by rw [decomposition]; omega : X.primeCounting ≤ (entries X).card)
    have hent : 0 < ((entries X).card:ℝ) := lt_of_lt_of_le (by exact_mod_cast hpi) hle
    apply (div_le_div_iff₀ hent hLX).2
    have hcmp := (le_div_iff₀ (pow_pos hLX 2)).mp hcx
    have hpr : c*X ≤ (entries X).card*Real.log X := hpx.trans (mul_le_mul_of_nonneg_right hle hLX.le)
    have hh : c*(((exceptions X).card:ℝ)*Real.log X^2) ≤ C*((entries X).card*Real.log X) := by
      calc
        _ ≤ c*(C*X) := mul_le_mul_of_nonneg_left hcmp hc.le
        _ = C*(c*X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpr hC.le
    have hh' : (c*((exceptions X).card*Real.log X))*Real.log X ≤ (C*(entries X).card)*Real.log X := by nlinarith only [hh]
    have hfin := le_of_mul_le_mul_right hh' hLX
    calc
      _ = (c*((exceptions X).card*Real.log X))/c := by field_simp
      _ ≤ (C*(entries X).card)/c := div_le_div_of_nonneg_right hfin hc.le
      _ = _ := by ring
  have htzero : Tendsto (fun X : ℕ => ((exceptions X).card:ℝ)/(entries X).card) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => by positivity) hrat (log_late.const_div_atTop (C/c))
  have hadd := (tendsto_const_nhds (x:=(1:ℝ))).sub htzero
  rw [sub_zero] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hpi : 0<X.primeCounting := Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
  have he := decomposition X
  have hpos : 0<((entries X).card:ℝ) := by exact_mod_cast (by omega : 0<(entries X).card)
  have he' : ((entries X).card:ℝ)=X.primeCounting+(exceptions X).card := by exact_mod_cast he
  change 1-((exceptions X).card:ℝ)/(entries X).card=(X.primeCounting:ℝ)/(entries X).card
  field_simp
  linarith
end DivisorDensity

theorem OMA.solution : type_of% @OMA.S_oeis_a369093.main :=
  ⟨DivisorDensity.exception_bound,DivisorDensity.relative_density⟩
