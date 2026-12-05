import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OddComponentEstimate

open Finset

def generic (p : ℕ) : ℚ := (p + 1 : ℚ) / (p - 1 : ℚ)

def weight (p : ℕ) : ℚ :=
  if p = 3 then 1 else
  if p = 7 then 1245743/1000000 else
  if p = 13 then 43601/40000 else
  if p = 19 then 27451/25000 else
  if p = 31 then 1053499/1000000 else
  if p = 37 then 521569/500000 else
  if p = 43 then 1026667/1000000 else
  if p = 61 then 1020577/1000000 else
  if p = 67 then 203419/200000 else
  if p = 73 then 1015687/1000000 else
  if p = 97 then 1016863/1000000 else
  if p = 103 then 506083/500000 else
  if p = 109 then 505051/500000 else
  if p = 127 then 100901/100000 else
  if p = 151 then 125947/125000 else
  if p = 163 then 1007681/1000000 else
  if p = 181 then 251729/250000 else
  if p = 193 then 503243/500000 else
  if p = 223 then 251403/250000 else
  if p = 241 then 200949/200000 else
  generic p

lemma large_weight {p : ℕ} (h : 257 ≤ p) : weight p = generic p := by
  simp only [weight, if_neg (show p ≠ 3 by omega),
    if_neg (show p ≠ 7 by omega),
    if_neg (show p ≠ 13 by omega),
    if_neg (show p ≠ 19 by omega),
    if_neg (show p ≠ 31 by omega),
    if_neg (show p ≠ 37 by omega),
    if_neg (show p ≠ 43 by omega),
    if_neg (show p ≠ 61 by omega),
    if_neg (show p ≠ 67 by omega),
    if_neg (show p ≠ 73 by omega),
    if_neg (show p ≠ 97 by omega),
    if_neg (show p ≠ 103 by omega),
    if_neg (show p ≠ 109 by omega),
    if_neg (show p ≠ 127 by omega),
    if_neg (show p ≠ 151 by omega),
    if_neg (show p ≠ 163 by omega),
    if_neg (show p ≠ 181 by omega),
    if_neg (show p ≠ 193 by omega),
    if_neg (show p ≠ 223 by omega),
    if_neg (show p ≠ 241 by omega)]

def candidates (n : ℕ) : Bool :=
  n % 3 == 1 && [5,7,11,13,17,19,23,29,31].all (fun d => n == d || n % d != 0)

lemma pass {n : ℕ} (hn : n.Prime) (h : n % 3 = 1) : candidates n = true := by
  simp only [candidates, h, beq_self_eq_true, Bool.true_and, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  intro d hd
  by_cases he : n = d
  · exact Or.inl he
  right
  intro hm
  have dd := Nat.dvd_of_mod_eq_zero hm
  have hd1 := (Nat.dvd_prime hn).mp dd
  rcases hd1 with hd1 | hd1
  · subst d
    simp at hd
  · exact he hd1.symm

lemma uniform_weight {p : ℕ} (hp : p.Prime) (hr : p % 3 = 1) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ generic p := by
  by_cases hs : p < 257
  · have cert : ∀ t : Fin 257, t.val % 3 = 1 → t.val.Prime →
        1 + 1 / (t.val : ℚ) ≤ weight t.val ∧ weight t.val ≤ generic t.val := by decide +kernel
    exact cert ⟨p, hs⟩ hr hp
  · have he : weight p = generic p := by
      exact large_weight (by omega)
    refine ⟨?_, he.le⟩
    rw [he]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp.two_le

def special : List ℕ := [7,13,19,31,37,43,61,67,73,97,103,109,127,151,163,181,193,223,241]

def crossing (c : ℕ) : ℕ :=
  if c = 7 then 24 else
  if c = 13 then 166 else
  if c = 19 then 48 else
  if c = 31 then 99 else
  if c = 37 then 129 else
  if c = 43 then 601 else
  if c = 61 then 487 else
  if c = 67 then 937 else
  if c = 73 then 1021 else
  if c = 97 then 310 else
  if c = 103 then 823 else
  if c = 109 then 2177 else
  if c = 127 then 1776 else
  if c = 151 then 2113 else
  if c = 163 then 1303 else
  if c = 181 then 1447 else
  if c = 193 then 1542 else
  if c = 223 then 1783 else
  if c = 241 then 3373 else
  2

def edgeOK (c m : ℕ) : Bool :=
  let p := c*m-1
  decide (p < crossing c → p % 3 = 1 → p.Prime → (1+1/(c:ℚ))*weight p ≤ weight c)

private lemma checked_edges : special.all (fun c => (List.range 21).all (edgeOK c)) = true := by
  decide +kernel

private lemma checked_tail : special.all (fun c => decide (2 ≤ crossing c ∧ crossing c ≤ 20*c ∧
    (1+1/(c:ℚ))*generic (crossing c) ≤ weight c)) = true := by decide +kernel

lemma clean_step {c p : ℕ} (hc : c.Prime) (hcr : c % 3 = 1) (hp : p.Prime)
    (hpr : p % 3 = 1) (hd : c ∣ p+1) (hne : weight c ≠ generic c) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have small : c < 257 := by
    by_contra! h
    exact hne (large_weight h)
  have cert : ∀ t : Fin 257, t.val % 3 = 1 → weight t.val ≠ generic t.val → t.val ∈ special := by decide +kernel
  have hit := cert ⟨c,small⟩ hcr hne
  have hcut := of_decide_eq_true (List.all_eq_true.mp checked_tail c hit)
  by_cases h : p < crossing c
  · obtain ⟨m,hm⟩ := hd
    have pos := hc.one_lt
    have hm20 : m < 21 := by
      by_contra! hge
      have high := Nat.mul_le_mul_left c hge
      have low := hcut.2.1
      nlinarith
    have edge := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked_edges c hit) m
      (List.mem_range.mpr hm20))
    change c*m-1 < crossing c → (c*m-1)%3 = 1 → (c*m-1).Prime → _ at edge
    rw [show c*m-1 = p by omega] at edge
    exact edge h hpr hp
  · refine le_trans (mul_le_mul_of_nonneg_left ((uniform_weight hp hpr).2.trans ?_) (by positivity)) hcut.2.2
    have one : (2:ℚ) ≤ crossing c := by exact_mod_cast hcut.1
    have order : (crossing c : ℚ) ≤ p := by exact_mod_cast (show crossing c ≤ p by omega)
    unfold generic
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

end OddComponentEstimate


namespace OddComponentEstimate
open Finset

lemma partial_euler {S A : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (inside : ∀ v ∈ A, ∀ p, p.Prime → p ∣ v → p ∈ S) :
    ∑ v ∈ A, (1 / (v : ℝ)) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  let mu : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have small {p : ℕ} (hp : p.Prime) : ‖mu p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := mu) small S).2
  let emb : {v // v ∈ A} ↪ Nat.factoredNumbers S :=
    ⟨fun v => ⟨v.val, Nat.mem_factoredNumbers'.mpr (inside v.val v.property)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers S => x.val) h)⟩
  have h := (H.summable.sum_le_tsum (A.attach.map emb) (fun i _ => show 0 ≤ (i.val : ℝ)⁻¹ by positivity)).trans_eq H.tsum_eq
  rw [Finset.sum_map] at h
  have hs : S.filter Nat.Prime = S := Finset.filter_true_of_mem pr
  rw [hs] at h
  change (∑ v ∈ A.attach, (v.val : ℝ)⁻¹) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ at h
  rw [Finset.sum_attach A (fun v : ℕ => (v:ℝ)⁻¹)] at h
  simpa only [one_div] using h

lemma chord {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 17 / 40) :
    Real.exp x ≤ 1 + 5 / 4 * x := by
  have t := Real.exp_bound' hx (show x ≤ 1 by linarith) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at t
  have x2 := mul_le_mul_of_nonneg_left hb hx
  have x3 := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
  have x4 := mul_le_mul_of_nonneg_left hb (pow_nonneg hx 3)
  have x5 := mul_le_mul_of_nonneg_left hb (pow_nonneg hx 4)
  nlinarith

lemma composite_reciprocals {S V : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime) (cap : (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ 17/40)
    (composite : ∀ v ∈ V, v ≠ 1 ∧ ¬ v.Prime ∧ ∀ p, p.Prime → p ∣ v → p ∈ S) :
    ∑ v ∈ V, 1 / (v : ℝ) ≤ ∑ p ∈ S, (5 / 4 / ((p : ℝ)-1) - 1/(p : ℝ)) := by
  classical
  have hdis : Disjoint S V := Finset.disjoint_left.mpr (fun {p} hS hV => (composite p hV).2.1 (pr p hS))
  have h1 : 1 ∉ S ∪ V := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.not_prime_one (pr _ h)
    · exact (composite _ h).1 rfl
  have all := partial_euler (S := S) (A := insert 1 (S ∪ V)) pr (by
    intro v hv p hp hd
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact (hp.not_dvd_one hd).elim
    rcases Finset.mem_union.mp h with h | h
    · rwa [((Nat.prime_dvd_prime_iff_eq hp (pr _ h)).mp hd)]
    · exact (composite _ h).2.2 p hp hd)
  rw [Finset.sum_insert h1, Finset.sum_union hdis] at all
  simp only [Nat.cast_one, div_one] at all
  have hf {p : ℕ} (hp : p ∈ S) : (1 - 1/(p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ)-1) := by
    have h : (1 : ℝ) < p := by exact_mod_cast (pr _ hp).one_lt
    have h0 : (p:ℝ) ≠ 0 := by linarith
    have h1p : (p:ℝ)-1 ≠ 0 := by linarith
    rw [show (1 - 1/(p:ℝ)) = ((p:ℝ)-1)/p by field_simp]
    rw [inv_div]
    field_simp <;> ring
  rw [Finset.prod_congr rfl fun p hp => hf hp] at all
  have e : ∏ p ∈ S, (1 + 1 / ((p : ℝ)-1)) ≤ Real.exp (∑ p ∈ S, 1 / ((p : ℝ)-1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hh : (1 : ℝ) < p := by exact_mod_cast (pr p hp).one_lt
      positivity
    · intro p hp
      linarith [Real.add_one_le_exp (1 / ((p : ℝ)-1))]
  have ch := chord (x := ∑ p ∈ S, 1 / ((p : ℝ)-1)) (by
    apply Finset.sum_nonneg
    intro p hp
    have hh : (1 : ℝ) < p := by exact_mod_cast (pr p hp).one_lt
    positivity) cap
  rw [Finset.sum_sub_distrib]
  simp_rw [show ∀ p : ℕ, 5 / 4 / ((p : ℝ) - 1) = (5/4) * (1 / ((p : ℝ) - 1)) by intro p; ring]
  rw [← Finset.mul_sum]
  linarith

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def termCost (u j : ℕ) : ℚ :=
  let q := 2 ^ (j+1) * u - 1
  if candidates q then max 0 (weight q - 1) else 0

def primeMass (u : ℕ) : ℚ :=
  (∑ j ∈ Finset.range 7, termCost u j) + 2 / (128 * (u : ℚ) - 2)

lemma cost_nonnegative (u j : ℕ) : 0 ≤ termCost u j := by
  simp only [termCost]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma mass_nonnegative {u : ℕ} (hu : 1 ≤ u) : 0 ≤ primeMass u := by
  have h : (1 : ℚ) ≤ u := by exact_mod_cast hu
  exact add_nonneg (Finset.sum_nonneg fun j _ => cost_nonnegative u j) (div_nonneg (by norm_num) (by linarith))

lemma weight_upper {p : ℕ} (hp : 5 ≤ p) : weight p ≤ generic p := by
  by_cases h : p < 257
  · have t : ∀ i : Fin 257, 5 ≤ i.val → weight i.val ≤ generic i.val := by decide +kernel
    exact t ⟨p,h⟩ hp
  · exact (large_weight (by omega)).le

lemma fiber_mass {u : ℕ} (hu : 5 ≤ u) (Q : Finset ℕ)
    (prime : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1)
    (shape : ∀ p ∈ Q, ∃ j, p+1 = 2^(j+1)*u) :
    (∏ p ∈ Q, (weight p : ℝ)) ≤ Real.exp (primeMass u : ℚ) := by
  classical
  choose! J hJ using shape
  let A := Q.filter (fun p => J p < 7)
  let B := Q.filter (fun p => ¬ J p < 7)
  have hQ {p : ℕ} (hp : p ∈ Q) : 1 ≤ weight p := by
    have low := (uniform_weight (prime p hp).1 (prime p hp).2).1
    linarith [show (0 : ℚ) ≤ 1 / p by positivity]
  have htail : ∏ p ∈ B, weight p ≤ (128*(u : ℚ))/(128*(u : ℚ)-2) := by
    refine (Finset.prod_le_prod (fun p hp => (hQ (Finset.mem_filter.mp hp).1).trans' (by norm_num))
      (fun p hp => (uniform_weight (prime p (Finset.mem_filter.mp hp).1).1
        (prime p (Finset.mem_filter.mp hp).1).2).2)).trans ?_
    have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.fiber_bound
      (u := 128*u) (by omega) B (by
        intro p hp
        have h := Finset.mem_filter.mp hp
        have j : J p = (J p - 7) + 7 := by omega
        refine ⟨J p - 7 + 1, by omega, ?_⟩
        calc p + 1 = 2 ^ (J p + 1) * u := hJ p h.1
             _ = 2 ^ (J p - 7 + 1) * (128*u) := by
               rw [show J p + 1 = (J p - 7 + 1) + 7 by omega, pow_add]
               ring)
    simpa only [generic, Nat.cast_mul, Nat.cast_ofNat] using bound
  have head : ∑ p ∈ A, (weight p - 1) ≤ ∑ j ∈ Finset.range 7, termCost u j := by
    calc
      _ ≤ ∑ p ∈ A, termCost u (J p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hm := (Finset.mem_filter.mp hp).1
        have eq : 2 ^ (J p + 1) * u - 1 = p := by have := hJ p hm; omega
        simp only [termCost, eq, pass (prime p hm).1 (prime p hm).2, if_true]
        exact le_max_right _ _
      _ = ∑ j ∈ A.image J, termCost u j := by
        apply (Finset.sum_image ?_).symm
        intro p hp q hq eq
        have hp' := hJ p (Finset.mem_filter.mp hp).1
        have hq' := hJ q (Finset.mem_filter.mp hq).1
        rw [eq] at hp'
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun i _ _ => cost_nonnegative _ _)
  have headR : (∏ p ∈ A, (weight p : ℝ)) ≤ Real.exp ((∑ j ∈ Finset.range 7, termCost u j : ℚ) : ℝ) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show (∑ p ∈ A, ((weight p : ℝ) - 1)) ≤ _ by exact_mod_cast head))
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun p hp => by exact_mod_cast ((hQ (Finset.mem_filter.mp hp).1).trans' zero_le_one))
      (fun p _ => by linarith [Real.add_one_le_exp ((weight p : ℝ) - 1)])
  have ur : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have tailR : (∏ p ∈ B, (weight p : ℝ)) ≤ Real.exp (2 / (128*(u:ℝ)-2)) := by
    have h : (∏ p ∈ B, (weight p : ℝ)) ≤ (128*(u:ℝ))/(128*(u:ℝ)-2) := by exact_mod_cast htail
    refine h.trans ?_
    rw [show (128*(u:ℝ))/(128*(u:ℝ)-2) = 2/(128*(u:ℝ)-2) + 1 by field_simp [show 128*(u:ℝ)-2 ≠ 0 by linarith]; ring]
    exact Real.add_one_le_exp _
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun p => J p < 7), primeMass]
  push_cast
  rw [Real.exp_add]
  push_cast at headR
  exact mul_le_mul headR tailR (Finset.prod_nonneg fun p hp => by
    exact_mod_cast ((hQ (Finset.mem_filter.mp hp).1).trans' zero_le_one)) (Real.exp_pos _).le

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def envelope (r j : ℕ) : ℚ :=
  if (2^(j+1)*r+2) % 3 = 1 then (25/24) * 2 / (2:ℚ)^(j+1) else 0

lemma term_envelope {u : ℕ} (hu : 25 ≤ u) (j : ℕ) :
    termCost u j * (u : ℚ) ≤ envelope (u % 3) j := by
  let t := 2^(j+1)
  have ht : 2 ≤ t := by
    dsimp [t]
    exact (show 2^1 ≤ 2^(j+1) from Nat.pow_le_pow_right (by decide) (by omega))
  let q := t*u-1
  have hqu : q+1 = t*u := Nat.sub_add_cancel (by nlinarith)
  have hq : 5 ≤ q := by nlinarith
  have hr : q % 3 = (t*(u%3)+2)%3 := by
    have h : (q+3)%3 = (t*u+2)%3 := by rw [show q+3=t*u+2 by omega]
    simpa only [Nat.add_mod_right, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h
  have can : candidates q = true → q % 3 = 1 := by
    intro hh
    simp only [candidates, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1
  change (if candidates q then max 0 (weight q-1) else 0) * _ ≤ _
  unfold envelope
  by_cases yes : candidates q = true
  · simp only [yes, if_true]
    have br := (hr.symm.trans (can yes))
    change (2 ^ (j+1) * (u % 3) + 2) % 3 = 1 at br
    rw [if_pos br]
    have qr : (q : ℚ)+1 = (t:ℚ)*u := by exact_mod_cast hqu
    have hqr : (5:ℚ) ≤ q := by exact_mod_cast hq
    have tr : (2:ℚ) ≤ t := by exact_mod_cast ht
    have ur : (25:ℚ) ≤ u := by exact_mod_cast hu
    have htcast : (2:ℚ)^(j+1) = t := by norm_cast
    rw [htcast]
    have hw : max 0 (weight q-1) ≤ 2/((q:ℚ)-1) := by
      apply max_le (div_nonneg (by norm_num) (by linarith))
      have h := weight_upper hq
      unfold generic at h
      apply le_trans (sub_le_sub_right h 1)
      rw [div_sub_one (by linarith : (q:ℚ)-1 ≠ 0)]
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right tr (show 0 ≤ (u:ℚ)-25 by linarith),
      mul_nonneg (show 0 ≤ (t:ℚ)-2 by linarith) (show 0 ≤ (u:ℚ) by positivity)]
  · simp only [if_neg yes, zero_mul]
    split <;> positivity

lemma mass_scaled {u : ℕ} (hu : 25 ≤ u) : primeMass u ≤ (29/20) / (u : ℚ) := by
  have ur : (25 : ℚ) ≤ u := by exact_mod_cast hu
  apply (le_div_iff₀ (by positivity)).mpr
  unfold primeMass
  rw [add_mul, Finset.sum_mul]
  have digits := Finset.sum_le_sum (s := range 7) (fun i _ => term_envelope hu i)
  have cert : ∀ i : Fin 3, (∑ j ∈ range 7, envelope i.val j) ≤ 3321/2400 := by decide +kernel
  have hd := cert ⟨u%3, Nat.mod_lt _ (by decide)⟩
  have ht : 2 / (128*(u:ℚ)-2) * u ≤ 1/60 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

def charge (p : ℕ) : ℚ :=
  1 / (p:ℚ)^2 + primeMass p + 29/20 * (5/4 / ((p:ℚ)-1) - 1/(p:ℚ))

lemma charge_big {p : ℕ} (hp : 25 ≤ p) : charge p ≤ 2/(p:ℚ) := by
  have pr : (25:ℚ) ≤ p := by exact_mod_cast hp
  unfold charge
  have h0 : 0 < (p:ℚ) := by linarith
  have h1 : (0:ℚ) < p-1 := by linarith
  calc
    _ ≤ 1/(p:ℚ)^2 + (29/20)/p + 29/20*(5/4/((p:ℚ)-1)-1/p) := by linarith [mass_scaled hp]
    _ ≤ _ := by
      field_simp [h0,h1]
      nlinarith [mul_nonneg (show 0 ≤ (p:ℚ)-25 by linarith) (show 0 ≤ (p:ℚ) by positivity)]

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def inverseGap (p : ℕ) : ℚ := 1 / ((p:ℚ) - 1)

def surplus (f : ℕ → ℚ) (lo cut : ℕ) (t : ℚ) : ℚ :=
  ∑ p ∈ (Ico (lo+3) cut).filter Nat.Prime, max 0 (f p - t)

lemma budget_sum (f : ℕ → ℚ) {T : Finset ℕ} {lo cut hi : ℕ} {t : ℚ}
    (pr : ∀ p ∈ T, p.Prime ∧ lo+3 ≤ p) (ct : T.card ≤ hi)
    (nonneg : 0 ≤ t) (tail : ∀ p, cut ≤ p → f p ≤ t) :
    ∑ p ∈ T, f p ≤ (hi:ℚ)*t + surplus f lo cut t := by
  let W := (Ico (lo+3) cut).filter Nat.Prime
  let h (p : ℕ) := max 0 (f p-t)
  have restricted : ∑ p ∈ T, h p = ∑ p ∈ T.filter (· < cut), h p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have large : cut ≤ p := by
      by_contra! hlt
      exact hn (Finset.mem_filter.mpr ⟨hp,hlt⟩)
    exact max_eq_left (sub_nonpos.mpr (tail p large))
  have within : T.filter (· < cut) ⊆ W := by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(pr p mem).2,lt⟩,(pr p mem).1⟩
  calc
    _ ≤ ∑ p ∈ T, (t+h p) := sum_le_sum fun p _ => by
      have z := le_max_right (0:ℚ) (f p-t)
      dsimp [h]
      linarith
    _ = (T.card:ℚ)*t + ∑ p ∈ T.filter (· < cut), h p := by simp [sum_add_distrib, restricted, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ct) nonneg)
      (sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => le_max_left _ _))

lemma pair_budget {S : Finset ℕ} {lo hi cut r : ℕ} {a b : ℚ}
    (member : r ∈ S) (far : 257 ≤ r) (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (low : lo ≤ S.card) (high : S.card ≤ hi)
    (band : 25 ≤ cut ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ (cut:ℚ)*a ∧ 1 ≤ ((cut:ℚ)-1)*b)
    (limits : ((hi-1 : ℕ):ℚ)*a + surplus charge lo cut a + 2/257 ≤ 409/1000 ∧
      ((hi-1 : ℕ):ℚ)*b + surplus inverseGap lo cut b + 1/256 ≤ 17/40) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  obtain ⟨hcut,ha,hb,ta,tb⟩ := band
  have good : ∀ p ∈ S.erase r, p.Prime ∧ lo+3 ≤ p := fun p hp => by
    obtain ⟨h,l⟩ := pr p (mem_of_mem_erase hp)
    exact ⟨h,by omega⟩
  have cnt : (S.erase r).card ≤ hi-1 := by rw [card_erase_of_mem member]; omega
  have ga := budget_sum (cut := cut) charge good cnt ha (fun p hp => by
    have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    refine (charge_big (hcut.trans hp)).trans ((div_le_iff₀ pos).mpr ?_)
    have v : (cut:ℚ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_right v ha])
  have gb := budget_sum (cut := cut) inverseGap good cnt hb (fun p hp => by
    have vp : (cut:ℚ) ≤ p := by exact_mod_cast hp
    have vc : (25:ℚ) ≤ cut := by exact_mod_cast hcut
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_right vp hb])
  have vr : (257 : ℚ) ≤ r := by exact_mod_cast far
  have ar : charge r ≤ 2/257 := (charge_big (by omega)).trans (by gcongr)
  have br : inverseGap r ≤ 1/256 := by
    unfold inverseGap
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  rw [← add_sum_erase S charge member, ← add_sum_erase S inverseGap member]
  constructor <;> linarith [limits.1,limits.2]

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

lemma toRealLE {x y : ℚ} (h : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast h

lemma nontrivial_fibers {L S : Finset ℕ} (u : ℕ → ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q % 3 = 1)
    (form : ∀ q ∈ L, ∃ j, q+1 = 2^(j+1) * u q)
    (factors : ∀ q ∈ L, u q ≠ 0 ∧ u q ≠ 1 ∧ ∀ p, p.Prime → p ∣ u q → p ∈ S)
    (base : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (cap : (∑ p ∈ S, inverseGap p) ≤ 17/40) :
    (∏ q ∈ L, (weight q : ℝ)) ≤ Real.exp ((∑ p ∈ S,
      (primeMass p + 29/20*(5/4 / ((p:ℚ)-1)-1/(p:ℚ))) : ℚ) : ℝ) := by
  classical
  let V := (L.image u).filter (fun v => ¬ v.Prime)
  have info {v} (hv : v ∈ V) : v ≠ 0 ∧ v ≠ 1 ∧ ¬v.Prime ∧ ∀ p, p.Prime → p ∣ v → p ∈ S := by
    obtain ⟨im,co⟩ := mem_filter.mp hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp im
    exact ⟨(factors q hq).1,(factors q hq).2.1,co,(factors q hq).2.2⟩
  have large {v} (hv : v ∈ V) : 25 ≤ v := by
    obtain ⟨pos,one,comp,fac⟩ := info hv
    have p := Nat.minFac_prime one
    have low := (base _ (fac _ p (Nat.minFac_dvd v))).2
    have high := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero pos) comp
    nlinarith
  have separate : Disjoint S V := Finset.disjoint_left.mpr (fun {p} h hv => (info hv).2.2.1 (base p h).1)
  have bitmap : ∀ q ∈ L, u q ∈ S ∪ V := by
    intro q hq
    by_cases h : (u q).Prime
    · exact mem_union_left _ ((factors q hq).2.2 _ h dvd_rfl)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hq,h⟩)
  have hU {v : ℕ} (hv : v ∈ S ∪ V) : 5 ≤ v := by
    rcases mem_union.mp hv with h | h
    · exact (base _ h).2
    · exact (show 5 ≤ 25 by decide).trans (large h)
  have byfiber {v} (hv : v ∈ S ∪ V) :
      (∏ q ∈ L.filter (fun q => u q = v), (weight q : ℝ)) ≤ Real.exp (primeMass v : ℚ) := by
    apply fiber_mass (hU hv)
    · intro q hq
      exact prime _ (mem_filter.mp hq).1
    · intro q hq
      obtain ⟨j,hj⟩ := form _ (mem_filter.mp hq).1
      exact ⟨j,(mem_filter.mp hq).2 ▸ hj⟩
  rw [← prod_fiberwise_of_maps_to bitmap (fun p => (weight p : ℝ))]
  apply le_trans (prod_le_prod (fun v hv => prod_nonneg fun q hq => by
    obtain ⟨pr,hr⟩ := prime _ (mem_filter.mp hq).1
    exact_mod_cast (le_trans (show (0:ℚ) ≤ 1+1/q by positivity) (uniform_weight pr hr).1))
    (fun v hv => byfiber hv))
  rw [← Real.exp_sum, Real.exp_le_exp, sum_union separate]
  have vc := composite_reciprocals (S := S) (V := V) (fun p hp => (base _ hp).1)
    (by have hh := toRealLE cap; unfold inverseGap at hh; push_cast at hh; exact hh) (fun v hv => ⟨(info hv).2.1,(info hv).2.2⟩)
  have vm : ∑ v ∈ V, (primeMass v : ℝ) ≤ (29/20)*∑ v ∈ V, (1 / (v:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have h := toRealLE (mass_scaled (large hv))
    push_cast at h
    rw [mul_one_div]
    exact h
  push_cast
  rw [sum_add_distrib, ← mul_sum]
  linarith

lemma leaf_product {L S : Finset ℕ} (prime : ∀ q ∈ L, q.Prime ∧ q % 3 = 1)
    (leaf : ∀ q ∈ L, ∀ p, p.Prime → p ≠ 2 → p ∣ q+1 → p ∈ S)
    (base : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (cap : (∑ p ∈ S, inverseGap p) ≤ 17/40) :
    (∏ q ∈ L, (weight q : ℝ)) ≤ (1326/1000) * Real.exp ((∑ p ∈ S,
      (primeMass p + 29/20*(5/4 / ((p:ℚ)-1)-1/(p:ℚ))) : ℚ) : ℝ) := by
  classical
  choose K u odd eq using fun q : ℕ => Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  let roots := L.filter (fun q => u q = 1)
  let other := L.filter (fun q => ¬ u q = 1)
  have wpos {p : ℕ} (hp : p ∈ L) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (uniform_weight (prime p hp).1 (prime p hp).2).1
  have rm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_bound weight roots
    (fun p hp => (prime p (mem_filter.mp hp).1).1)
    (fun p hp => ⟨K p, by simpa only [(mem_filter.mp hp).2,mul_one] using eq p⟩)
    (fun p hp => ⟨wpos (mem_filter.mp hp).1,(uniform_weight (prime p (mem_filter.mp hp).1).1
      (prime p (mem_filter.mp hp).1).2).2⟩) (by decide +kernel)
  have upper : weight 3 * weight 7 * weight 31 * weight 127 * (2048/2047) ≤ 1326/1000 := by decide +kernel
  have rootR : (∏ p ∈ roots, (weight p : ℝ)) ≤ 1326/1000 := by
    have h := toRealLE (rm.trans upper)
    push_cast at h
    exact h
  have hother := nontrivial_fibers (L := other) u (fun p hp => prime p (mem_filter.mp hp).1) (by
    intro q hq
    have h := prime q (mem_filter.mp hq).1
    have qne : q ≠ 2 := by rintro rfl; omega
    have ev := Nat.odd_iff.mp (h.1.odd_of_ne_two qne)
    have ou := Nat.odd_iff.mp (odd q)
    have hk : K q ≠ 0 := by
      intro z
      have e := eq q
      rw [z,pow_zero,one_mul] at e
      omega
    exact ⟨K q - 1, by rw [show K q - 1 + 1 = K q by omega]; exact eq q⟩) (by
    intro q hq
    refine ⟨by obtain ⟨k,hk⟩ := odd q; omega,(mem_filter.mp hq).2,?_⟩
    intro p hp hd
    have ne : p ≠ 2 := fun he => (odd q).not_two_dvd_nat (he ▸ hd)
    apply leaf q (mem_filter.mp hq).1 p hp ne
    change p ∣ q.succ
    rw [eq q]
    exact dvd_mul_of_dvd_right hd _) base cap
  rw [← prod_filter_mul_prod_filter_not L (fun q => u q = 1)]
  exact mul_le_mul rootR hother (prod_nonneg fun p hp => by
    exact_mod_cast (wpos (mem_filter.mp hp).1).le) (by norm_num)

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

lemma close_pressure {n : ℕ} {S : Finset ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (num : 2 ≤ S.card) (separate : ∀ p ∈ S, S.card+3 ≤ p)
    (clean : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (caps : (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40)
    (a : 32 ≤ padicValNat 2 n) : False := by
  classical
  have nz := perfect.2.ne'
  have evenN : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  have e2 : 32 ≤ n.factorization 2 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have base {p : ℕ} (hp : p ∈ S) := (spec p).mp hp
  have exp2 {p : ℕ} (hp : p ∈ S) : 2 ≤ n.factorization p :=
    ((base hp).1.pow_dvd_iff_le_factorization nz).mp (base hp).2.2
  have support {p : ℕ} (hp : p ∈ S) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(base hp).1,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans (base hp).2.2,nz⟩
  have une : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp ne out
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    have no : ¬ 2 ≤ n.factorization p := fun h => out ((spec p).mpr
      ⟨pp,ne,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have mem {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨hm,out⟩ := mem_filter.mp hp
    exact ⟨mem_of_mem_erase hm,ne_of_mem_erase hm,out⟩
  have pprime {p} (hp : p ∈ P) := Nat.prime_of_mem_primeFactors (mem hp).1
  have residue {p} (hp : p ∈ P) := clean p (mem hp).1 (mem hp).2.1 (une p (mem hp).1 (mem hp).2.1 (mem hp).2.2)
  have ids : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
      ⟨mem_erase.mpr ⟨(base h).2.1,support h⟩,h⟩⟩
  let D := ∏ p ∈ S, p^n.factorization p
  let U := ∏ p ∈ S, (1+p^n.factorization p)
  have den : 0 < D := prod_pos (fun p hp => pow_pos (base hp).1.pos _)
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance perfect evenN une
  rw [ids] at balance
  obtain ⟨L,sub,leaf,ineq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    (N := S) (K := D) (K' := U) (P := P) (fun p hp => ⟨pprime hp,(mem hp).2.1⟩) (by
      intro p pp hd
      obtain ⟨q,hq,h⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hd
      rwa [(Nat.prime_dvd_prime_iff_eq pp (base hq).1).mp (pp.dvd_of_dvd_pow h)])
    den balance weight (fun _ hp => uniform_weight (pprime hp) (residue hp))
    (fun _ hp _ hc hd _ hn => clean_step (pprime hc) (residue hc) (pprime hp) (residue hp) hd hn)
  have wl := leaf_product (fun p hp => ⟨pprime (sub hp),residue (sub hp)⟩) leaf
    (fun p hp => ⟨(base hp).1,by have := separate p hp; omega⟩) caps.2
  have ku : (U:ℝ)/(D:ℝ) ≤ Real.exp (∑ p ∈ S, 1/(p:ℝ)^2) := by
    dsimp [U,D]
    push_cast
    rw [← prod_div_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have h : (1:ℝ) ≤ p := by exact_mod_cast (base hp).1.one_le
      have hpw := pow_le_pow_right₀ h (exp2 hp)
      have pos : 0 < (p:ℝ)^n.factorization p := by positivity
      have bound : 1 / (p:ℝ)^n.factorization p ≤ 1/(p:ℝ)^2 := by gcongr
      have ee := Real.add_one_le_exp (1/(p:ℝ)^2)
      rw [add_div, div_self pos.ne']
      linarith
  have small2 : 1 + 1/(2:ℝ)^n.factorization 2 ≤ 10001/10000 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e2
    norm_num at h
    have inv : 1/(2:ℝ)^n.factorization 2 ≤ 1/10000 := by gcongr <;> linarith
    linarith
  have posL : 0 ≤ ∏ p ∈ L, (weight p : ℝ) := prod_nonneg fun p hp => by
    exact_mod_cast ((uniform_weight (pprime (sub hp)) (residue (sub hp))).1.trans'
      (show 0 ≤ 1 + 1/(p:ℚ) by positivity))
  have rineq : (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2) * ((U:ℝ)/D) * ∏ p ∈ L, (weight p:ℝ) := by
    have ii := toRealLE ineq
    push_cast at ii
    exact ii
  have f := rineq.trans (mul_le_mul (mul_le_mul small2 ku (by positivity) (by norm_num)) wl posL (by positivity))
  have combined : (∑ p ∈ S, 1/(p:ℝ)^2) + ((∑ p ∈ S, (primeMass p +
        29/20*(5/4/((p:ℚ)-1)-1/(p:ℚ))) : ℚ):ℝ) ≤ 409/1000 := by
    have hh := toRealLE caps.1
    unfold charge at hh
    push_cast at hh ⊢
    simp only [sum_add_distrib] at hh ⊢
    linarith
  rw [show ∀ x y : ℝ, 10001/10000 * Real.exp x * (1326/1000 * Real.exp y) =
      (10001/10000*(1326/1000))*Real.exp (x+y) by intro x y; rw [Real.exp_add]; ring] at f
  have mx := Real.exp_le_exp.mpr combined
  have en := Real.exp_bound' (show (0:ℝ) ≤ 409/1000 by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at en
  linarith

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def precision : ℕ := 10000000

def upward (x y : ℕ) := (x+y-1)/y

lemma upward_bound {x y : ℕ} (hy : 0 < y) : (x:ℚ)/(y:ℚ) ≤ upward x y := by
  have h : x ≤ upward x y * y := by
    unfold upward
    have hr := Nat.mod_lt (x+y-1) hy
    have he := Nat.mod_add_div (x+y-1) y
    rw [Nat.mul_comm y] at he
    omega
  apply (div_le_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast h

def digitFee (p j : ℕ) :=
  let q := 2^(j+1)*p-1
  if candidates q then upward (2*precision) (q-1) else 0

lemma digitFee_bound {p : ℕ} (hp : 129 ≤ p) (j : ℕ) :
    (precision:ℚ) * termCost p j ≤ digitFee p j := by
  let q := 2^(j+1)*p-1
  have t : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
  have big : 257 ≤ q := by dsimp [q]; have := Nat.mul_le_mul t hp; omega
  have positive : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  change (precision:ℚ) * (if candidates q then max 0 (weight q -1) else 0) ≤
    ((if candidates q then upward (2*precision) (q-1) else 0 : ℕ):ℚ)
  by_cases h : candidates q = true
  · simp only [h, if_true, large_weight big, generic]
    have eq : ((q:ℚ)+1)/((q:ℚ)-1)-1 = 2/((q:ℚ)-1) := by
      rw [div_sub_one (by linarith)]
      congr 1 <;> ring
    rw [eq, max_eq_right (div_nonneg (by norm_num) (by linarith)), ← mul_div_assoc]
    have ce := upward_bound (x := 2*precision) (y := q-1) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at ce
    simpa only [mul_comm (precision:ℚ) 2] using ce
  · simp [h]

def fullFee (p : ℕ) := if p < 129 then ⌈(precision:ℚ)*charge p⌉₊ else
  upward precision (p^2) + upward (2*precision) (128*p-2) +
  upward (29*precision*(p+4)) (80*p*(p-1)) + ∑ j ∈ range 7, digitFee p j

lemma fullFee_bound {p : ℕ} (hp : 5 ≤ p) : (precision:ℚ)*charge p ≤ fullFee p := by
  by_cases small : p < 129
  · simpa [fullFee,small] using Nat.le_ceil ((precision:ℚ)*charge p)
  have big : 129 ≤ p := by omega
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have pos1 : (0:ℚ) < p-1 := by
    have : (5:ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have c := upward_bound (x := precision) (y := p^2) (by positivity)
  have d := upward_bound (x := 2*precision) (y := 128*p-2) (by omega)
  have e := upward_bound (x := 29*precision*(p+4)) (y := 80*p*(p-1)) (by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have digits := sum_le_sum (s := range 7) (fun j _ => digitFee_bound big j)
  rw [← mul_sum] at digits
  push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ 128*p by omega)] at c d e
  have correction : (precision:ℚ)*(29/20*(5/4/((p:ℚ)-1)-1/p)) =
      (29*precision*((p:ℚ)+4))/(80*p*((p:ℚ)-1)) := by
    field_simp [pos.ne',pos1.ne']
    <;> ring
  rw [fullFee, if_neg small]
  push_cast
  unfold charge primeMass
  rw [mul_add, correction]
  rw [mul_add, mul_add, mul_one_div, ← mul_div_assoc]
  rw [mul_comm (precision:ℚ) 2]
  linarith

def gapFee (p : ℕ) := upward precision (p-1)

lemma gapFee_bound {p : ℕ} (hp : 5 ≤ p) : (precision:ℚ)*(1/((p:ℚ)-1)) ≤ gapFee p := by
  have top := upward_bound (x := precision) (y := p-1) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at top
  change (precision:ℚ)*(1/((p:ℚ)-1)) ≤ _
  rw [mul_one_div]
  exact top

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def sieved (p : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71].all
    (fun d => p == d || p % d != 0)

lemma sieved_prime {p : ℕ} (h : p.Prime) : sieved p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases eq : p = d
  · exact Or.inl eq
  · right
    intro m
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero m) with u | u
    · subst d
      simp at hd
    · exact eq u.symm

def upperSum (fee : ℕ → ℕ) (lo cut t : ℕ) :=
  ∑ p ∈ (Ico (lo+3) cut).filter (fun n => sieved n = true), (fee p - t)

lemma upperSum_bounds (fee : ℕ → ℕ) (f : ℕ → ℚ) {lo cut t : ℕ} (low : 2 ≤ lo)
    (feeBound : ∀ p, 5 ≤ p → (precision:ℚ)*f p ≤ fee p) :
    (precision:ℚ)*surplus f lo cut ((t:ℚ)/precision) ≤ upperSum fee lo cut t := by
  have ppm : (0:ℚ) < precision := by decide
  unfold surplus upperSum
  push_cast
  rw [mul_sum]
  let W := (Ico (lo+3) cut).filter Nat.Prime
  have inc : W ⊆ (Ico (lo+3) cut).filter (fun n => sieved n = true) := by
    intro n hn
    obtain ⟨mem,prime⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,sieved_prime prime⟩
  refine le_trans (b := ∑ p ∈ W, ((fee p - t : ℕ):ℚ)) ?_
    (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  have lower := (mem_Ico.mp (mem_filter.mp hp).1).1
  have v := feeBound p (by omega)
  have sub : (fee p:ℚ) - t ≤ ((fee p - t : ℕ):ℚ) := by
    by_cases h : t ≤ fee p
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have hr : (fee p : ℚ) ≤ t := by exact_mod_cast (show fee p ≤ t by omega)
      simp; linarith
  by_cases h : f p ≤ (t:ℚ)/precision
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    positivity
  · rw [max_eq_right (by linarith),mul_sub, mul_div_cancel₀ _ ppm.ne']
    linarith

lemma int_budget {S : Finset ℕ} {lo hi cut r a b : ℕ}
    (member : r ∈ S) (far : 257 ≤ r) (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (low : lo ≤ S.card) (high : S.card ≤ hi) (l0 : 2 ≤ lo)
    (band : 25 ≤ cut ∧ 2*precision ≤ cut*a ∧ precision ≤ (cut-1)*b)
    (limits : (hi-1)*a + upperSum fullFee lo cut a + 77822 ≤ 4090000 ∧
      (hi-1)*b + upperSum gapFee lo cut b + 39063 ≤ 4250000) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  have ppm : (0:ℚ) < precision := by decide
  apply pair_budget (a := (a:ℚ)/precision) (b := (b:ℚ)/precision)
    (cut := cut) member far pr low high
  · refine ⟨band.1, by positivity, by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ ppm]
      exact_mod_cast band.2.1
    · rw [← mul_div_assoc, le_div_iff₀ ppm, one_mul]
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (show 1 ≤ cut by have := band.1; omega)]
      exact_mod_cast band.2.2
  · have ch := upperSum_bounds fullFee charge (cut := cut) (t := a) l0 (fun _ h => fullFee_bound h)
    have gp := upperSum_bounds gapFee inverseGap (cut := cut) (t := b) l0 (fun _ h => gapFee_bound h)
    have ac : ((hi-1:ℕ):ℚ)*a + upperSum fullFee lo cut a + 77822 ≤ 4090000 := by exact_mod_cast limits.1
    have bc : ((hi-1:ℕ):ℚ)*b + upperSum gapFee lo cut b + 39063 ≤ 4250000 := by exact_mod_cast limits.2
    change (10000000:ℚ) * _ ≤ _ at ch gp
    constructor <;> unfold precision at * <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band0 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 2 ≤ S.card) (u : S.card ≤ 2) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 26) (a := 3299408) (b := 2500000) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band1 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 3 ≤ S.card) (u : S.card ≤ 4) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 26) (a := 819861) (b := 833333) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band2 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 5 ≤ S.card) (u : S.card ≤ 8) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 72) (a := 279979) (b := 333333) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band3 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 9 ≤ S.card) (u : S.card ≤ 11) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 110) (a := 182619) (b := 217391) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band4 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 12 ≤ S.card) (u : S.card ≤ 15) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 187) (a := 107016) (b := 142857) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band5 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 16 ≤ S.card) (u : S.card ≤ 19) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 276) (a := 72520) (b := 104166) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band6 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 20 ≤ S.card) (u : S.card ≤ 25) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 329) (a := 60823) (b := 76923) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band7 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 26 ≤ S.card) (u : S.card ≤ 30) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 441) (a := 45366) (b := 61728) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band8 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 31 ≤ S.card) (u : S.card ≤ 43) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 601) (a := 33319) (b := 41666) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band9 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 44 ≤ S.card) (u : S.card ≤ 64) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 1056) (a := 18944) (b := 25773) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band10 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 65 ≤ S.card) (u : S.card ≤ 106) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 1884) (a := 10619) (b := 14662) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band11 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 107 ≤ S.card) (u : S.card ≤ 214) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 3977) (a := 5030) (b := 6535) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band12 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 215 ≤ S.card) (u : S.card ≤ 254) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 5244) (a := 3814) (b := 5035) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

lemma finite_budgets {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (low : 2 ≤ S.card) (high : S.card ≤ 254) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  by_cases u0 : S.card ≤ 2
  · exact band0 h hr hs (by omega) u0
  by_cases u1 : S.card ≤ 4
  · exact band1 h hr hs (by omega) u1
  by_cases u2 : S.card ≤ 8
  · exact band2 h hr hs (by omega) u2
  by_cases u3 : S.card ≤ 11
  · exact band3 h hr hs (by omega) u3
  by_cases u4 : S.card ≤ 15
  · exact band4 h hr hs (by omega) u4
  by_cases u5 : S.card ≤ 19
  · exact band5 h hr hs (by omega) u5
  by_cases u6 : S.card ≤ 25
  · exact band6 h hr hs (by omega) u6
  by_cases u7 : S.card ≤ 30
  · exact band7 h hr hs (by omega) u7
  by_cases u8 : S.card ≤ 43
  · exact band8 h hr hs (by omega) u8
  by_cases u9 : S.card ≤ 64
  · exact band9 h hr hs (by omega) u9
  by_cases u10 : S.card ≤ 106
  · exact band10 h hr hs (by omega) u10
  by_cases u11 : S.card ≤ 214
  · exact band11 h hr hs (by omega) u11
  exact band12 h hr hs (by omega) high

end OddComponentEstimate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS count separation _ _ height clean _ _ _ _ _ member _ _
  have upper := separation 257 member
  have caps := OddComponentEstimate.finite_budgets member le_rfl
    (fun p hp => ⟨((hS p).mp hp).1,separation p hp⟩) count (by omega)
  exact (OddComponentEstimate.close_pressure hn hS count separation clean caps (by omega)).elim