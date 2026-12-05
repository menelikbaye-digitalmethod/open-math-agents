import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Bounded dilation to a grid with near-extremal occupancy in every cell. -/

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private def cellValue (Q M i j u : ℕ) : ℕ := 1 + i * (Q*M) + j + u*Q

private def gridCell (A : Finset ℕ) (Q M i j : ℕ) : Finset ℕ :=
  (range M).filter (fun u => cellValue Q M i j u ∈ A)

private theorem cell_split {m a b u v : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : a + m*u = b + m*v) : u = v ∧ a = b := by
  have e := congrArg (· / m) h
  rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add] at e
  exact ⟨e, by simpa only [e, add_right_cancel_iff] using h⟩

private theorem cell_form (Q M i j u : ℕ) :
    cellValue Q M i j u = 1 + (j + Q*(u+M*i)) := by
  unfold cellValue
  ring

private theorem grid_total {A : Finset ℕ} {Q M : ℕ} (hQ : 0 < Q) (hM : 0 < M)
    (hA : A ⊆ Icc 1 (Q*Q*M)) :
    ∑ ij ∈ range Q ×ˢ range Q, (gridCell A Q M ij.1 ij.2).card = A.card := by
  classical
  rw [← card_sigma]
  apply Finset.card_bij (fun z _ => cellValue Q M z.1.1 z.1.2 z.2)
  · intro z hz
    exact ((mem_filter.mp (mem_sigma.mp hz).2).2)
  · rintro ⟨⟨i,j⟩,u⟩ hu ⟨⟨i',j'⟩,v⟩ hv eq
    obtain ⟨m1, m2⟩ := mem_sigma.mp hu
    obtain ⟨m1', m2'⟩ := mem_sigma.mp hv
    have hj := mem_range.mp (mem_product.mp m1).2
    have hj' := mem_range.mp (mem_product.mp m1').2
    have hu' := mem_range.mp (mem_filter.mp m2).1
    have hv' := mem_range.mp (mem_filter.mp m2').1
    change cellValue Q M i j u = cellValue Q M i' j' v at eq
    have eq' := Nat.add_left_cancel (by simpa only [cell_form] using eq :
      1 + (j + Q*(u+M*i)) = 1 + (j' + Q*(v+M*i')))
    obtain ⟨e1, e2⟩ := cell_split hQ hj hj' eq'
    obtain ⟨e3, e4⟩ := cell_split hM hu' hv' e1
    change j = j' at e2
    change u = v at e4
    subst i'
    subst j'
    subst v
    rfl
  · intro x hx
    obtain ⟨lo, hi⟩ := mem_Icc.mp (hA hx)
    let a := (x-1)/Q
    let j := (x-1)%Q
    let i := a/M
    let u := a%M
    have hj : j < Q := Nat.mod_lt _ hQ
    have hu : u < M := Nat.mod_lt _ hM
    have ha : a < Q*M := (Nat.div_lt_iff_lt_mul hQ).mpr (by
      rw [show Q*M*Q = Q*Q*M by ring]
      omega)
    have hi' : i < Q := (Nat.div_lt_iff_lt_mul hM).mpr ha
    have e1 : j + Q*a = x-1 := Nat.mod_add_div _ _
    have e2 : u + M*i = a := Nat.mod_add_div _ _
    have ev : cellValue Q M i j u = x := by rw [cell_form, e2, e1]; omega
    exact ⟨⟨(i,j),u⟩, mem_sigma.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi',mem_range.mpr hj⟩,
      mem_filter.mpr ⟨mem_range.mpr hu, by rwa [ev]⟩⟩, ev⟩

private theorem cell_cap {A : Finset ℕ} {Q M i j : ℕ} (hQ : 0 < Q)
    (hA : (A : Set ℕ).IsAPOfLengthFree 4) : (gridCell A Q M i j).card ≤ r 4 M := by
  let B := gridCell A Q M i j
  let T := B.image (·+1)
  have ht : T ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have h := mem_range.mp (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have ft : (T : Set ℕ).IsAPOfLengthFree 4 := by
    apply free_of_noAP (k := 4) (by decide)
    rintro ⟨a,d,hd,h⟩
    have ha : 1 ≤ a := by
      have x := h 0 (by decide)
      have ha := mem_Icc.mp (ht (by simpa using x))
      exact ha.1
    apply no_positive_step (k := 4) (by decide) hA
    refine ⟨cellValue Q M i j (a-1),d*Q,Nat.mul_pos hd hQ,fun l hl => ?_⟩
    obtain ⟨u, hu, e⟩ := mem_image.mp (h l hl)
    have e' : a-1+l*d = u := by omega
    have hu' := (mem_filter.mp hu).2
    change cellValue Q M i j u ∈ A at hu'
    rw [←e'] at hu'
    change cellValue Q M i j (a-1) + l*(d*Q) ∈ A
    convert hu' using 1
    unfold cellValue
    ring
  have hc : T.card = B.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have h := card_le_maxCard ht ft
  rw [hc] at h
  exact h

private theorem grid_balance {A : Finset ℕ} {Q M p : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hp : 0 < p)
    (hA : A ⊆ Icc 1 (Q*Q*M)) (fA : (A : Set ℕ).IsAPOfLengthFree 4)
    (total : (p*(Q*Q)-1)*r 4 M ≤ p*A.card)
    (i j : ℕ) (hi : i < Q) (hj : j < Q) :
    (p-1)*r 4 M ≤ p*(gridCell A Q M i j).card := by
  let P := range Q ×ˢ range Q
  have hmem : (i,j) ∈ P := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
  have hrest : (∑ ij ∈ P.erase (i,j), (gridCell A Q M ij.1 ij.2).card) ≤
      (Q*Q-1)*r 4 M := by
    calc
      _ ≤ ∑ _ ∈ P.erase (i,j), r 4 M := sum_le_sum (fun _ _ => cell_cap hQ fA)
      _ = _ := by simp [card_erase_of_mem hmem, P]
  have hsum : A.card ≤ (gridCell A Q M i j).card + (Q*Q-1)*r 4 M := by
    rw [← grid_total hQ hM hA, ← sum_erase_add _ _ hmem]
    simpa only [add_comm] using Nat.add_le_add_left hrest (gridCell A Q M i j).card
  have eq : p * (Q*Q-1) + (p-1) = p*(Q*Q)-1 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have h := Nat.le_mul_of_pos_right p (Nat.mul_pos hQ hQ)
    omega
  have h : (p*(Q*Q-1))*r 4 M + (p-1)*r 4 M ≤
      p*(gridCell A Q M i j).card + (p*(Q*Q-1))*r 4 M := by
    calc
      _ = (p*(Q*Q)-1)*r 4 M := by rw [← Nat.add_mul, eq]
      _ ≤ p*A.card := total
      _ ≤ _ := by simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left p hsum
  omega
open Real

theorem exists_palette_scale (q : ℕ) (c : ℝ) (hc : 1 ≤ c) (hcq : c < q) :
    ∃ j : ℕ, c ^ (j+1) < (rothNumberNat (q^j) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hq : (0:ℝ) < q := hc0.trans hcq
  have hlc := log_nonneg hc
  have hlq : 0 ≤ log (q:ℝ) := log_nonneg (hc.trans hcq.le)
  let δ := log (q:ℝ) - log c
  let C := 4 * sqrt (log (q:ℝ)) + log c
  have hδ : 0 < δ := sub_pos.mpr (log_lt_log hc0 hcq)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨j, hj⟩ := exists_nat_gt ((C/δ)^2+1)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hs : C/δ < sqrt (j:ℝ) :=
    (lt_sqrt (div_nonneg hC hδ.le)).2 (by linarith)
  have hs1 : 1 ≤ sqrt (j:ℝ) := (le_sqrt (by norm_num) hj0).2 (by nlinarith)
  have hsD := (div_lt_iff₀ hδ).1 hs
  have hm := mul_le_mul_of_nonneg_right hs1 hlc
  have growth : log c + 4 * sqrt ((j:ℝ)*log (q:ℝ)) < (j:ℝ)*δ := by
    rw [sqrt_mul hj0]
    calc
      _ ≤ sqrt (j:ℝ)*C := by dsimp [C]; nlinarith only [hm]
      _ < sqrt (j:ℝ)*(sqrt (j:ℝ)*δ) := mul_lt_mul_of_pos_left hsD (by linarith)
      _ = _ := by rw [← mul_assoc, ← pow_two, sq_sqrt hj0]
  refine ⟨j, ?_⟩
  calc
    c^(j+1) = exp (((j+1:ℕ):ℝ)*log c) := by rw [exp_nat_mul, exp_log hc0]
    _ < exp ((j:ℝ)*log (q:ℝ) - 4*sqrt ((j:ℝ)*log (q:ℝ))) := by
      apply exp_lt_exp.mpr
      push_cast
      dsimp [δ] at growth
      linarith only [growth]
    _ = ((q^j:ℕ):ℝ) * exp (-4*sqrt (log ((q^j:ℕ):ℝ))) := by
      push_cast
      rw [log_pow, sub_eq_add_neg, exp_add, exp_nat_mul, exp_log hq]
      congr 2 <;> ring
    _ ≤ _ := Behrend.roth_lower_bound

theorem exists_regular_window (q : ℕ) (c : ℝ) (hc : 1 ≤ c) (hcq : c < q) :
    ∃ J : ℕ, ∀ (f : ℕ → ℕ) (n : ℕ), 0 < f n →
      (∀ j : ℕ, rothNumberNat (q^j) * f n ≤ f (q^(j+1)*n)) →
      ∃ j ≤ J, c * (f (q^j*n) : ℝ) ≤ f (q^(j+1)*n) := by
  obtain ⟨J, hJ⟩ := exists_palette_scale q c hc hcq
  refine ⟨J, fun f n hfn hprod => ?_⟩
  by_contra! fail
  have hb (j : ℕ) (hj : j ≤ J+1) : (f (q^j*n) : ℝ) ≤ c^j * f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ c * (f (q^j*n) : ℝ) := (fail j (by omega)).le
        _ ≤ c * (c^j * f n) := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ = _ := by rw [pow_succ', mul_assoc]
  have hupper := hb (J+1) le_rfl
  have hlower : (rothNumberNat (q^J) : ℝ) * f n ≤ f (q^(J+1)*n) := by exact_mod_cast hprod J
  have hfn' : (0 : ℝ) < f n := by exact_mod_cast hfn
  exact (not_lt_of_ge (hlower.trans hupper)) (mul_lt_mul_of_pos_right hJ hfn')


-- uses note #228567
-- uses note #228576
lemma high_eq {b x y s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hS : s ≤ b) (hT : t ≤ b)
    (h : b*x+s = b*y+t) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at this
    omega
  · exact he
  · have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ] at this
    omega

/-- A repeated sum in the encoded integers forces a repeated sum in the high digits. -/
lemma high_mid {n a b c x y z : ℕ}
    (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n) (hz : z ∈ Icc 1 n)
    (h : (2*n*a+x)+(2*n*c+z)=(2*n*b+y)+(2*n*b+y)) : a+c=b+b := by
  simp only [mem_Icc] at hx hy hz
  apply high_eq (b:=2*n) (s:=x+z) (t:=y+y) (by omega) (by omega) (by omega) (by omega)
  simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- The high digits avoid three-term progressions and the low digits avoid four-term progressions. -/
lemma tensor_bound (n D : ℕ) : rothNumberNat D * r 4 n ≤ r 4 (2*D*n) := by
  classical
  obtain ⟨S,hS,hfree,hcard⟩ := extremizer (by decide : 1<4) n
  obtain ⟨H,hH,hHcard,hHfree⟩ := rothNumberNat_spec D
  let code (p : ℕ × ℕ) := 2*n*p.1+p.2
  let A := (H ×ˢ S).image code
  have decode {x : ℕ} (hx : x ∈ A) : ∃ a ∈ H, ∃ u ∈ S, 2*n*a+u=x := by
    obtain ⟨⟨a,u⟩,hp,he⟩ := mem_image.mp hx
    exact ⟨a,(mem_product.mp hp).1,u,(mem_product.mp hp).2,he⟩
  have hsize : A.card = H.card*S.card := by
    rw [show A.card = (H ×ˢ S).card from card_image_of_injOn (by
      rintro ⟨a,u⟩ hp ⟨b,v⟩ hq he
      have hu := mem_Icc.mp (hS (mem_product.mp hp).2)
      have hv := mem_Icc.mp (hS (mem_product.mp hq).2)
      change 2*n*a+u=2*n*b+v at he
      have H := high_eq (b:=2*n) hu.1 hv.1 (by omega : u≤2*n) (by omega : v≤2*n) he
      subst b
      exact Prod.ext rfl (Nat.add_left_cancel he)), card_product]
  have hinside : A ⊆ Icc 1 (2*D*n) := by
    intro x hx
    obtain ⟨a,ha,u,hu,rfl⟩ := decode hx
    have hblock := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt (mem_range.mp (hH ha)))
    rw [Nat.mul_succ] at hblock
    have low := mem_Icc.mp (hS hu)
    apply mem_Icc.mpr
    constructor
    · omega
    · calc
        2*n*a+u ≤ 2*n*D := by omega
        _ = 2*D*n := by ring
  have hAP : (A : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
    apply free_of_noAP (by decide)
    rintro ⟨a,d,hd,hterms⟩
    obtain ⟨v0,h0,u0,k0,e0⟩ := decode (hterms 0 (by decide))
    obtain ⟨v1,h1,u1,k1,e1⟩ := decode (hterms 1 (by decide))
    obtain ⟨v2,h2,u2,k2,e2⟩ := decode (hterms 2 (by decide))
    obtain ⟨v3,h3,u3,k3,e3⟩ := decode (hterms 3 (by decide))
    have s1 := high_mid (hS k0) (hS k1) (hS k2)
      (show (2*n*v0+u0)+(2*n*v2+u2)=(2*n*v1+u1)+(2*n*v1+u1) by omega)
    have s2 := high_mid (hS k1) (hS k2) (hS k3)
      (show (2*n*v1+u1)+(2*n*v3+u3)=(2*n*v2+u2)+(2*n*v2+u2) by omega)
    have eq0 := threeAPFree_iff_eq_right.mp hHfree h0 h1 h2 s1
    have eq1 := threeAPFree_iff_eq_right.mp hHfree h1 h2 h3 s2
    have eq2 : v1=v0 := by omega
    subst v2; subst v3; subst v1
    apply no_positive_step (by decide : 1<4) hfree ⟨u0,d,hd,?_⟩
    intro i hi
    interval_cases i
    · simpa using k0
    · change u0 + 1*d ∈ S
      rw [show u0 + 1*d = u1 by omega]
      exact k1
    · change u0 + 2*d ∈ S
      rw [show u0 + 2*d = u2 by omega]
      exact k2
    · change u0 + 3*d ∈ S
      rw [show u0 + 3*d = u3 by omega]
      exact k3
  rw [←hHcard, ←hcard, ←hsize]
  exact card_le_maxCard hinside hAP

private theorem extremal_mul (k m n : ℕ) (hk : 1 < k) :
    r k (m*n) ≤ m*r k n := by
  induction m with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S,hS,_,hcard⟩ := extremizer hk 0
    have he : S = ∅ := by simpa using hS
    rw [← hcard, he, card_empty]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le k _ _).trans (Nat.add_le_add_right ih _)

private theorem extremal_positive {n : ℕ} (hn : 0 < n) : 0 < r 4 n := by
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply free_of_noAP (k := 4) (by decide)
    rintro ⟨a,d,hd,h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp at h0 h1
    omega
  exact lt_of_lt_of_le (by simp : 0 < ({1} : Finset ℕ).card)
    (card_le_maxCard (by simpa using (show 1 ≤ n by omega)) hfree)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H1 := by
  intro Q p hQ hp
  let q := Q*Q
  let c : ℝ := q - 1/(p:ℝ)
  have hq : 2 ≤ q := by dsimp [q]; nlinarith
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpN : 0 < p := by omega
  have hpR : (0:ℝ) < p := by exact_mod_cast hpN
  have hpinv : (1:ℝ)/(p:ℝ) ≤ 1 := (div_le_one hpR).2 (by exact_mod_cast (show 1 ≤ p by omega))
  have hco : 1 ≤ c := by dsimp [c]; linarith
  have hclt : c < q := sub_lt_self _ (by positivity)
  have hqpos : 0 < q := by omega
  obtain ⟨J,hJ⟩ := exists_regular_window q c hco hclt
  refine ⟨q^(J+1), by positivity, ?_⟩
  intro n hn
  have prod (j : ℕ) : rothNumberNat (q^j)*r 4 n ≤ r 4 (q^(j+1)*n) := by
    apply (tensor_bound n (q^j)).trans (maxCard_monotone 4 ?_)
    rw [pow_succ']
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right (q^j) hq)
  obtain ⟨j,hj,flat⟩ := hJ (r 4) n (extremal_positive hn) prod
  let M := q^j*n
  have hM : 0 < M := by dsimp [M]; positivity
  have hscale : Q*Q*M = q^(j+1)*n := by simp [M, q, pow_succ', mul_assoc]
  obtain ⟨A,hA,fA,cA⟩ := extremizer (by decide : 1 < 4) (Q*Q*M)
  have hdilate : Q*Q*M ≤ q^(J+1)*n := by
    rw [hscale]
    exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega) (Nat.succ_le_succ hj))
  have hr3 : r 3 (Q*Q*M)*n ≤ (Q*Q*M)*r 3 n := by
    rw [hscale]
    exact (Nat.mul_le_mul_right n (extremal_mul 3 (q^(j+1)) n (by decide))).trans_eq (by ac_rfl)
  have hr4 : r 4 n ≤ A.card := by
    rw [cA,hscale]
    apply maxCard_monotone 4
    simpa using Nat.mul_le_mul_right n (one_le_pow₀ (by omega : 1 ≤ q) (n := j+1))
  have flatA : c*(r 4 M : ℝ) ≤ A.card := by
    rw [cA,hscale]
    exact flat
  have cancel : (p:ℝ)*c = (p:ℝ)*q-1 := by
    dsimp [c]
    field_simp
  have hpq : 1 ≤ p*q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have htotal : (p*q-1)*r 4 M ≤ p*A.card := by
    have hreal : ((p:ℝ)*q-1)*(r 4 M : ℝ) ≤ (p:ℝ)*A.card := by
      rw [← cancel, mul_assoc]
      exact mul_le_mul_of_nonneg_left flatA hpR.le
    have hcast : (((p*q-1)*r 4 M : ℕ):ℝ) ≤ ((p*A.card : ℕ):ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hpq, Nat.cast_one] using hreal
    exact_mod_cast hcast
  refine ⟨M,A,hM,hdilate,hr3,hr4,cA,hA,fA,?_⟩
  intro i hi j' hj' T hT fT
  exact (Nat.mul_le_mul_left (p-1) (card_le_maxCard hT fT)).trans
    (grid_balance (by omega) hM hpN hA fA htotal i j' hi hj')
