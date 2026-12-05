import OMAStatements.S_oeis_a368558

-- Problem: oeis-a368558
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a368558.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A368558

open OMA.S_oeis_a368558

theorem interior_exists {p : ℕ} (hp : p.Prime) (h : 2 < a p) :
    ∃ i : ℕ, 0 < i ∧ i < p ∧ (i : ℝ) / p ∈ cantorSet := by
  by_contra! hn
  have hs : {i : ℕ | i ≤ p ∧ (i : ℝ) / p ∈ cantorSet} ⊆ ({0, p} : Set ℕ) := by
    intro i hi
    by_contra hm
    have h0 : i ≠ 0 := fun e => hm (by simp [e])
    have h1 : i ≠ p := fun e => hm (by simp [e])
    exact hn i (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hi.1 h1) hi.2
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_pair (Ne.symm hp.ne_zero)] at hc
  exact (not_lt_of_ge hc) h

theorem cast_ne {p i : ℕ} (hi : 0 < i) (hip : i < p) : (i : ZMod p) ≠ 0 := by
  intro he
  exact (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp he)).not_gt hip

theorem three_ne {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  change ((3 : ℕ) : ZMod p) ≠ 0
  intro he
  have h := (ZMod.natCast_eq_zero_iff 3 p).mp he
  exact hne (((Nat.dvd_prime Nat.prime_three).1 h).resolve_left hp.ne_one)

def residue (p i t : ℕ) : ℕ := 3^t * i % p

theorem residue_cast (p i t : ℕ) :
    ((residue p i t : ℕ) : ZMod p) = (3 : ZMod p)^t * i := by
  simp [residue, ZMod.natCast_mod]

theorem residue_pos {p i : ℕ} (hp : p.Prime) (hn : p ≠ 3) (h0 : 0 < i) (hi : i < p)
    (t : ℕ) : 0 < residue p i t := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Nat.pos_of_ne_zero
  intro h
  have hz := residue_cast p i t
  rw [h, Nat.cast_zero] at hz
  exact (mul_ne_zero (pow_ne_zero _ (three_ne hp hn)) (cast_ne h0 hi)) hz.symm

theorem residue_lt {p : ℕ} (hp : p.Prime) (i t : ℕ) : residue p i t < p :=
  Nat.mod_lt _ hp.pos

theorem residue_succ (p i t : ℕ) : residue p i (t+1) = 3 * residue p i t % p := by
  simp [residue, Nat.mul_mod_mod, pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem cantor_mod {p v : ℕ} (hp : p.Prime) (hn : p ≠ 3) (hv : 0 < v) (hlt : v < p)
    (hc : (v : ℝ) / p ∈ cantorSet) : ((3*v % p : ℕ) : ℝ) / p ∈ cantorSet := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hreal : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd : ¬ p ∣ 3*v := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact mul_ne_zero (three_ne hp hn) (cast_ne hv hlt)
  rw [cantorSet_eq_union_halves] at hc
  rcases hc with ⟨y,hy,he⟩ | ⟨y,hy,he⟩
  · have hy1 := (cantorSet_subset_unitInterval hy).2
    have he' : y * p = 3 * v := by field_simp at he; linarith
    have hl : 3*v ≤ p := by
      exact_mod_cast (show 3*(v : ℝ) ≤ p by nlinarith [mul_le_mul_of_nonneg_right hy1 hreal.le])
    have hne : 3*v ≠ p := fun e => hd (e ▸ dvd_refl _)
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hl hne)]
    convert hy using 1
    push_cast
    apply (div_eq_iff hreal.ne').2
    linarith
  · have hy0 := (cantorSet_subset_unitInterval hy).1
    have he' : (2+y)*p = 3*v := by field_simp at he; linarith
    have hl : 2*p ≤ 3*v := by
      exact_mod_cast (show 2*(p : ℝ) ≤ 3*v by nlinarith [mul_nonneg hy0 hreal.le])
    have hr : 3*v - 2*p < p := by omega
    have hm : 3*v % p = 3*v - 2*p := by
      conv_lhs => rw [show 3*v = (3*v - 2*p) + p*2 by omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hm]
    convert hy using 1
    rw [Nat.cast_sub hl]
    push_cast
    apply (div_eq_iff hreal.ne').2
    linarith

theorem orbit_mem {p i : ℕ} (hp : p.Prime) (hn : p ≠ 3) (h0 : 0 < i) (hi : i < p)
    (hc : (i : ℝ) / p ∈ cantorSet) (t : ℕ) : (residue p i t : ℝ) / p ∈ cantorSet := by
  induction t with
  | zero => simpa [residue, Nat.mod_eq_of_lt hi] using hc
  | succ t ih =>
    rw [residue_succ]
    exact cantor_mod hp hn (residue_pos hp hn h0 hi t) (residue_lt hp i t) ih

theorem orbit_distinct {p i s t : ℕ} (hp : p.Prime) (h0 : 0 < i) (hi : i < p)
    (hs : s < orderOf (3 : ZMod p)) (ht : t < orderOf (3 : ZMod p))
    (he : residue p i s = residue p i t) : s = t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := congrArg (fun a : ℕ => (a : ZMod p)) he
  change ((residue p i s : ℕ) : ZMod p) = ((residue p i t : ℕ) : ZMod p) at h
  rw [residue_cast, residue_cast] at h
  exact pow_injOn_Iio_orderOf hs ht (mul_right_cancel₀ (cast_ne h0 hi) h)

theorem factors_bound (j : ℕ) (hj : 0 < j) : (3^j-1 : ℕ).primeFactors.card ≤ 2*j := by
  let n : ℕ := 3^j-1
  have hn : 0 < n := by
    have : 1 < (3 : ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
    dsimp [n]
    omega
  have hprod : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2^n.primeFactors.card ≤ (2 : ℕ)^(2*j) := calc
    _ ≤ n := hprod.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    _ ≤ 3^j := Nat.sub_le _ _
    _ ≤ (2^2)^j := Nat.pow_le_pow_left (by decide) j
    _ = _ := (pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hpow

def small (r : ℕ) : Finset ℕ :=
  (Finset.range r).biUnion fun j => (3^(j+1)-1 : ℕ).primeFactors

theorem small_card (r : ℕ) : (small r).card ≤ 2*r^2 := by
  have h := Finset.card_biUnion_le_card_mul (Finset.range r)
    (fun j => (3^(j+1)-1 : ℕ).primeFactors) (2*r) (by
      intro j hj
      have := Finset.mem_range.mp hj
      exact (factors_bound (j+1) (by omega)).trans (by omega))
  simpa [small, pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem small_mem {p r : ℕ} (hp : p.Prime) (hn : p ≠ 3)
    (h : orderOf (3 : ZMod p) ≤ r) : p ∈ small r := by
  let _ : Fact p.Prime := ⟨hp⟩
  let j := orderOf (3 : ZMod p)
  have hj : 0 < j := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr (three_ne hp hn)).isOfFinOrder
  have hjr : j ≤ r := h
  have hone : 1 ≤ (3 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hn1 : 1 < (3 : ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  apply Finset.mem_biUnion.mpr
  refine ⟨j-1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [show j-1+1=j by omega]
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, by omega⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hone, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact sub_eq_zero.mpr (pow_orderOf_eq_one _)


def cells : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => cells n ∪ (cells n).image (fun c => 2*3^n+c)

theorem cells_card (d : ℕ) : (cells d).card ≤ 2^d := by
  induction d with
  | zero => simp [cells]
  | succ n ih =>
    calc
      _ ≤ (cells n).card + ((cells n).image (fun c => 2*3^n+c)).card := Finset.card_union_le _ _
      _ ≤ (cells n).card + (cells n).card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ _ := by rw [pow_succ]; omega

def inside (d : ℕ) (x : ℝ) (c : ℕ) : Prop :=
  (c : ℝ) ≤ 3^d*x ∧ 3^d*x ≤ c+1

theorem covers {d : ℕ} {x : ℝ} (hx : x ∈ preCantorSet d) :
    ∃ c ∈ cells d, inside d x c := by
  induction d generalizing x with
  | zero =>
    refine ⟨0, by simp [cells], ?_⟩
    simpa [inside] using hx
  | succ n ih =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨c,hc,hl,hr⟩ := ih hy
      refine ⟨c, Finset.mem_union_left _ hc, ?_⟩
      dsimp [inside]
      rw [pow_succ]
      constructor <;> linarith
    · obtain ⟨c,hc,hl,hr⟩ := ih hy
      refine ⟨2*3^n+c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), ?_⟩
      dsimp [inside]
      push_cast
      rw [pow_succ]
      constructor <;> linarith

noncomputable def cell (d : ℕ) (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ c ∈ cells d, inside d x c then h.choose else 0

theorem cell_spec {x : ℝ} (h : x ∈ cantorSet) (d : ℕ) :
    cell d x ∈ cells d ∧ inside d x (cell d x) := by
  classical
  have he := covers (Set.mem_iInter.mp h d)
  simpa [cell, dif_pos he] using he.choose_spec

theorem cell_fraction {p i d c : ℕ} (hp : 0 < p) (hx : inside d ((i : ℝ)/p) c) :
    c*p ≤ 3^d*i ∧ 3^d*i ≤ (c+1)*p := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  rcases hx with ⟨hl,hr⟩
  rw [← mul_div_assoc] at hl hr
  constructor
  · exact_mod_cast (le_div_iff₀ hpos).mp hl
  · exact_mod_cast (div_le_iff₀ hpos).mp hr

theorem cell_cross_le {B i j p q c : ℕ} (hsize : p*q < B)
    (hu : B*i ≤ (c+1)*p) (hl : c*q ≤ B*j) : i*q ≤ j*p := by
  by_contra! h
  have hlo := Nat.mul_le_mul_left B (show j*p+1 ≤ i*q by omega)
  have hup : B*(i*q) ≤ B*(j*p)+p*q := calc
    B*(i*q) = (B*i)*q := by ring
    _ ≤ ((c+1)*p)*q := Nat.mul_le_mul_right _ hu
    _ = (c*q)*p+p*q := by ring
    _ ≤ (B*j)*p+p*q := Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
    _ = _ := by ring
  rw [Nat.mul_add, Nat.mul_one] at hlo
  omega

theorem same_fraction {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (h0 : 0 < i) (hlt : i < p)
    (he : i*q = j*p) : p = q ∧ i = j := by
  have hd : p ∣ i*q := he ▸ dvd_mul_left _ _
  have hq' : p ∣ q := (hp.dvd_mul.mp hd).resolve_left (fun h => (Nat.le_of_dvd h0 h).not_gt hlt)
  obtain rfl := ((Nat.dvd_prime hq).mp hq').resolve_left hp.ne_one
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos he⟩

open OMA.S_oeis_a368558

noncomputable def exceptional (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun p => p.Prime ∧ 2 < a p

theorem mem_exceptional {X p : ℕ} : p ∈ exceptional X ↔ p ≤ X ∧ p.Prime ∧ 2 < a p := by
  classical
  simp [exceptional]

theorem exceptional_ncard (N : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ 2 < a p}.ncard = (exceptional N).card := by
  have h : {p : ℕ | p ≤ N ∧ p.Prime ∧ 2 < a p} = ↑(exceptional N) :=
    Set.ext fun _ => mem_exceptional.symm
  rw [h, Set.ncard_coe_finset]

noncomputable def large (X r : ℕ) : Finset ℕ :=
  (exceptional X).filter fun p => p ≠ 3 ∧ p ∉ small r

theorem split_count (X r : ℕ) :
    (exceptional X).card ≤ 1+2*r^2+(large X r).card := by
  classical
  have h : exceptional X ⊆ insert 3 (small r ∪ large X r) := by
    intro p hp
    by_cases he : p=3
    · simp [he]
    by_cases hs : p ∈ small r
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,he,hs⟩))
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_insert_le 3 (small r ∪ large X r)
  have h3 := Finset.card_union_le (small r) (large X r)
  have h4 := small_card r
  omega

noncomputable def seed (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 0 < i ∧ i < p ∧ (i : ℝ)/p ∈ cantorSet then h.choose else 0

theorem seed_spec {p : ℕ} (hp : p.Prime) (he : 2 < a p) :
    0 < seed p ∧ seed p < p ∧ ((seed p : ℕ) : ℝ)/p ∈ cantorSet := by
  have hex := interior_exists hp he
  simpa [seed, dif_pos hex] using hex.choose_spec

theorem large_count (k : ℕ) : (large (27^k) (3^k)).card * 3^k ≤ 2*64^k := by
  classical
  let X := 27^k
  let r := 3^k
  let d := 6*k+1
  let S := (large X r) ×ˢ (Finset.range r)
  let num (z : ℕ × ℕ) := residue z.1 (seed z.1) z.2
  let x (z : ℕ × ℕ) : ℝ := (num z : ℝ)/z.1
  have data {z : ℕ × ℕ} (hz : z ∈ S) :
      z.1 ≤ X ∧ z.1.Prime ∧ 0 < num z ∧ num z < z.1 ∧ x z ∈ cantorSet ∧
        z.2 < orderOf (3 : ZMod z.1) ∧ 0 < seed z.1 ∧ seed z.1 < z.1 := by
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hz
    obtain ⟨he,h3,hs⟩ := Finset.mem_filter.mp ha
    obtain ⟨hle,hp,hex⟩ := mem_exceptional.mp he
    obtain ⟨h0,hi,hc⟩ := seed_spec hp hex
    have hord : r < orderOf (3 : ZMod z.1) := lt_of_not_ge (fun h => hs (small_mem hp h3 h))
    exact ⟨hle, hp, residue_pos hp h3 h0 hi _, residue_lt hp _ _,
      orbit_mem hp h3 h0 hi hc _, (Finset.mem_range.mp ht).trans hord, h0, hi⟩
  have hd : X*X < 3^d := by
    have e : (3 : ℕ)^d = 3*(X*X) := by
      dsimp [d,X]
      rw [pow_succ, pow_mul, ← mul_pow]
      norm_num
      ring
    rw [e]
    have hpos : 0 < X*X := by dsimp [X]; positivity
    omega
  have hc : S.card ≤ (cells d).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => cell d (x z))
    · intro z hz
      exact (cell_spec (data hz).2.2.2.2.1 d).1
    · intro z hz w hw hcell
      obtain ⟨hzX,hpz,hz0,hzi,hcz,hzt,hzs0,hzsi⟩ := data hz
      obtain ⟨hwX,hpw,hw0,hwi,hcw,hwt,_,_⟩ := data hw
      obtain ⟨hzl,hzu⟩ := cell_fraction hpz.pos (cell_spec hcz d).2
      obtain ⟨hwl,hwu⟩ := cell_fraction hpw.pos (cell_spec hcw d).2
      change cell d (x z) = cell d (x w) at hcell
      rw [hcell] at hzl hzu
      have hg := (Nat.mul_le_mul hzX hwX).trans_lt hd
      have hg' := (Nat.mul_le_mul hwX hzX).trans_lt hd
      have hcross := le_antisymm (cell_cross_le hg hzu hwl) (cell_cross_le hg' hwu hzl)
      obtain ⟨hpq,hn⟩ := same_fraction hpz hpw hz0 hzi hcross
      obtain ⟨p,t⟩ := z
      obtain ⟨q,s⟩ := w
      change p = q at hpq
      subst q
      exact Prod.ext rfl (orbit_distinct hpz hzs0 hzsi hzt hwt hn)
  have hcard : (cells d).card ≤ 2*64^k := by
    calc
      _ ≤ 2^d := cells_card d
      _ = _ := by dsimp [d]; rw [pow_succ, pow_mul]; norm_num; ring
  simpa [S,X,r] using hc.trans hcard

theorem exceptional_bound (k : ℕ) :
    (exceptional (27^k)).card * 3^k ≤ 3^k*(1+2*(3^k)^2)+2*64^k := by
  have hs := Nat.mul_le_mul_right (3^k) (split_count (27^k) (3^k))
  rw [Nat.add_mul, Nat.mul_comm (1+_)] at hs
  exact hs.trans (Nat.add_le_add_left (large_count k) _)


open Filter
open scoped Topology

private theorem linear_le_block (k : ℕ) : 2 * (1 + 5 * (k + 1)) ≤ 27 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem primeCounting_block (k : ℕ) (hk : 1 ≤ k) :
    (27 : ℝ) ^ k ≤ 10 * (k : ℝ) * (Nat.primeCounting (27 ^ k) : ℝ) := by
  have hx : 1 < (27 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 27 ≤ 5 * Real.log 2 := by
    calc Real.log 27 ≤ Real.log ((2 : ℝ) ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
         _ = _ := by rw [Real.log_pow]; norm_num
  have hlogx : Real.log ((27 : ℝ) ^ k) ≤ (5 * (k : ℝ)) * Real.log 2 := by
    rw [Real.log_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]
  have hadd : Real.log ((27 : ℝ) ^ k + 1) ≤ Real.log 2 + Real.log ((27 : ℝ) ^ k) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have hlin : 2 * (1 + 5 * k) ≤ 27 ^ k := by
    cases k with
    | zero => omega
    | succ j => exact linear_le_block j
  have hlin' : 2 * (1 + 5 * (k : ℝ)) ≤ (27 : ℝ) ^ k := by exact_mod_cast hlin
  have hhalf : 2 * Real.log ((27 : ℝ)^k + 1) ≤ (27 : ℝ)^k * Real.log 2 := by
    nlinarith only [hadd, hlogx, mul_le_mul_of_nonneg_right hlin' htwo.le]
  have hc := Chebyshev.pi_ge (27 ^ k)
  push_cast at hc
  have hc' := (div_le_iff₀ (Real.log_pos hx)).mp hc
  have hπ : 0 ≤ (Nat.primeCounting (27 ^ k) : ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ htwo).mp
  nlinarith only [hc', hhalf, mul_le_mul_of_nonneg_left hlogx hπ]

private theorem count_block (E : ℕ → ℕ) (k : ℕ)
    (h : E (27 ^ k) * 3 ^ k ≤ 3 ^ k * (1 + 2 * (3 ^ k)^2) + 2 * 64 ^ k) :
    E (27 ^ k) ≤ 5 * 22 ^ k := by
  have h1 : 1 ≤ 22 ^ k := Nat.succ_le_of_lt (by positivity)
  have h9 : (3 ^ k : ℕ) ^ 2 ≤ 22 ^ k := by
    calc (3 ^ k : ℕ) ^ 2 = ((3 : ℕ)^2)^k := by simp only [← pow_mul, Nat.mul_comm k 2]
         _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _
  have h64 : (64 : ℕ) ^ k ≤ 3 ^ k * 22 ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 ^ k by positivity)
  nlinarith only [h, h64, Nat.mul_le_mul_left (3^k) h9, Nat.mul_le_mul_left (3^k) h1]

theorem density_of_counts (E : ℕ → ℕ) (hmono : Monotone E)
    (hcount : ∀ k : ℕ, E (27 ^ k) * 3 ^ k ≤ 3 ^ k * (1 + 2 * (3 ^ k)^2) + 2 * 64 ^ k) :
    Tendsto (fun n : ℕ => (E n : ℝ) / (Nat.primeCounting n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (Nat.log 27) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨27^k, fun n hn => ?_⟩
    exact Nat.le_log_of_pow_le (by decide) hn
  have hlim : Tendsto (fun k : ℕ => 1100 * ((k : ℝ) * ((22 : ℝ)/27)^k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (r := (22 : ℝ)/27)
      (by norm_num) (by norm_num)).const_mul 1100
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ (hlim.comp ht)
  filter_upwards [eventually_ge_atTop (27 : ℕ)] with n hn
  let k := Nat.log 27 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hlo : 27^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n ≤ 27^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 27) n).le
  have hE := (hmono hhi).trans (count_block E (k+1) (hcount (k+1)))
  have hE' : (E n : ℝ) ≤ 110 * (22 : ℝ)^k := by
    rw [pow_succ] at hE
    exact_mod_cast (by nlinarith only [hE] : E n ≤ 110 * 22 ^ k)
  have hπ : (27 : ℝ)^k ≤ 10 * (k : ℝ) * (Nat.primeCounting n : ℝ) := by
    refine (primeCounting_block k hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast Nat.monotone_primeCounting hlo
  have hp : 0 < (Nat.primeCounting n : ℝ) := by
    have : Nat.primeCounting n ≠ 0 := fun hz => by have := Nat.primeCounting_eq_zero_iff.mp hz; omega
    positivity
  change (E n : ℝ) / (Nat.primeCounting n : ℝ) ≤ 1100 * ((k : ℝ) * ((22 : ℝ)/27)^k)
  apply (div_le_iff₀ hp).mpr
  refine hE'.trans ?_
  rw [div_pow]
  field_simp
  nlinarith only [hπ]

end A368558

theorem OMA.solution : type_of% @OMA.S_oeis_a368558.main := by
  simp_rw [A368558.exceptional_ncard]
  refine A368558.density_of_counts (fun n => (A368558.exceptional n).card) ?_ A368558.exceptional_bound
  intro m n hmn
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpm,hprime,ha⟩ := A368558.mem_exceptional.mp hp
  exact A368558.mem_exceptional.mpr ⟨hpm.trans hmn,hprime,ha⟩
