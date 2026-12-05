import OMAStatements.S_oeis_a071561

-- Problem: oeis-a071561
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a071561.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Finset
open scoped BigOperators

namespace A071561

noncomputable def avg {X : Type*} (s : Finset X) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x ∈ s, f x) / s.card
  map_add' f g := by simp [Finset.sum_add_distrib, add_div]
  map_smul' c f := by simp [← Finset.mul_sum, mul_div_assoc]

lemma avg_one {X : Type*} (s : Finset X) (hs : s.Nonempty) : avg s 1 = 1 := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [avg, h]

def hit (p x : ℕ) : ℝ := if p ∣ x then 1 else 0

lemma avg_hit {L d : ℕ} (hL : 0 < L) (hd : 0 < d) (hdL : d ∣ L) :
    avg (Ioc 0 L) (hit d) = 1 / (d : ℝ) := by
  have hn : (L : ℝ) ≠ 0 := by positivity
  have hn' : (d : ℝ) ≠ 0 := by positivity
  have hs : (∑ x ∈ Ioc 0 L, hit d x) = (((Ioc 0 L).filter (fun x => d ∣ x)).card : ℝ) := by
    simp [hit, Finset.sum_boole]
  change (∑ x ∈ Ioc 0 L, hit d x) / _ = _
  rw [hs, Nat.Ioc_filter_dvd_card_eq_div, Nat.cast_div hdL (by omega)]
  simp [Nat.card_Ioc]
  field_simp

lemma one_joint {p q : Nat.Primes} (hpq : p ≠ q) {L : ℕ} (hL : 0 < L)
    (hp : (p : ℕ) ∣ L) (hq : (q : ℕ) ∣ L) :
    avg (Ioc 0 L) (hit p * hit q) = (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
  have cop := (Nat.coprime_primes p.property q.property).mpr (fun h => hpq (Subtype.ext h))
  have hid : hit p * hit q = hit ((p : ℕ) * q) := by
    funext x
    have iff_d : (p : ℕ) * q ∣ x ↔ (p : ℕ) ∣ x ∧ (q : ℕ) ∣ x :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Pi.mul_apply, hit, iff_d]
    split_ifs <;> simp_all
  rw [hid, avg_hit hL (Nat.mul_pos p.property.pos q.property.pos) (cop.mul_dvd_of_dvd_of_dvd hp hq)]
  push_cast
  ring

lemma independent_complement {X : Type*} (E : (X → ℝ) →ₗ[ℝ] ℝ) (he : E 1 = 1)
    (f g : X → ℝ) :
    E ((1 - f) * (1 - g)) = E (1 - f) * E (1 - g) ↔ E (f*g) = E f * E g := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, map_sub, he]
  constructor <;> intro h <;> linarith

def rect {X : Type*} (f g : X → ℝ) (z : X × X) : ℝ := f z.1 * g z.2

lemma rect_avg {X : Type*} (s : Finset X) (f g : X → ℝ) :
    avg (s ×ˢ s) (rect f g) = avg s f * avg s g := by
  simp [avg, rect, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
    div_mul_div_comm]

def prodHit (p : ℕ) (z : ℕ × ℕ) : ℝ := hit p (z.1*z.2)

lemma miss_product (p : Nat.Primes) : 1 - prodHit p = rect (1 - hit p) (1 - hit p) := by
  funext z
  simp only [Pi.sub_apply, Pi.one_apply, prodHit, hit, rect, p.property.dvd_mul]
  split_ifs <;> simp_all

noncomputable def rate (p : Nat.Primes) : ℝ := 1 / (p : ℝ)
noncomputable def pairRate (p : Nat.Primes) : ℝ := 1 - (1 - rate p)^2

lemma pair_mean {L : ℕ} (hL : 0 < L) (p : Nat.Primes) (hp : (p : ℕ) ∣ L) :
    avg (Ioc 0 L ×ˢ Ioc 0 L) (prodHit p) = pairRate p := by
  have hs : (Ioc 0 L).Nonempty := ⟨L, by simp [hL]⟩
  have h := congrArg (avg (Ioc 0 L ×ˢ Ioc 0 L)) (miss_product p)
  rw [map_sub, avg_one _ (hs.product hs), rect_avg, map_sub, avg_one _ hs, avg_hit hL p.property.pos hp] at h
  unfold pairRate rate
  linarith

lemma pair_joint {L : ℕ} (hL : 0 < L) {p q : Nat.Primes} (hne : p ≠ q)
    (hp : (p : ℕ) ∣ L) (hq : (q : ℕ) ∣ L) :
    avg (Ioc 0 L ×ˢ Ioc 0 L) (prodHit p * prodHit q) = pairRate p * pairRate q := by
  let s := Ioc 0 L
  have hs : s.Nonempty := ⟨L, by simp [s, hL]⟩
  have h₁ : avg s ((1 - hit p) * (1 - hit q)) = avg s (1 - hit p) * avg s (1 - hit q) := by
    apply (independent_complement _ (avg_one s hs) _ _).2
    simpa only [s, avg_hit hL p.property.pos hp, avg_hit hL q.property.pos hq] using one_joint hne hL hp hq
  rw [← pair_mean hL p hp, ← pair_mean hL q hq]
  apply (independent_complement _ (avg_one _ (hs.product hs)) _ _).1
  rw [miss_product, miss_product]
  have hh (f g : ℕ → ℝ) : rect f f * rect g g = rect (f*g) (f*g) := by
    funext z
    simp [rect]
    ring
  rw [hh, rect_avg, rect_avg, rect_avg, h₁]
  ring

lemma finite_sieve : ∃ S : Finset Nat.Primes, 1024 ≤ ∑ p ∈ S, rate p := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  exact summable_of_sum_le (fun p => by positivity) (fun S => (h S).le)

lemma variance_bound {I X : Type*} (S : Finset I) (E : (X → ℝ) →ₗ[ℝ] ℝ)
    (he : E 1 = 1) (f : I → X → ℝ) (a : I → ℝ)
    (mean : ∀ p ∈ S, E (f p) = a p)
    (diag : ∀ p ∈ S, f p * f p = f p)
    (joint : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → E (f p * f q) = a p * a q) :
    let w := ∑ p ∈ S, f p
    let m := ∑ p ∈ S, a p
    E ((w - m • 1) * (w - m • 1)) ≤ m := by
  classical
  intro w m
  have hw : E w = m := by
    dsimp [w, m]
    rw [map_sum]
    exact Finset.sum_congr rfl mean
  have ht (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      E (f p * f q) = a p * a q + (if p = q then a p - a p * a p else 0) := by
    by_cases h : p = q
    · subst q
      simp [diag p hp, mean p hp]
    · simp [h, joint p hp q hq h]
  have hww : E (w*w) = m*m + ∑ p ∈ S, (a p - a p * a p) := by
    calc
      E (w*w) = ∑ p ∈ S, ∑ q ∈ S, E (f p * f q) := by
        simp only [w, Finset.sum_mul, Finset.mul_sum, map_sum]
        exact Finset.sum_comm
      _ = ∑ p ∈ S, ∑ q ∈ S, (a p * a q + (if p = q then a p - a p * a p else 0)) :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ht p hp q hq
      _ = _ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, m]
  have expand : (w - m • 1) * (w - m • 1) = w*w - (2*m) • w + (m*m) • 1 := by
    funext x
    simp
    ring
  rw [expand, map_add, map_sub, map_smul, map_smul, he, hw, hww]
  simp only [smul_eq_mul, mul_one]
  have hh : (∑ p ∈ S, (a p - a p * a p)) ≤ m :=
    Finset.sum_le_sum fun i hi => sub_le_self _ (mul_self_nonneg _)
  linarith

lemma count_tail {X : Type*} (s : Finset X) (hs : s.Nonempty)
    (P : X → Prop) [DecidablePred P] (w : X → ℝ) (m b v : ℝ)
    (hv : avg s ((w - m • 1) * (w - m • 1)) ≤ v)
    (hP : ∀ x ∈ s, P x → b*b ≤ (w x - m)*(w x - m)) :
    ((s.filter P).card : ℝ) * (b*b) ≤ (s.card : ℝ) * v := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  change (∑ x ∈ s, (w x - m * 1) * (w x - m * 1)) / _ ≤ _ at hv
  simp only [mul_one] at hv
  have hh := (div_le_iff₀ hpos).mp hv
  calc
    _ = ∑ _x ∈ s.filter P, b*b := by simp
    _ ≤ ∑ x ∈ s.filter P, (w x-m)*(w x-m) := Finset.sum_le_sum fun x hx =>
      hP x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, (w x-m)*(w x-m) := Finset.sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun x _ _ => mul_self_nonneg _)
    _ ≤ _ := by linarith

lemma positive_rate (p : Nat.Primes) : 0 < rate p := by
  have h : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  exact one_div_pos.mpr h

lemma pair_rate_bounds (p : Nat.Primes) : 3 * rate p / 2 ≤ pairRate p ∧ pairRate p ≤ 2 * rate p := by
  have h : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
  have h2 : rate p ≤ 1/2 := (div_le_div_iff₀ (by linarith : (0:ℝ) < p) (by norm_num)).mpr (by linarith)
  unfold pairRate
  constructor <;> nlinarith [mul_nonneg (positive_rate p).le (sub_nonneg.mpr h2), sq_nonneg (rate p)]

lemma interval_variance (S : Finset Nat.Primes) {L : ℕ} (hL : 0 < L)
    (hd : ∀ p ∈ S, (p : ℕ) ∣ L) :
    let w : ℕ → ℝ := ∑ p ∈ S, hit p
    let m := ∑ p ∈ S, rate p
    avg (Ioc 0 L) ((w - m • 1)*(w - m • 1)) ≤ m := by
  apply variance_bound S _ (avg_one _ ⟨L, by simp [hL]⟩)
  · intro p hp
    exact avg_hit hL p.property.pos (hd p hp)
  · intro p _
    funext x
    simp [hit]
  · intro p hp q hq hn
    exact one_joint hn hL (hd p hp) (hd q hq)

lemma square_variance (S : Finset Nat.Primes) {L : ℕ} (hL : 0 < L)
    (hd : ∀ p ∈ S, (p : ℕ) ∣ L) :
    let w : ℕ × ℕ → ℝ := ∑ p ∈ S, prodHit p
    let m := ∑ p ∈ S, pairRate p
    avg (Ioc 0 L ×ˢ Ioc 0 L) ((w - m • 1)*(w - m • 1)) ≤ m := by
  have hs : (Ioc 0 L).Nonempty := ⟨L, by simp [hL]⟩
  apply variance_bound S _ (avg_one _ (hs.product hs))
  · intro p hp
    exact pair_mean hL p (hd p hp)
  · intro p _
    funext x
    simp [prodHit, hit]
  · intro p hp q hq hn
    exact pair_joint hL hn (hd p hp) (hd q hq)

lemma tail_sizes (S : Finset Nat.Primes) {T : ℕ} (hT : 0 < T)
    (hd : ∀ p ∈ S, (p : ℕ) ∣ T) (hm : 1024 ≤ ∑ p ∈ S, rate p) :
    let w : ℕ → ℝ := ∑ p ∈ S, hit p
    let m := ∑ p ∈ S, rate p
    let A := (Ioc 0 (T^2)).filter (fun x => 5*m/4 < w x)
    let B := ((Ioc 0 (2*T)) ×ˢ (Ioc 0 (2*T))).filter (fun z => w (z.1*z.2) ≤ 5*m/4)
    (A.card : ℝ)*m ≤ 16*(T:ℝ)^2 ∧ (B.card : ℝ)*m ≤ 128*(T:ℝ)^2 := by
  classical
  intro w m A B
  change 1024 ≤ m at hm
  let n := ∑ p ∈ S, pairRate p
  have hb : 3*m/2 ≤ n ∧ n ≤ 2*m := by
    have hlo := Finset.sum_le_sum (s := S) (fun p _ => (pair_rate_bounds p).1)
    have hhi := Finset.sum_le_sum (s := S) (fun p _ => (pair_rate_bounds p).2)
    simpa [m, n, ← Finset.sum_div, ← Finset.mul_sum] using And.intro hlo hhi
  have hmpos : 0 < m := by linarith
  have hN : 0 < T^2 := by positivity
  have hL : 0 < 2*T := by positivity
  have hI : (Ioc 0 (T^2)).Nonempty := ⟨_, mem_Ioc.mpr ⟨hN, le_rfl⟩⟩
  have hJ : (Ioc 0 (2*T)).Nonempty := ⟨_, mem_Ioc.mpr ⟨hL, le_rfl⟩⟩
  have v₁ := interval_variance S hN (fun p hp => (hd p hp).trans (by simp [pow_two]))
  have v₂ := square_variance S hL (fun p hp => (hd p hp).trans (dvd_mul_left _ _))
  have h₁ := count_tail _ hI (fun x => 5*m/4 < w x) w m (m/4) m v₁ (by
    intro x _ hx
    have h : m/4 ≤ w x - m := by linarith
    exact mul_self_le_mul_self (by positivity) h)
  let v : ℕ × ℕ → ℝ := ∑ p ∈ S, prodHit p
  have hv (z : ℕ × ℕ) : v z = w (z.1*z.2) := by simp [v, w, prodHit, Finset.sum_apply]
  have h₂ := count_tail _ (hJ.product hJ) (fun z : ℕ × ℕ => w (z.1*z.2) ≤ 5*m/4) v n (m/4) n v₂ (by
    intro z _ hz
    have h : m/4 ≤ n - v z := by rw [hv]; linarith [hb.1]
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ m/4) h
    nlinarith only [hh])
  change (A.card : ℝ) * _ ≤ _ at h₁
  change (B.card : ℝ) * _ ≤ _ at h₂
  simp only [Nat.card_Ioc, Nat.sub_zero, Nat.cast_pow, card_product, Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
  constructor
  · apply le_of_mul_le_mul_right (a := m) _ hmpos
    nlinarith only [h₁]
  · have hi := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg (T:ℝ))
    apply le_of_mul_le_mul_right (a := m) _ hmpos
    nlinarith only [h₂, hi]

open OMA.S_oeis_a071561

lemma middle_factors {T x : ℕ} (hx : x ∈ Finset.Ioc 0 (T ^ 2)) (hb : ¬ NoMiddle x) :
    ∃ d ∈ Finset.Ioc 0 (2 * T), ∃ e ∈ Finset.Ioc 0 (2 * T), d * e = x := by
  obtain ⟨hx0, hxT⟩ := Finset.mem_Ioc.mp hx
  have hdex : ∃ d ∈ x.divisors, x ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * x := by
    by_contra h
    apply hb
    exact ⟨hx0, fun d hd hm => h ⟨d, hd, hm⟩⟩
  obtain ⟨d, hd, hleft, hright⟩ := hdex
  obtain ⟨⟨e, rfl⟩, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hx0
  have he0 : 0 < e := Nat.pos_of_mul_pos_left hx0
  have hed : e ≤ 2 * d := by
    by_contra! he
    nlinarith [Nat.mul_lt_mul_of_pos_left he hd0]
  have hdT : d ≤ 2 * T := by
    by_contra! hh
    nlinarith [Nat.mul_self_lt_mul_self hh]
  have heT : e ≤ 2 * T := by
    by_contra! hh
    nlinarith [Nat.mul_self_lt_mul_self hh, Nat.mul_le_mul_left e hed]
  exact ⟨d, Finset.mem_Ioc.mpr ⟨hd0, hdT⟩, e, Finset.mem_Ioc.mpr ⟨he0, heT⟩, rfl⟩

lemma middle_card_le (T : ℕ) (W : ℕ → ℝ) (b : ℝ) :
    ((Finset.Ioc 0 (T ^ 2)).filter (fun x => ¬ NoMiddle x)).card ≤
      ((Finset.Ioc 0 (T ^ 2)).filter (fun x => b < W x)).card +
      (((Finset.Ioc 0 (2 * T)).product (Finset.Ioc 0 (2 * T))).filter
        (fun z => W (z.1 * z.2) ≤ b)).card := by
  classical
  let hi := (Finset.Ioc 0 (T ^ 2)).filter (fun x => b < W x)
  let lo := ((Finset.Ioc 0 (2 * T)).product (Finset.Ioc 0 (2 * T))).filter
    (fun z => W (z.1 * z.2) ≤ b)
  let f := fun z : ℕ × ℕ => z.1 * z.2
  have hs : (Finset.Ioc 0 (T ^ 2)).filter (fun x => ¬ NoMiddle x) ⊆ hi ∪ lo.image f := by
    intro x hx
    obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
    by_cases h : b < W x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · obtain ⟨d, hd, e, he, hde⟩ := middle_factors hx hm
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(d,e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd,he⟩, ?_⟩, hde⟩
      change W (d * e) ≤ b
      rw [hde]
      exact le_of_not_gt h
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

lemma refute_of_sieve (hs : ∃ M : ℕ, 0 < M ∧ ∀ T : ℕ, 0 < T → M ∣ T →
    6 * ((Finset.Ioc 0 (T ^ 2)).filter (fun x => ¬ NoMiddle x)).card < T ^ 2) :
    ¬ Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (4 / 3)) := by
  intro hlim
  obtain ⟨M, hM, hs⟩ := hs
  have hev := hlim.eventually (lt_mem_nhds (show (5 / 4 : ℝ) < 4 / 3 by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let T := M * (K + 1)
  have hT : 0 < T := Nat.mul_pos hM (by omega)
  have hKT : K + 1 ≤ T := by
    dsimp [T]
    simpa using Nat.mul_le_mul_right (K + 1) hM
  have hTsq : T ≤ T ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left T hT
  let N := T ^ 2
  let I := Finset.Ioc 0 N
  let H := (I.filter NoMiddle).card
  let B := (I.filter (fun x => ¬ NoMiddle x)).card
  have hB : 6 * B < N := hs T hT ⟨K + 1, rfl⟩
  have hsum : H + B = N := by
    have hh := Finset.card_filter_add_card_filter_not (s := I) NoMiddle
    simpa [H, B, I] using hh
  have hKN : K < N := by dsimp [N]; omega
  have hbig : K ≤ H := by
    have hTbound : K ≤ T := by omega
    by_cases hk : K ≤ 1
    · omega
    · have hTw : 2 ≤ T := by omega
      have hdouble : 2 * T ≤ N := by
        simpa [N, pow_two, Nat.mul_comm] using Nat.mul_le_mul_right T hTw
      omega
  have hHpos : 0 < H := by omega
  have hcnt : H ≤ Nat.count NoMiddle (N + 1) := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx, hh⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hx).2), hh⟩
  have ha : a H ≤ N := by
    apply Nat.le_of_lt_succ
    exact Nat.nth_lt_of_lt_count (by omega : H - 1 < Nat.count NoMiddle (N + 1))
  have hl : (5 / 4 : ℝ) < (a H : ℝ) / (H : ℝ) := hK H hbig
  have hr : (H : ℝ) > 0 := by exact_mod_cast hHpos
  have ha' : (a H : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha
  have hstrong : 5 * N < 6 * H := by omega
  have hstrong' : (5 : ℝ) * N < 6 * H := by exact_mod_cast hstrong
  have hprod := (lt_div_iff₀ hr).mp hl
  linarith


lemma sieve_density : ∃ M : ℕ, 0 < M ∧ ∀ T : ℕ, 0 < T → M ∣ T →
    6 * ((Ioc 0 (T^2)).filter (fun x => ¬ OMA.S_oeis_a071561.NoMiddle x)).card < T^2 := by
  classical
  obtain ⟨S, hS⟩ := finite_sieve
  refine ⟨∏ p ∈ S, (p : ℕ), Finset.prod_pos (fun p _ => p.property.pos), ?_⟩
  intro T hT hd
  let m := ∑ p ∈ S, rate p
  let w : ℕ → ℝ := ∑ p ∈ S, hit p
  have hb := tail_sizes S hT (fun p hp => (Finset.dvd_prod_of_mem (fun q : Nat.Primes => (q : ℕ)) hp).trans hd) hS
  have hc := middle_card_le T w (5*m/4)
  let C := ((Ioc 0 (T^2)).filter (fun x => ¬ OMA.S_oeis_a071561.NoMiddle x)).card
  let A := ((Ioc 0 (T^2)).filter (fun x => 5*m/4 < w x)).card
  let B := (((Ioc 0 (2*T)) ×ˢ (Ioc 0 (2*T))).filter (fun z => w (z.1*z.2) ≤ 5*m/4)).card
  change C ≤ A+B at hc
  change (A:ℝ)*m ≤ 16*(T:ℝ)^2 ∧ (B:ℝ)*m ≤ 128*(T:ℝ)^2 at hb
  change 1024 ≤ m at hS
  have hc' : (C:ℝ) ≤ A+B := by exact_mod_cast hc
  have hcm := mul_le_mul_of_nonneg_right hc' (by linarith : 0 ≤ m)
  have hbound := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (C:ℝ))
  have hTs : (0:ℝ) < (T:ℝ)^2 := by positivity
  have hlast : (6:ℝ)*C < (T:ℝ)^2 := by nlinarith only [hb.1, hb.2, hcm, hbound, hTs]
  exact_mod_cast hlast

end A071561

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071561.main) :=
  A071561.refute_of_sieve A071561.sieve_density
