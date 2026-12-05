import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1
import Mathlib

/-!
# Step H1 of Erdos375.erdos_375.R1.H2.R1 (three-prime clusters)

At most 3 entries of a window `n+a+1 .. n+a+D+1` (all `> (D+1)^2`) have all prime factors in a set
of 3 primes `≤ D`. Modules: finite check (5 prime triples, bitmask certificate, `decide +kernel`),
structure lemma (gcd pigeonhole), Lemma 1 (no geometric mean / rectangle / cube relation), the
rank ≤ 2 case (Pick-free parity argument), the rank-3 case (Cramer bound with rigorous log
interval certificates, namespace E375R3), and the assembly.
-/

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 1: the finite check (PROOF.md 'Finite check'):
the 5 leftover triples {2,3,5} D≤60, {2,3,7} D≤40, {2,3,11} D≤25, {2,3,13} D≤20, {2,5,7} D≤15
(954 units). Bitmask certificate checked by `decide +kernel`; generic soundness proof.
STATUS: KERNEL-VERIFIED (axioms: propext, Classical.choice, Quot.sound; kernel-only decide).
Kernel time: ~5 s CPU for the 5 certificates (whole file ~10 s incl. imports). -/

namespace E375F

/-- `pows p n B` lists `p^i ≤ B` for `i < n`. -/
def pows (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, B => if 1 ≤ B then 1 :: (pows p n (B / p)).map (p * ·) else []

def gen (p q r B : ℕ) : List ℕ :=
  (pows p 18 B).flatMap fun a => (pows q 18 (B / a)).flatMap fun b =>
    (pows r 18 (B / (a*b))).map fun c => a*b*c

def mask (G : List ℕ) : ℕ := G.foldr (fun w acc => acc ||| 2^w) 0

def cnt (W r Dm u : ℕ) : ℕ :=
  ((List.range (Dm+1)).filter fun d => W.testBit d && decide ((max d r + 1)^2 < u)).length

def okT (p q r Dm : ℕ) : Bool :=
  (fun G => (fun M => G.all fun u => decide (cnt ((M >>> u) % 2^(Dm+1)) r Dm u ≤ 3)) (mask G)) (gen p q r (Dm^3+Dm))

theorem ok235 : okT 2 3 5 60 = true := by decide +kernel
theorem ok237 : okT 2 3 7 40 = true := by decide +kernel
theorem ok2311 : okT 2 3 11 25 = true := by decide +kernel
theorem ok2313 : okT 2 3 13 20 = true := by decide +kernel
theorem ok257 : okT 2 5 7 15 = true := by decide +kernel

theorem mem_pows {p : ℕ} (hp : 1 < p) : ∀ (n B i : ℕ), p^i ≤ B → i < n → p^i ∈ pows p n B
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, B, i, hB, hi => by
    have h1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
    simp only [pows, if_pos h1, List.mem_cons, List.mem_map]
    rcases i with _ | j
    · left; simp
    · right
      refine ⟨p^j, mem_pows hp n (B / p) j ?_ (by omega), by rw [pow_succ, mul_comm]⟩
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]; exact hB

theorem three_pow {p q r v : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hv0 : v ≠ 0) (hvP : v.primeFactors ⊆ {p,q,r}) :
    v = p^(v.factorization p) * q^(v.factorization q) * r^(v.factorization r) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv0]
  rw [Finsupp.prod, Nat.support_factorization, Finset.prod_subset hvP (fun x _ hx => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hx
      rw [hx, pow_zero]),
    Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
    Finset.prod_singleton, mul_assoc]

theorem exp_lt18 {p i B : ℕ} (hp : 1 < p) (h : p^i ≤ B) (hB : B < 2^18) : i < 18 := by
  by_contra hc
  have : 2^18 ≤ p^i :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left hp i)
  omega

theorem mem_gen {p q r B v : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hB : B < 2^18)
    (hv0 : v ≠ 0) (hvP : v.primeFactors ⊆ {p,q,r}) (hvB : v ≤ B) : v ∈ gen p q r B := by
  have hv := three_pow hpq hpr hqr hv0 hvP
  set i := v.factorization p; set j := v.factorization q; set k := v.factorization r
  have hpi : 0 < p^i := pow_pos (by omega) _
  have hqj : 0 < q^j := pow_pos (by omega) _
  have hrk : 0 < r^k := pow_pos (by omega) _
  have h1 : p^i ≤ B := by
    have : p^i ≤ v := by
      rw [hv, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hqj hrk)
    omega
  have h2 : q^j ≤ B / p^i := by
    rw [Nat.le_div_iff_mul_le hpi]
    have : q^j * p^i ≤ v := by
      rw [hv, mul_comm (p^i) (q^j)]; exact Nat.le_mul_of_pos_right _ hrk
    omega
  have h3 : r^k ≤ B / (p^i * q^j) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hpi hqj), mul_comm, ← hv]; exact hvB
  simp only [gen, List.mem_flatMap, List.mem_map]
  exact ⟨p^i, mem_pows hp 18 B i h1 (exp_lt18 hp h1 hB),
    q^j, mem_pows hq 18 _ j h2 (exp_lt18 hq (h2.trans (Nat.div_le_self _ _)) hB),
    r^k, mem_pows hr 18 _ k h3 (exp_lt18 hr (h3.trans (Nat.div_le_self _ _)) hB), hv.symm⟩

theorem testBit_mask (G : List ℕ) (v : ℕ) : (mask G).testBit v = true ↔ v ∈ G := by
  induction G with
  | nil => simp [mask]
  | cons w G ih =>
    simp only [mask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons]
    tauto

/-- Bridge: a passing `okT` certificate bounds every window. -/
theorem window_le_three {p q r Dm : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hB : Dm^3 + Dm < 2^18)
    (hok : okT p q r Dm = true)
    {S : Finset ℕ} {m D : ℕ} (hD : D ≤ Dm) (hrD : r ≤ D) (hm : (D+1)^2 < m)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D ∧ v ≤ Dm^3 + Dm) :
    S.card ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  set G := gen p q r (Dm^3+Dm)
  set u := S.min' hne
  have huS := S.min'_mem hne
  obtain ⟨hu0, huP, hmu, -, huB⟩ := hS u huS
  have huG : u ∈ G := mem_gen hp hq hr hpq hpr hqr hB hu0 huP huB
  have hlen := List.all_eq_true.mp hok u huG
  rw [decide_eq_true_eq, cnt] at hlen
  have hinj : Set.InjOn (fun v => v - u) S := by
    intro a ha b hb hab
    have := S.min'_le a ha; have := S.min'_le b hb
    simp only at hab; omega
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans ?_ (le_trans (List.toFinset_card_le _) hlen)
  apply Finset.card_le_card
  intro d hd
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hv0, hvP, hmv, hvm, hvB⟩ := hS v hv
  have huv : u ≤ v := S.min'_le v hv
  have hmax : max (v-u) r + 1 ≤ D + 1 := by omega
  have hsq : (max (v-u) r + 1)^2 ≤ (D+1)^2 := Nat.pow_le_pow_left hmax 2
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.add_sub_cancel' huv, Bool.and_eq_true, decide_eq_true_eq, testBit_mask]
  exact ⟨⟨by omega, mem_gen hp hq hr hpq hpr hqr hB hv0 hvP hvB⟩, by omega⟩

theorem cube_bound {D Dm v : ℕ} (hD : D ≤ Dm) (hv : v ≤ D^3 + D) : v ≤ Dm^3 + Dm := by
  have := Nat.pow_le_pow_left hD 3
  omega

/-- The finite check, in the form the main proof consumes. -/
theorem finite_check {p q r D m : ℕ} {S : Finset ℕ}
    (hT : (p = 2 ∧ q = 3 ∧ r = 5 ∧ D ≤ 60) ∨ (p = 2 ∧ q = 3 ∧ r = 7 ∧ D ≤ 40) ∨
      (p = 2 ∧ q = 3 ∧ r = 11 ∧ D ≤ 25) ∨ (p = 2 ∧ q = 3 ∧ r = 13 ∧ D ≤ 20) ∨
      (p = 2 ∧ q = 5 ∧ r = 7 ∧ D ≤ 15))
    (hrD : r ≤ D) (hm : (D+1)^2 < m)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D ∧ v ≤ D^3 + D) :
    S.card ≤ 3 := by
  have hS' : ∀ Dm, D ≤ Dm → ∀ v ∈ S,
      v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D ∧ v ≤ Dm^3 + Dm :=
    fun Dm hD v hv => let h := hS v hv; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cube_bound hD h.2.2.2.2⟩
  rcases hT with ⟨rfl, rfl, rfl, hD⟩ | ⟨rfl, rfl, rfl, hD⟩ | ⟨rfl, rfl, rfl, hD⟩ |
    ⟨rfl, rfl, rfl, hD⟩ | ⟨rfl, rfl, rfl, hD⟩
  · exact window_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ok235 hD hrD hm (hS' _ hD)
  · exact window_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ok237 hD hrD hm (hS' _ hD)
  · exact window_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ok2311 hD hrD hm (hS' _ hD)
  · exact window_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ok2313 hD hrD hm (hS' _ hD)
  · exact window_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ok257 hD hrD hm (hS' _ hD)

end E375F

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 2: the structure lemma (PROOF.md, 'Structure lemma').
Four P-units (P = three distinct primes) in a window `[m, m+D]` with `(D+1)^2 < m` contain an
'unassigned' member `x = p^a q^b r^c` with `p^a, q^b, r^c ≤ D`, `a,b,c ≥ 1`, and three further
members, each dominated by its own prime.
STATUS: KERNEL-VERIFIED (pure integer reasoning; axioms propext, Classical.choice, Quot.sound). -/

namespace E375

theorem three_pow' {p q r v : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hv0 : v ≠ 0) (hvP : v.primeFactors ⊆ {p,q,r}) :
    v = p^(v.factorization p) * q^(v.factorization q) * r^(v.factorization r) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv0]
  rw [Finsupp.prod, Nat.support_factorization, Finset.prod_subset hvP (fun x _ hx => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hx
      rw [hx, pow_zero]),
    Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
    Finset.prod_singleton, mul_assoc]

/-- Window hypothesis on a finite set of members. -/
def Win (p q r m D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ v ∈ S, v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D

/-- (G): a common divisor of two distinct members is at most `D`. -/
theorem common_le {p q r m D : ℕ} {S : Finset ℕ} (hS : Win p q r m D S) {u w d : ℕ}
    (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w) (hdu : d ∣ u) (hdw : d ∣ w) : d ≤ D := by
  obtain ⟨-, -, hu1, hu2⟩ := hS u hu
  obtain ⟨-, -, hw1, hw2⟩ := hS w hw
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdw hdu); omega
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdu hdw); omega

theorem Win.perm {p q r m D : ℕ} {S : Finset ℕ} (hS : Win p q r m D S) :
    Win q p r m D S ∧ Win r p q m D S ∧ Win q r p m D S := by
  have e1 : ({q,p,r} : Finset ℕ) = {p,q,r} := Finset.insert_comm _ _ _
  have e2 : ({r,p,q} : Finset ℕ) = {p,q,r} := by
    rw [Finset.insert_comm, Finset.pair_comm r q, Finset.insert_comm]
  have e3 : ({q,r,p} : Finset ℕ) = {p,q,r} := by rw [Finset.pair_comm r p, Finset.insert_comm]
  refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> [rw [e1]; rw [e2]; rw [e3]] <;> exact hS v hv

theorem pow_dvd_of_le_fact {t n i : ℕ} (h : i ≤ n.factorization t) : t^i ∣ n :=
  (Nat.pow_dvd_pow t h).trans (Nat.ordProj_dvd n t)

theorem sq_gt (D : ℕ) : D * D < (D+1)^2 := by nlinarith

/-- No member other than `x` is divisible by two of its three prime-power parts. -/
theorem no_two {p q r m D : ℕ} {S : Finset ℕ} (hS : Win p q r m D S) (hm : (D+1)^2 < m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y i j k : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (hxe : x = p^i * q^j * r^k) (hk : r^k ≤ D)
    (h1 : p^i ∣ y) (h2 : q^j ∣ y) : False := by
  have hcop : Nat.Coprime (p^i) (q^j) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hdx : p^i * q^j ∣ x := hxe ▸ dvd_mul_right _ _
  have hle := common_le hS hx hy hne hdx (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
  have hmx := (hS x hx).2.2.1
  have : x ≤ D * D := hxe ▸ Nat.mul_le_mul hle hk
  have := sq_gt D
  omega

/-- A member `y ≠ x` whose `s`-valuation is at least that of `x` is dominated by `s`. -/
theorem dominant {s t u m D : ℕ} {S : Finset ℕ} (hS : Win s t u m D S) (hm : (D+1)^2 < m)
    (hD : 1 ≤ D) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hst : s ≠ t) (hsu : s ≠ u)
    (htu : t ≠ u) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hsD : s^(x.factorization s) ≤ D) (htD : t^(x.factorization t) ≤ D)
    (huD : u^(x.factorization u) ≤ D) (hle : x.factorization s ≤ y.factorization s) :
    y.factorization t < x.factorization t ∧ y.factorization u < x.factorization u ∧
    x.factorization s < y.factorization s ∧ D < s^(y.factorization s - x.factorization s) := by
  obtain ⟨hx0, hxP, -, -⟩ := hS x hx
  obtain ⟨hy0, hyP, hmy, -⟩ := hS y hy
  have hxe := three_pow' hst hsu htu hx0 hxP
  have hye := three_pow' hst hsu htu hy0 hyP
  set a := x.factorization s; set b := x.factorization t; set c := x.factorization u
  set A := y.factorization s; set b1 := y.factorization t; set c1 := y.factorization u
  have hsy : s^a ∣ y := pow_dvd_of_le_fact hle
  have hS' : Win s u t m D S := by
    intro v hv; rw [Finset.pair_comm]; exact hS v hv
  have hb1 : b1 < b := by
    by_contra h
    exact no_two hS hm hs ht hst hx hy hne hxe huD hsy (pow_dvd_of_le_fact (by omega))
  have hc1 : c1 < c := by
    by_contra h
    exact no_two (i := a) (j := c) (k := b) hS' hm hs hu hsu hx hy hne (by rw [hxe]; ring) htD
      hsy (pow_dvd_of_le_fact (by omega))
  set g := s^a * t^b1 * u^c1
  have hgx : g ∣ x := by
    rw [hxe]
    exact mul_dvd_mul (mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow _ hb1.le)) (Nat.pow_dvd_pow _ hc1.le)
  have hyg : y = s^(A - a) * g := by
    rw [hye]
    have : s^A = s^(A-a) * s^a := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this]; ring
  have hgD : g ≤ D := common_le hS hx hy hne hgx (hyg ▸ dvd_mul_left _ _)
  have hbig : D < s^(A - a) := by
    by_contra h
    have : y ≤ D * D := hyg ▸ Nat.mul_le_mul (by omega) hgD
    have := sq_gt D
    omega
  refine ⟨hb1, hc1, ?_, hbig⟩
  by_contra h
  have : A - a = 0 := by omega
  rw [this, pow_zero] at hbig
  omega

/-- The structure lemma. -/
theorem structure_lemma {p q r m D : ℕ} {S : Finset ℕ} (hS : Win p q r m D S)
    (hm : (D+1)^2 < m) (hD : 1 ≤ D) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h4 : 4 ≤ S.card) :
    ∃ x ∈ S, ∃ y₁ ∈ S, ∃ y₂ ∈ S, ∃ y₃ ∈ S,
      x ≠ y₁ ∧ x ≠ y₂ ∧ x ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      x = p^(x.factorization p) * q^(x.factorization q) * r^(x.factorization r) ∧
      p^(x.factorization p) ≤ D ∧ q^(x.factorization q) ≤ D ∧ r^(x.factorization r) ≤ D ∧
      0 < x.factorization p ∧ 0 < x.factorization q ∧ 0 < x.factorization r ∧
      (x.factorization p < y₁.factorization p ∧ y₁.factorization q < x.factorization q ∧
        y₁.factorization r < x.factorization r ∧
        D < p^(y₁.factorization p - x.factorization p)) ∧
      (x.factorization q < y₂.factorization q ∧ y₂.factorization p < x.factorization p ∧
        y₂.factorization r < x.factorization r ∧
        D < q^(y₂.factorization q - x.factorization q)) ∧
      (x.factorization r < y₃.factorization r ∧ y₃.factorization p < x.factorization p ∧
        y₃.factorization q < x.factorization q ∧
        D < r^(y₃.factorization r - x.factorization r)) := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₁, hg₁, hmax₁⟩ := Finset.exists_max_image S (fun n => n.factorization p) hne
  obtain ⟨g₂, hg₂, hmax₂⟩ := Finset.exists_max_image S (fun n => n.factorization q) hne
  obtain ⟨g₃, hg₃, hmax₃⟩ := Finset.exists_max_image S (fun n => n.factorization r) hne
  have hT : ({g₁, g₂, g₃} : Finset ℕ).card < S.card := by
    have := Finset.card_le_three (a := g₁) (b := g₂) (c := g₃); omega
  obtain ⟨x, hx, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxT
  obtain ⟨hx1, hx2, hx3⟩ := hxT
  obtain ⟨hx0, hxP, hmx, -⟩ := hS x hx
  have hxe := three_pow' hpq hpr hqr hx0 hxP
  obtain ⟨hS₂, hS₃, hS₅⟩ := hS.perm
  set a := x.factorization p; set b := x.factorization q; set c := x.factorization r
  have ha : p^a ≤ D := common_le hS hx hg₁ hx1 (Nat.ordProj_dvd x p)
    (pow_dvd_of_le_fact (hmax₁ x hx))
  have hb : q^b ≤ D := common_le hS hx hg₂ hx2 (Nat.ordProj_dvd x q)
    (pow_dvd_of_le_fact (hmax₂ x hx))
  have hc : r^c ≤ D := common_le hS hx hg₃ hx3 (Nat.ordProj_dvd x r)
    (pow_dvd_of_le_fact (hmax₃ x hx))
  have hxe2 : x = q^b * p^a * r^c := by rw [hxe]; ring
  have hxe3 : x = r^c * p^a * q^b := by rw [hxe]; ring
  have hxe4 : x = p^a * r^c * q^b := by rw [hxe]; ring
  have hS₄ : Win p r q m D S := by intro v hv; rw [Finset.pair_comm]; exact hS v hv
  have h12 : g₁ ≠ g₂ := by
    rintro rfl
    exact no_two hS hm hp hq hpq hx hg₁ hx1 hxe hc (pow_dvd_of_le_fact (hmax₁ x hx))
      (pow_dvd_of_le_fact (hmax₂ x hx))
  have h13 : g₁ ≠ g₃ := by
    rintro rfl
    exact no_two hS₄ hm hp hr hpr hx hg₁ hx1 hxe4 hb (pow_dvd_of_le_fact (hmax₁ x hx))
      (pow_dvd_of_le_fact (hmax₃ x hx))
  have h23 : g₂ ≠ g₃ := by
    rintro rfl
    exact no_two (i := b) (j := c) (k := a) hS₅ hm hq hr hqr hx hg₂ hx2 (by rw [hxe]; ring) ha
      (pow_dvd_of_le_fact (hmax₂ x hx)) (pow_dvd_of_le_fact (hmax₃ x hx))
  have hsmall : ∀ P Q R : ℕ, x = P * Q * R → P ≤ D → Q ≤ D → R ≠ 1 := by
    intro P Q R he hP hQ hR
    have : x ≤ D * D := by rw [he, hR, mul_one]; exact Nat.mul_le_mul hP hQ
    have := sq_gt D; omega
  have ha0 : 0 < a := by
    by_contra h
    exact hsmall _ _ _ (show x = q^b * r^c * p^a by rw [hxe]; ring) hb hc
      (by rw [show a = 0 by omega, pow_zero])
  have hb0 : 0 < b := by
    by_contra h; exact hsmall _ _ _ hxe4 ha hc (by rw [show b = 0 by omega, pow_zero])
  have hc0 : 0 < c := by
    by_contra h; exact hsmall _ _ _ hxe ha hb (by rw [show c = 0 by omega, pow_zero])
  obtain ⟨d1, d2, d3, d4⟩ := dominant hS hm hD hp hq hr hpq hpr hqr hx hg₁ hx1 ha hb hc
    (hmax₁ x hx)
  obtain ⟨e1, e2, e3, e4⟩ := dominant hS₂ hm hD hq hp hr (Ne.symm hpq) hqr hpr hx hg₂ hx2 hb ha hc
    (hmax₂ x hx)
  obtain ⟨f1, f2, f3, f4⟩ := dominant hS₃ hm hD hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq hx hg₃
    hx3 hc ha hb (hmax₃ x hx)
  exact ⟨x, hx, g₁, hg₁, g₂, hg₂, g₃, hg₃, hx1, hx2, hx3, h12, h13, h23, hxe, ha, hb, hc,
    ha0, hb0, hc0, ⟨d3, d1, d2, d4⟩, ⟨e3, e1, e2, e4⟩, ⟨f3, f1, f2, f4⟩⟩

end E375

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 3: Lemma 1 of PROOF.md, integer versions
(no logarithms). All numbers live in a window of diameter `≤ D` above `D*D`.
(a) no geometric mean `m^2 = u v`;  (b) no `w z = x y` with disjoint pairs;
(c) no `m^3 = a b c` with `a, b, c, m` distinct (proved with a strict AM-GM, no logs).
STATUS: KERNEL-VERIFIED (no_gm, no_rect, no_cube; axioms propext, Classical.choice, Quot.sound).

Planned use (rank <= 2, NEW Pick-free argument, hand proof, not yet formalized):
V_0..V_3 = exponent vectors of 4 members, affinely dependent: sum mu_i V_i = 0, sum mu_i = 0,
mu integer, not all even. (1) Two V's congruent mod 2 => lattice midpoint => no_gm. So parities
are distinct; mu mod 2 has even weight, weight 2 would force equal parities, so all mu_i odd and
sum V_i = 0 mod 2. (2) Let j maximize |mu_j|, wlog mu_j > 0, W := (sum V)/2 - V_j (integer).
Then 2 mu_j W = sum_{o != j} (mu_j + mu_o) V_o with weights >= 0 summing to 2 mu_j, so W >= 0 and
M_W^(2mu_j) = prod M_o^(mu_j+mu_o): M_W is a P-unit inside the window. (3) That identity is an
affine dependency of {W, V_o}; reduced mod 2 it gives W = V_j mod 2 or W = some V_o mod 2, so
W in {V_i} (else no_gm). (4) W = V_j => 3V_j = sum of the others => no_cube; W = V_o (o != j) =>
V_j + V_o = V_k + V_l => no_rect. No Pick, no hull classification, any D. -/

namespace E375L

/-- Lemma 1(a). -/
theorem no_gm {u m v D : ℕ} (h1 : u < m) (h2 : m < v) (hv : v ≤ u + D) (hu : D * D < u)
    (h : m^2 = u * v) : False := by
  obtain ⟨s, rfl⟩ : ∃ s, m = u + s := ⟨m - u, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, v = u + t := ⟨v - u, by omega⟩
  have hst : s < t := by omega
  have htD : t ≤ D := by omega
  have key : u * t = 2 * u * s + s^2 := by nlinarith [h]
  have h2s : 2 * s < t := by
    by_contra hc
    have : u * t ≤ u * (2 * s) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have : u ≤ s^2 := by
    have e : u * (t - 2 * s) = s^2 := by
      rw [Nat.mul_sub, show u * (2 * s) = 2 * u * s by ring]; omega
    calc u ≤ u * (t - 2 * s) := Nat.le_mul_of_pos_right _ (by omega)
      _ = s^2 := e
  have : s^2 ≤ D * D := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Lemma 1(b), ordered form. -/
theorem no_rect_ord {w x y z D : ℕ} (h1 : w < x) (h2 : x ≤ y) (h3 : y < z) (hz : z ≤ w + D)
    (hw : D * D < w) (h : w * z = x * y) : False := by
  obtain ⟨s, rfl⟩ : ∃ s, x = w + s := ⟨x - w, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, y = w + u := ⟨y - w, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, z = w + t := ⟨z - w, by omega⟩
  have key : w * t = w * s + w * u + s * u := by nlinarith [h]
  have hsu : s + u < t := by
    by_contra hc
    have : w * t ≤ w * (s + u) := Nat.mul_le_mul_left _ (by omega)
    have : 0 < s * u := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have e : w * (t - (s + u)) = s * u := by rw [Nat.mul_sub]; rw [mul_add]; omega
  have : w ≤ s * u := by
    calc w ≤ w * (t - (s + u)) := Nat.le_mul_of_pos_right _ (by omega)
      _ = s * u := e
  have : s * u ≤ D * D := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem no_rect_min {w z x y L D : ℕ} (hL : D * D < L) (hw : L ≤ w) (hx : w < x) (hy : w < y)
    (hz : z ≤ L + D) (he : w * z = x * y) : False := by
  have hwD : D * D < w := lt_of_lt_of_le hL hw
  have hzD : z ≤ w + D := le_trans hz (Nat.add_le_add_right hw D)
  rcases le_total x y with hxy | hxy
  · have hyz : y < z := by
      by_contra hc
      have : w * z < x * y :=
        calc w * z ≤ w * y := Nat.mul_le_mul_left _ (by omega)
          _ < x * y := Nat.mul_lt_mul_of_pos_right hx (by omega)
      omega
    exact no_rect_ord hx hxy hyz hzD hwD he
  · have hxz : x < z := by
      by_contra hc
      have : w * z < y * x :=
        calc w * z ≤ w * x := Nat.mul_le_mul_left _ (by omega)
          _ < y * x := Nat.mul_lt_mul_of_pos_right hy (by omega)
      rw [mul_comm y x] at this; omega
    exact no_rect_ord hy hxy hxz hzD hwD (by rw [he, mul_comm])

/-- Lemma 1(b), unordered: `a*b = c*d` with `{a,b} ∩ {c,d} = ∅`, all in a window. -/
theorem no_rect {a b c d L D : ℕ} (hL : D * D < L) (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c)
    (hd : L ≤ d) (ha' : a ≤ L + D) (hb' : b ≤ L + D) (hc' : c ≤ L + D) (hd' : d ≤ L + D)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h : a * b = c * d) : False := by
  rcases Nat.lt_or_ge a b with hab | hab <;> rcases Nat.lt_or_ge c d with hcd | hcd
  · rcases Nat.lt_or_ge a c with h1 | h1
    · exact no_rect_min hL ha h1 (by omega) hb' h
    · exact no_rect_min hL hc (by omega) (by omega) hd' h.symm
  · rcases Nat.lt_or_ge a d with h1 | h1
    · exact no_rect_min hL ha (by omega) h1 hb' h
    · exact no_rect_min (x := a) (y := b) hL hd (by omega) (by omega) hc' (by rw [mul_comm d c, ← h])
  · rcases Nat.lt_or_ge b c with h1 | h1
    · exact no_rect_min (x := c) (y := d) hL hb h1 (by omega) ha' (by rw [mul_comm, h])
    · exact no_rect_min (x := a) (y := b) hL hc (by omega) (by omega) hd' (by rw [← h])
  · rcases Nat.lt_or_ge b d with h1 | h1
    · exact no_rect_min (x := c) (y := d) hL hb (by omega) h1 ha' (by rw [mul_comm, h])
    · exact no_rect_min (x := a) (y := b) hL hd (by omega) (by omega) hc' (by rw [mul_comm d c, ← h])

/-- Strict AM-GM for three positive integers, as an explicit sum of squares. -/
theorem amgm3 {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) :
    27 * (a * b * c) < (a + b + c)^3 := by
  have hsq : 0 < (a - b)^2 := by positivity
  have e : (a + b + c)^3 - 27 * (a * b * c) =
      (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2) / 2 * 1 +
      3 * (a * (b - c)^2 + b * (c - a)^2 + c * (a - b)^2) := by
    have : (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2) =
        2 * ((a^3 + b^3 + c^3) - 3 * (a * b * c)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]; ring
  have h1 : 0 ≤ (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2) / 2 * 1 := by
    apply mul_nonneg _ (by norm_num); apply Int.ediv_nonneg _ (by norm_num); positivity
  have h2 : 0 < c * (a - b)^2 := mul_pos hc hsq
  have h3 : 0 ≤ a * (b - c)^2 := by positivity
  have h4 : 0 ≤ b * (c - a)^2 := by positivity
  linarith

/-- Core of Lemma 1(c), in deviations from `m`. -/
theorem cube_core {m x y z D : ℤ} (hD : 0 ≤ D) (hm : (D+1)^2 < m)
    (h : (m + x) * (m + y) * (m + z) = m^3) (hs1 : 1 ≤ x + y + z)
    (hQ : x^2 + y^2 + z^2 ≤ 2 * D^2) (h3 : |x * y * z| ≤ D^3) : False := by
  have hm0 : 0 < m := by nlinarith
  have hexp : m^2 * (x + y + z) + m * (x*y + y*z + z*x) + x*y*z = 0 := by linear_combination h
  have hs2 : 2 * (x*y + y*z + z*x) = (x + y + z)^2 - (x^2 + y^2 + z^2) := by ring
  have hs3 : -(D^3) ≤ x*y*z := (abs_le.mp h3).1
  have hA : m^2 ≤ m^2 * (x + y + z) := by nlinarith
  have hB : 0 ≤ m * (x + y + z)^2 := by positivity
  -- 2 m^2 ≤ m Q + 2 D^3 ≤ 2 m D^2 + 2 D^3
  have hC : 2 * m^2 ≤ 2 * m * D^2 + 2 * D^3 := by nlinarith
  have hD3 : D^3 < m * D := by nlinarith
  nlinarith

theorem sq_two_le {x y z D : ℤ} (hxy : x * y ≤ 0) (h1 : y - x ≤ D) (h1' : x - y ≤ D)
    (hz : z ≤ D) (hz' : -D ≤ z) : x^2 + y^2 + z^2 ≤ 2 * D^2 := by
  nlinarith

/-- Lemma 1(c): no member is the geometric mean of three other members. -/
theorem no_cube {m a b c L D : ℕ} (hL : (D+1)^2 < L)
    (hm : L ≤ m) (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c)
    (hm' : m ≤ L + D) (ha' : a ≤ L + D) (hb' : b ≤ L + D) (hc' : c ≤ L + D)
    (hma : m ≠ a) (hmb : m ≠ b) (hmc : m ≠ c) (hab : a ≠ b) (h : m^3 = a * b * c) : False := by
  have hZ : ((m:ℤ))^3 = (a:ℤ) * b * c := by exact_mod_cast h
  have hLz : ((D:ℤ)+1)^2 < (L:ℤ) := by exact_mod_cast hL
  have hmL : (L:ℤ) ≤ m := by exact_mod_cast hm
  have hm0 : ((D:ℤ)+1)^2 < (m:ℤ) := lt_of_lt_of_le hLz hmL
  have hD0 : (0:ℤ) ≤ D := by positivity
  have hmz : (0:ℤ) < m := lt_of_le_of_lt (sq_nonneg _) hm0
  have hab' : (a:ℤ) ≠ b := by exact_mod_cast hab
  have ham := amgm3 (a := (a:ℤ)) (b := b) (c := c) (by omega) (by omega) (by omega) hab'
  rw [← hZ] at ham
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (a:ℤ) = m + x := ⟨(a:ℤ) - m, by ring⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, (b:ℤ) = m + y := ⟨(b:ℤ) - m, by ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (c:ℤ) = m + z := ⟨(c:ℤ) - m, by ring⟩
  rw [hx, hy, hz] at hZ ham
  have hxyz : ((m:ℤ) + x) * (m + y) * (m + z) = (m:ℤ)^3 := hZ.symm
  have bx : x ≤ D ∧ -D ≤ x := by omega
  have bym : y ≤ D ∧ -D ≤ y := by omega
  have bz : z ≤ D ∧ -D ≤ z := by omega
  have dxy : y - x ≤ D ∧ x - y ≤ D := by omega
  have dxz : z - x ≤ D ∧ x - z ≤ D := by omega
  have dyz : z - y ≤ D ∧ y - z ≤ D := by omega
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have e1 : 0 < (m:ℤ) + x := by omega
  have e2 : 0 < (m:ℤ) + y := by omega
  have e3 : 0 < (m:ℤ) + z := by omega
  -- s1 ≥ 1 by strict AM-GM
  have hs1 : 1 ≤ x + y + z := by
    by_contra hc0
    have h3m : (m:ℤ) + x + (m + y) + (m + z) ≤ 3 * m := by omega
    have : ((m:ℤ) + x + (m + y) + (m + z))^3 ≤ (3 * m)^3 := pow_le_pow_left₀ (by omega) h3m 3
    nlinarith
  have h3 : |x * y * z| ≤ (D:ℤ)^3 := by
    rw [abs_mul, abs_mul, show (D:ℤ)^3 = D * D * D by ring]
    exact mul_le_mul (mul_le_mul (abs_le.mpr ⟨bx.2, bx.1⟩) (abs_le.mpr ⟨bym.2, bym.1⟩)
      (abs_nonneg _) hD0) (abs_le.mpr ⟨bz.2, bz.1⟩) (abs_nonneg _) (mul_nonneg hD0 hD0)
  -- two deviations of opposite sign exist
  have hQ : x^2 + y^2 + z^2 ≤ 2 * (D:ℤ)^2 := by
    by_cases h1 : x * y ≤ 0
    · exact sq_two_le h1 dxy.1 dxy.2 bz.1 bz.2
    by_cases h2 : x * z ≤ 0
    · have := sq_two_le h2 dxz.1 dxz.2 bym.1 bym.2; linarith
    by_cases h3' : y * z ≤ 0
    · have := sq_two_le h3' dyz.1 dyz.2 bx.1 bx.2; linarith
    exfalso
    push Not at h1 h2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hx'', hz'⟩ | ⟨hx'', hz'⟩
    · have : (m:ℤ) * m * m < ((m:ℤ) + x) * (m + y) * (m + z) :=
        mul_lt_mul'' (mul_lt_mul'' (by omega) (by omega) hmz.le hmz.le) (by omega)
          (mul_nonneg hmz.le hmz.le) hmz.le
      nlinarith
    · omega
    · omega
    · have : ((m:ℤ) + x) * (m + y) * (m + z) < (m:ℤ) * m * m :=
        mul_lt_mul'' (mul_lt_mul'' (by omega) (by omega) e1.le e2.le) (by omega)
          (mul_nonneg e1.le e2.le) e3.le
      nlinarith
  exact cube_core hD0 hm0 hxyz hs1 hQ h3

end E375L

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 4: the rank ≤ 2 case (Hrank2), Pick-free argument of
RANK2.md. Needs E375Lemma1.lean (check with `tools/chk.sh E375Lemma1.lean E375Rank2.lean`).
STATUS: KERNEL-VERIFIED (hrank2, hrank2_vec, rank2_dep; axioms propext, Classical.choice, Quot.sound;
no placeholders, no compiled-code decision). Main results: `hrank2` (numbers), `hrank2_vec` (exponent vectors). -/

namespace E375R

open E375L

/-- The P-unit with exponent vector `e`. -/
def ev (p q r : ℕ) (e : Fin 3 → ℕ) : ℕ := p^(e 0) * q^(e 1) * r^(e 2)

theorem ev_add (p q r : ℕ) (e f : Fin 3 → ℕ) : ev p q r (e + f) = ev p q r e * ev p q r f := by
  simp only [ev, Pi.add_apply, pow_add]; ring

theorem ev_smul (p q r n : ℕ) (e : Fin 3 → ℕ) : ev p q r (n • e) = ev p q r e ^ n := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_comm n]

theorem ev_fact {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (e : Fin 3 → ℕ) :
    (ev p q r e).factorization p = e 0 ∧ (ev p q r e).factorization q = e 1 ∧
      (ev p q r e).factorization r = e 2 := by
  have h0 : ∀ {t : ℕ}, t.Prime → ∀ n, t^n ≠ 0 := fun ht n => pow_ne_zero _ ht.ne_zero
  simp only [ev]
  rw [Nat.factorization_mul (mul_ne_zero (h0 hp _) (h0 hq _)) (h0 hr _),
    Nat.factorization_mul (h0 hp _) (h0 hq _), Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow, hp.factorization, hq.factorization, hr.factorization]
  simp [Finsupp.single_apply, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr]

theorem ev_inj {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {e f : Fin 3 → ℕ} (h : ev p q r e = ev p q r f) : e = f := by
  have he := ev_fact hp hq hr hpq hpr hqr e
  have hf := ev_fact hp hq hr hpq hpr hqr f
  rw [h] at he
  funext k; fin_cases k
  · exact he.1.symm.trans hf.1
  · exact he.2.1.symm.trans hf.2.1
  · exact he.2.2.symm.trans hf.2.2

/-- Midpoint lemma: two distinct window members with congruent exponent vectors mod 2. -/
theorem mid_contra {p q r L D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hL : D * D < L) {X Y : Fin 3 → ℕ}
    (hX : L ≤ ev p q r X ∧ ev p q r X ≤ L + D) (hY : L ≤ ev p q r Y ∧ ev p q r Y ≤ L + D)
    (hne : X ≠ Y) (hc : ∀ k, X k % 2 = Y k % 2) : False := by
  set Z : Fin 3 → ℕ := fun k => (X k + Y k) / 2
  have hZ : 2 • Z = X + Y := by
    funext k; have := hc k; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Z]; omega
  have hsq : ev p q r Z ^ 2 = ev p q r X * ev p q r Y := by
    rw [← ev_smul, hZ, ev_add]
  have hne' : ev p q r X ≠ ev p q r Y := fun h => hne (ev_inj hp hq hr hpq hpr hqr h)
  set x := ev p q r X; set y := ev p q r Y; set z := ev p q r Z
  rcases lt_or_gt_of_ne hne' with h | h
  · have h1 : x < z := by nlinarith
    have h2 : z < y := by nlinarith
    exact no_gm h1 h2 (le_trans hY.2 (by omega)) (lt_of_lt_of_le hL hX.1) (by rw [hsq])
  · have h1 : y < z := by nlinarith
    have h2 : z < x := by nlinarith
    exact no_gm h1 h2 (le_trans hX.2 (by omega)) (lt_of_lt_of_le hL hY.1) (by rw [hsq, mul_comm])

/-- Congruence mod 2 of integer exponent vectors. -/
def Cg (x y : Fin 3 → ℤ) : Prop := ∀ k, x k % 2 = y k % 2

/-- Parity lemma: a dependency with not all coefficients even has either two congruent points
or all coefficients odd. -/
theorem par4 {a b c d : ℤ} {xa xb xc xd : Fin 3 → ℤ}
    (h : ∀ k, a * xa k + b * xb k + c * xc k + d * xd k = 0) (hs : a + b + c + d = 0)
    (hodd : ¬(2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d)) :
    Cg xa xb ∨ Cg xa xc ∨ Cg xa xd ∨ Cg xb xc ∨ Cg xb xd ∨ Cg xc xd ∨
      (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1) := by
  have key : ∀ k, ((a % 2) * xa k + (b % 2) * xb k + (c % 2) * xc k + (d % 2) * xd k) % 2 = 0 := by
    intro k
    have hk := h k
    have e : a * xa k + b * xb k + c * xc k + d * xd k =
        2 * ((a / 2) * xa k + (b / 2) * xb k + (c / 2) * xc k + (d / 2) * xd k) +
        ((a % 2) * xa k + (b % 2) * xb k + (c % 2) * xc k + (d % 2) * xd k) := by
      linear_combination (xa k) * (Int.emod_add_ediv_mul a 2).symm +
        (xb k) * (Int.emod_add_ediv_mul b 2).symm + (xc k) * (Int.emod_add_ediv_mul c 2).symm +
        (xd k) * (Int.emod_add_ediv_mul d 2).symm
    omega
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
  simp only [ha, hb, hc, hd, zero_mul, one_mul, zero_add, add_zero] at key
  all_goals first
    | (exfalso; omega)
    | exact Or.inl (fun k => by have := key k; omega)
    | exact Or.inr (Or.inl (fun k => by have := key k; omega))
    | exact Or.inr (Or.inr (Or.inl (fun k => by have := key k; omega)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (fun k => by have := key k; omega))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun k => by have := key k; omega)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun k => by have := key k; omega))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hc, hd⟩)))))

/-- All coefficients odd: the four points sum to an even vector. -/
theorem odd_sum {a b c d : ℤ} {xa xb xc xd : Fin 3 → ℤ}
    (h : ∀ k, a * xa k + b * xb k + c * xc k + d * xd k = 0)
    (ho : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1) :
    ∀ k, (xa k + xb k + xc k + xd k) % 2 = 0 := by
  intro k
  have hk := h k
  have e : a * xa k + b * xb k + c * xc k + d * xd k =
      2 * ((a / 2) * xa k + (b / 2) * xb k + (c / 2) * xc k + (d / 2) * xd k) +
      ((a % 2) * xa k + (b % 2) * xb k + (c % 2) * xc k + (d % 2) * xd k) := by
    linear_combination (xa k) * (Int.emod_add_ediv_mul a 2).symm +
      (xb k) * (Int.emod_add_ediv_mul b 2).symm + (xc k) * (Int.emod_add_ediv_mul c 2).symm +
      (xd k) * (Int.emod_add_ediv_mul d 2).symm
  rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2] at e
  omega

/-- 2-adic normalization of a nonzero dependency. -/
theorem normalize {xa xb xc xd : Fin 3 → ℤ} : ∀ (n : ℕ) (a b c d : ℤ),
    a.natAbs + b.natAbs + c.natAbs + d.natAbs = n → ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    (∀ k, a * xa k + b * xb k + c * xc k + d * xd k = 0) → a + b + c + d = 0 →
    ∃ a' b' c' d' : ℤ, (∀ k, a' * xa k + b' * xb k + c' * xc k + d' * xd k = 0) ∧
      a' + b' + c' + d' = 0 ∧ ¬(2 ∣ a' ∧ 2 ∣ b' ∧ 2 ∣ c' ∧ 2 ∣ d') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn hnz h hs
    by_cases he : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d
    · obtain ⟨⟨a1, rfl⟩, ⟨b1, rfl⟩, ⟨c1, rfl⟩, ⟨d1, rfl⟩⟩ := he
      refine ih (a1.natAbs + b1.natAbs + c1.natAbs + d1.natAbs) (by omega) a1 b1 c1 d1 rfl
        (by omega) (fun k => ?_) (by omega)
      have := h k; ring_nf at this ⊢; omega
    · exact ⟨a, b, c, d, h, hs, he⟩

/-- Window membership. -/
def Wn (p q r L D : ℕ) (e : Fin 3 → ℕ) : Prop := L ≤ ev p q r e ∧ ev p q r e ≤ L + D

/-- Core of the rank ≤ 2 case: the coefficient `α` of `A` has maximal absolute value. -/
theorem core {p q r L D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hL : (D+1)^2 < L) {A B C E : Fin 3 → ℕ}
    (hA : Wn p q r L D A) (hB : Wn p q r L D B) (hC : Wn p q r L D C) (hE : Wn p q r L D E)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAE : A ≠ E) (hBC : B ≠ C) (hBE : B ≠ E) (hCE : C ≠ E)
    {α β γ δ : ℤ} (hα : 0 < α) (hβ : β.natAbs ≤ α.natAbs) (hγ : γ.natAbs ≤ α.natAbs)
    (hδ : δ.natAbs ≤ α.natAbs) (hs : α + β + γ + δ = 0)
    (h : ∀ k, α * (A k : ℤ) + β * (B k : ℤ) + γ * (C k : ℤ) + δ * (E k : ℤ) = 0)
    (hodd : ¬(2 ∣ α ∧ 2 ∣ β ∧ 2 ∣ γ ∧ 2 ∣ δ)) : False := by
  have hLD : D * D < L := by nlinarith
  have mid : ∀ {X Y : Fin 3 → ℕ}, Wn p q r L D X → Wn p q r L D Y → X ≠ Y →
      Cg (fun k => (X k : ℤ)) (fun k => (Y k : ℤ)) → False := by
    intro X Y hX hY hne hc
    exact mid_contra hp hq hr hpq hpr hqr hLD hX hY hne (fun k => by
      have := hc k; try simp only at this
      omega)
  -- Step 1: parities distinct, so all coefficients odd and the sum is even
  have hev : ∀ k, ((A k : ℤ) + B k + C k + E k) % 2 = 0 := by
    rcases par4 h hs hodd with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact (mid hA hB hAB h1).elim
    · exact (mid hA hC hAC h1).elim
    · exact (mid hA hE hAE h1).elim
    · exact (mid hB hC hBC h1).elim
    · exact (mid hB hE hBE h1).elim
    · exact (mid hC hE hCE h1).elim
    · exact odd_sum h h1
  -- Step 2: the point W
  set Wz : Fin 3 → ℤ := fun k => ((A k : ℤ) + B k + C k + E k) / 2 - A k with hWz
  have h2W : ∀ k, 2 * Wz k = (B k : ℤ) + C k + E k - A k := by
    intro k; have := hev k; simp only [hWz]; omega
  have hid : ∀ k, 2 * α * Wz k = (α + β) * B k + (α + γ) * C k + (α + δ) * E k := by
    intro k; linear_combination α * h2W k - h k
  have hwb : 0 ≤ α + β := by omega
  have hwc : 0 ≤ α + γ := by omega
  have hwd : 0 ≤ α + δ := by omega
  have hW0 : ∀ k, 0 ≤ Wz k := by
    intro k
    have h1 : 0 ≤ (α + β) * B k + (α + γ) * C k + (α + δ) * E k := by positivity
    have : 0 ≤ 2 * α * Wz k := by rw [hid k]; exact h1
    by_contra hc; push Not at hc; nlinarith
  set W : Fin 3 → ℕ := fun k => (Wz k).toNat with hWdef
  have hWc : ∀ k, (W k : ℤ) = Wz k := fun k => Int.toNat_of_nonneg (hW0 k)
  obtain ⟨na, hna⟩ : ∃ n : ℕ, α = n := ⟨α.toNat, (Int.toNat_of_nonneg hα.le).symm⟩
  obtain ⟨nb, hnb⟩ : ∃ n : ℕ, α + β = n := ⟨(α+β).toNat, (Int.toNat_of_nonneg hwb).symm⟩
  obtain ⟨nc, hnc⟩ : ∃ n : ℕ, α + γ = n := ⟨(α+γ).toNat, (Int.toNat_of_nonneg hwc).symm⟩
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, α + δ = n := ⟨(α+δ).toNat, (Int.toNat_of_nonneg hwd).symm⟩
  have hsum : nb + nc + nd = 2 * na := by omega
  have hna0 : 0 < 2 * na := by omega
  have hvec : (2 * na) • W = nb • B + nc • C + nd • E := by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have := hid k
    rw [hnb, hnc, hnd, hna, ← hWc k] at this
    have h' : ((2 * na * W k : ℕ) : ℤ) = ((nb * B k + nc * C k + nd * E k : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h'
  have hnum : ev p q r W ^ (2 * na) =
      ev p q r B ^ nb * ev p q r C ^ nc * ev p q r E ^ nd := by
    rw [← ev_smul, hvec, ev_add, ev_add, ev_smul, ev_smul, ev_smul]
  have hWw : Wn p q r L D W := by
    constructor
    · by_contra hc; push Not at hc
      have h1 : ev p q r W ^ (2 * na) < L ^ (2 * na) := Nat.pow_lt_pow_left hc (by omega)
      have h2 : L ^ (2 * na) ≤ ev p q r B ^ nb * ev p q r C ^ nc * ev p q r E ^ nd := by
        rw [← hsum, pow_add, pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hB.1 _)
          (Nat.pow_le_pow_left hC.1 _)) (Nat.pow_le_pow_left hE.1 _)
      omega
    · by_contra hc; push Not at hc
      have h1 : (L + D) ^ (2 * na) < ev p q r W ^ (2 * na) := Nat.pow_lt_pow_left hc (by omega)
      have h2 : ev p q r B ^ nb * ev p q r C ^ nc * ev p q r E ^ nd ≤ (L + D) ^ (2 * na) := by
        rw [← hsum, pow_add, pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hB.2 _)
          (Nat.pow_le_pow_left hC.2 _)) (Nat.pow_le_pow_left hE.2 _)
      omega
  -- Step 3: W is one of the four points
  have eqor : ∀ {X : Fin 3 → ℕ}, Wn p q r L D X →
      Cg (fun k => (W k : ℤ)) (fun k => (X k : ℤ)) → W = X := by
    intro X hX hc
    by_contra hne; exact mid hWw hX hne hc
  have hdep : ∀ k, (2 * α) * (W k : ℤ) + (-(α + β)) * B k + (-(α + γ)) * C k +
      (-(α + δ)) * E k = 0 := by
    intro k; rw [hWc k]; linear_combination hid k
  obtain ⟨a', b', c', d', h', hs', hodd'⟩ := normalize _ _ _ _ _ rfl (by omega) hdep (by omega)
  have hW4 : W = A ∨ W = B ∨ W = C ∨ W = E := by
    rcases par4 h' hs' hodd' with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl (eqor hB h1))
    · exact Or.inr (Or.inr (Or.inl (eqor hC h1)))
    · exact Or.inr (Or.inr (Or.inr (eqor hE h1)))
    · exact (mid hB hC hBC h1).elim
    · exact (mid hB hE hBE h1).elim
    · exact (mid hC hE hCE h1).elim
    · have h2 := odd_sum h' h1
      refine Or.inl (eqor hA (fun k => ?_))
      have h5 := h2 k; have := hev k; try simp only at h5 ⊢
      omega
  -- Step 4: centroid or rectangle
  have hne : ∀ {X Y : Fin 3 → ℕ}, X ≠ Y → ev p q r X ≠ ev p q r Y :=
    fun hXY h => hXY (ev_inj hp hq hr hpq hpr hqr h)
  rcases hW4 with hW | hW | hW | hW
  · have h3 : 3 • A = B + C + E := by
      funext k; have := h2W k; rw [← hWc k, hW] at this
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; omega
    have : ev p q r A ^ 3 = ev p q r B * ev p q r C * ev p q r E := by
      rw [← ev_smul, h3, ev_add, ev_add]
    exact no_cube hL hA.1 hB.1 hC.1 hE.1 hA.2 hB.2 hC.2 hE.2 (hne hAB) (hne hAC) (hne hAE)
      (hne hBC) this
  · have h3 : A + B = C + E := by
      funext k; have := h2W k; rw [← hWc k, hW] at this
      simp only [Pi.add_apply]; omega
    have : ev p q r A * ev p q r B = ev p q r C * ev p q r E := by
      rw [← ev_add, h3, ev_add]
    exact no_rect hLD hA.1 hB.1 hC.1 hE.1 hA.2 hB.2 hC.2 hE.2 (hne hAC) (hne hAE) (hne hBC)
      (hne hBE) this
  · have h3 : A + C = B + E := by
      funext k; have := h2W k; rw [← hWc k, hW] at this
      simp only [Pi.add_apply]; omega
    have : ev p q r A * ev p q r C = ev p q r B * ev p q r E := by
      rw [← ev_add, h3, ev_add]
    exact no_rect hLD hA.1 hC.1 hB.1 hE.1 hA.2 hC.2 hB.2 hE.2 (hne hAB) (hne hAE)
      (hne hBC).symm (hne hCE) this
  · have h3 : A + E = B + C := by
      funext k; have := h2W k; rw [← hWc k, hW] at this
      simp only [Pi.add_apply]; omega
    have : ev p q r A * ev p q r E = ev p q r B * ev p q r C := by
      rw [← ev_add, h3, ev_add]
    exact no_rect hLD hA.1 hE.1 hB.1 hC.1 hA.2 hE.2 hB.2 hC.2 (hne hAB) (hne hAC)
      (hne hBE).symm (hne hCE).symm this

/-- Hrank2 with an explicit affine dependency (any nonzero integer coefficients). -/
theorem rank2_dep {p q r L D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hL : (D+1)^2 < L) {A B C E : Fin 3 → ℕ}
    (hA : Wn p q r L D A) (hB : Wn p q r L D B) (hC : Wn p q r L D C) (hE : Wn p q r L D E)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAE : A ≠ E) (hBC : B ≠ C) (hBE : B ≠ E) (hCE : C ≠ E)
    {a b c d : ℤ} (hnz : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (hs : a + b + c + d = 0)
    (h : ∀ k, a * (A k : ℤ) + b * (B k : ℤ) + c * (C k : ℤ) + d * (E k : ℤ) = 0) : False := by
  obtain ⟨a, b, c, d, h, hs, hodd⟩ := normalize _ a b c d rfl hnz h hs
  have K := @core p q r L D hp hq hr hpq hpr hqr hL
  have hmax : (b.natAbs ≤ a.natAbs ∧ c.natAbs ≤ a.natAbs ∧ d.natAbs ≤ a.natAbs) ∨
      (a.natAbs ≤ b.natAbs ∧ c.natAbs ≤ b.natAbs ∧ d.natAbs ≤ b.natAbs) ∨
      (a.natAbs ≤ c.natAbs ∧ b.natAbs ≤ c.natAbs ∧ d.natAbs ≤ c.natAbs) ∨
      (a.natAbs ≤ d.natAbs ∧ b.natAbs ≤ d.natAbs ∧ c.natAbs ≤ d.natAbs) := by omega
  rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · exact K hA hB hC hE hAB hAC hAE hBC hBE hCE (α := -a) (β := -b) (γ := -c) (δ := -d)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun k => by linear_combination -(h k)) (by omega)
    · omega
    · exact K hA hB hC hE hAB hAC hAE hBC hBE hCE ha h1 h2 h3 hs h hodd
  · rcases lt_trichotomy b 0 with ha | ha | ha
    · exact K hB hA hC hE hAB.symm hBC hBE hAC hAE hCE (α := -b) (β := -a) (γ := -c) (δ := -d)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun k => by linear_combination -(h k)) (by omega)
    · omega
    · exact K hB hA hC hE hAB.symm hBC hBE hAC hAE hCE (α := b) (β := a) (γ := c) (δ := d)
        ha h1 h2 h3 (by omega) (fun k => by linear_combination h k) (by omega)
  · rcases lt_trichotomy c 0 with ha | ha | ha
    · exact K hC hA hB hE hAC.symm hBC.symm hCE hAB hAE hBE (α := -c) (β := -a) (γ := -b)
        (δ := -d) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun k => by linear_combination -(h k)) (by omega)
    · omega
    · exact K hC hA hB hE hAC.symm hBC.symm hCE hAB hAE hBE (α := c) (β := a) (γ := b) (δ := d)
        ha h1 h2 h3 (by omega) (fun k => by linear_combination h k) (by omega)
  · rcases lt_trichotomy d 0 with ha | ha | ha
    · exact K hE hA hB hC hAE.symm hBE.symm hCE.symm hAB hAC hBC (α := -d) (β := -a)
        (γ := -b) (δ := -c) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun k => by linear_combination -(h k)) (by omega)
    · omega
    · exact K hE hA hB hC hAE.symm hBE.symm hCE.symm hAB hAC hBC (α := d) (β := a) (γ := b)
        (δ := c) ha h1 h2 h3 (by omega) (fun k => by linear_combination h k) (by omega)

/-- **Hrank2** (exponent-vector form): four distinct exponent vectors whose P-units lie in a window
`[L, L+D]` with `(D+1)^2 < L`, and whose difference matrix is singular, are impossible. -/
theorem hrank2_vec {p q r L D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hL : (D+1)^2 < L) {A B C E : Fin 3 → ℕ}
    (hA : Wn p q r L D A) (hB : Wn p q r L D B) (hC : Wn p q r L D C) (hE : Wn p q r L D E)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAE : A ≠ E) (hBC : B ≠ C) (hBE : B ≠ E) (hCE : C ≠ E)
    (hdet : (Matrix.of fun i k : Fin 3 => ((![B, C, E] i k : ℕ) : ℤ) - (A k : ℤ)).det = 0) :
    False := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hk : ∀ k, v 0 * ((B k : ℤ) - A k) + v 1 * ((C k : ℤ) - A k) + v 2 * ((E k : ℤ) - A k) = 0 := by
    intro k
    have := congrFun hv k
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  refine rank2_dep hp hq hr hpq hpr hqr hL hA hB hC hE hAB hAC hAE hBC hBE hCE
    (a := -(v 0 + v 1 + v 2)) (b := v 0) (c := v 1) (d := v 2) ?_ (by ring)
    (fun k => by linear_combination hk k)
  rintro ⟨-, h0, h1, h2⟩
  exact hv0 (funext fun i => by fin_cases i <;> simp [h0, h1, h2])

/-- Exponent vector of a P-unit. -/
def fac (p q r x : ℕ) : Fin 3 → ℕ := ![x.factorization p, x.factorization q, x.factorization r]

theorem ev_fac {p q r x : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hx0 : x ≠ 0)
    (hxP : x.primeFactors ⊆ {p,q,r}) : ev p q r (fac p q r x) = x := by
  simp only [ev, fac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
  rw [Finsupp.prod, Nat.support_factorization, Finset.prod_subset hxP (fun y _ hy => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hy
      rw [hy, pow_zero]),
    Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
    Finset.prod_singleton, mul_assoc]

/-- **Hrank2** (number form, as used for H1): four distinct P-units in a window `[L, L+D]` with
`(D+1)^2 < L` whose exponent vectors are affinely dependent (singular difference matrix). -/
theorem hrank2 {p q r L D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hL : (D+1)^2 < L) {x y z w : ℕ}
    (hx : x ≠ 0 ∧ x.primeFactors ⊆ {p,q,r} ∧ L ≤ x ∧ x ≤ L + D)
    (hy : y ≠ 0 ∧ y.primeFactors ⊆ {p,q,r} ∧ L ≤ y ∧ y ≤ L + D)
    (hz : z ≠ 0 ∧ z.primeFactors ⊆ {p,q,r} ∧ L ≤ z ∧ z ≤ L + D)
    (hw : w ≠ 0 ∧ w.primeFactors ⊆ {p,q,r} ∧ L ≤ w ∧ w ≤ L + D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hdet : (Matrix.of fun i k : Fin 3 =>
      ((![fac p q r y, fac p q r z, fac p q r w] i k : ℕ) : ℤ) - (fac p q r x k : ℤ)).det = 0) :
    False := by
  have e : ∀ {v : ℕ}, v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ L ≤ v ∧ v ≤ L + D →
      ev p q r (fac p q r v) = v := fun h => ev_fac hpq hpr hqr h.1 h.2.1
  have win : ∀ {v : ℕ}, v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ L ≤ v ∧ v ≤ L + D →
      Wn p q r L D (fac p q r v) := fun h => by rw [Wn, e h]; exact h.2.2
  have ne : ∀ {u v : ℕ}, u ≠ 0 ∧ u.primeFactors ⊆ {p,q,r} ∧ L ≤ u ∧ u ≤ L + D →
      v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ L ≤ v ∧ v ≤ L + D → u ≠ v →
      fac p q r u ≠ fac p q r v := fun hu hv huv h => huv (by rw [← e hu, ← e hv, h])
  exact hrank2_vec hp hq hr hpq hpr hqr hL (win hx) (win hy) (win hz) (win hw)
    (ne hx hy hxy) (ne hx hz hxz) (ne hx hw hxw) (ne hy hz hyz) (ne hy hw hyw) (ne hz hw hzw) hdet

end E375R

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 5: final assembly.
H1 follows from `Hrank3` (the rank-3 bound, stated below to match rank3/PLAN.md) together with
the kernel-verified modules E375Finite (finite_check), E375Structure (structure_lemma),
E375Lemma1 and E375Rank2 (hrank2).
STATUS: KERNEL-VERIFIED; `Hrank3` is proved below as `E375R3.hrank3_proof` (checked against a local copy of
`def H1`, StubH1.lean; see tools/chk.sh). -/

namespace E375H1

open Finset

/-- Exponent difference `v_t(u) - v_t(v)`. -/
def dx (u v t : ℕ) : ℤ := (u.factorization t : ℤ) - (v.factorization t : ℤ)

/-- `det F`, with rows `e(y_i) - e(x)` and columns `p, q, r` (expanded along the first row). -/
def detF (p q r x y₁ y₂ y₃ : ℕ) : ℤ :=
  dx y₁ x p * (dx y₂ x q * dx y₃ x r - dx y₂ x r * dx y₃ x q)
  - dx y₁ x q * (dx y₂ x p * dx y₃ x r - dx y₂ x r * dx y₃ x p)
  + dx y₁ x r * (dx y₂ x p * dx y₃ x q - dx y₂ x q * dx y₃ x p)

/-- **Hrank3** (Case B of PROOF.md; rank3/PLAN.md 'Goal (Hrank3)'): in the configuration produced by
`E375.structure_lemma`, if `det F ≠ 0` then `(p,q,r,D)` lies in the table of `E375F.finite_check`. -/
def Hrank3 : Prop :=
  ∀ (p q r m D x y₁ y₂ y₃ : ℕ), p.Prime → q.Prime → r.Prime → p < q → q < r → r ≤ D →
    (D+1)^2 < m →
    (∀ v ∈ ({x, y₁, y₂, y₃} : Finset ℕ), v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D) →
    x ≠ y₁ → x ≠ y₂ → x ≠ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
    x = p^(x.factorization p) * q^(x.factorization q) * r^(x.factorization r) →
    p^(x.factorization p) ≤ D → q^(x.factorization q) ≤ D → r^(x.factorization r) ≤ D →
    0 < x.factorization p → 0 < x.factorization q → 0 < x.factorization r →
    (x.factorization p < y₁.factorization p ∧ y₁.factorization q < x.factorization q ∧
      y₁.factorization r < x.factorization r ∧ D < p^(y₁.factorization p - x.factorization p)) →
    (x.factorization q < y₂.factorization q ∧ y₂.factorization p < x.factorization p ∧
      y₂.factorization r < x.factorization r ∧ D < q^(y₂.factorization q - x.factorization q)) →
    (x.factorization r < y₃.factorization r ∧ y₃.factorization p < x.factorization p ∧
      y₃.factorization q < x.factorization q ∧ D < r^(y₃.factorization r - x.factorization r)) →
    detF p q r x y₁ y₂ y₃ ≠ 0 →
    (p = 2 ∧ q = 3 ∧ r = 5 ∧ D ≤ 60) ∨ (p = 2 ∧ q = 3 ∧ r = 7 ∧ D ≤ 40) ∨
      (p = 2 ∧ q = 3 ∧ r = 11 ∧ D ≤ 25) ∨ (p = 2 ∧ q = 3 ∧ r = 13 ∧ D ≤ 20) ∨
      (p = 2 ∧ q = 5 ∧ r = 7 ∧ D ≤ 15)

theorem detF_eq (p q r x y₁ y₂ y₃ : ℕ) :
    (Matrix.of fun i k : Fin 3 => ((![E375R.fac p q r y₁, E375R.fac p q r y₂, E375R.fac p q r y₃] i k
      : ℕ) : ℤ) - (E375R.fac p q r x k : ℤ)).det = detF p q r x y₁ y₂ y₃ := by
  rw [Matrix.det_fin_three]
  simp [detF, dx, E375R.fac]
  ring

/-- Every member is at most `D^3 + D` (the unassigned member is `≤ D^3` and the window has
diameter `D`). -/
theorem members_le {p q r m D x : ℕ} {S : Finset ℕ} (hS : E375.Win p q r m D S) (hx : x ∈ S)
    (hxe : x = p^(x.factorization p) * q^(x.factorization q) * r^(x.factorization r))
    (ha : p^(x.factorization p) ≤ D) (hb : q^(x.factorization q) ≤ D)
    (hc : r^(x.factorization r) ≤ D) : ∀ v ∈ S, v ≤ D^3 + D := by
  intro v hv
  have h1 : x ≤ D^3 := by
    rw [hxe, pow_three, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have := (hS x hx).2.2.1
  have := (hS v hv).2.2.2
  omega

/-- A three-element set of naturals, listed in increasing order. -/
theorem order3 {P : Finset ℕ} (h : P.card = 3) : ∃ p q r, p < q ∧ q < r ∧ P = {p, q, r} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | omega
    | exact ⟨a, b, c, by omega, by omega, rfl⟩
    | exact ⟨a, c, b, by omega, by omega, Finset.ext fun _ => by simp only [mem_insert, mem_singleton]; tauto⟩
    | exact ⟨b, a, c, by omega, by omega, Finset.ext fun _ => by simp only [mem_insert, mem_singleton]; tauto⟩
    | exact ⟨b, c, a, by omega, by omega, Finset.ext fun _ => by simp only [mem_insert, mem_singleton]; tauto⟩
    | exact ⟨c, a, b, by omega, by omega, Finset.ext fun _ => by simp only [mem_insert, mem_singleton]; tauto⟩
    | exact ⟨c, b, a, by omega, by omega, Finset.ext fun _ => by simp only [mem_insert, mem_singleton]; tauto⟩

/-- **H1 from Hrank3.** -/
theorem h1_of_rank3 (h3 : Hrank3) : OMA.R_Erdos375_erdos_375_R1_H2_R1.H1 := by
  classical
  intro n hn k hk hlcm hcomp a D hD P hP3 hPp anchor
  obtain ⟨p, q, r, hpq, hqr, rfl⟩ := order3 hP3
  rw [hP3]
  obtain ⟨hp, -⟩ := hPp p (by simp)
  obtain ⟨hq, -⟩ := hPp q (by simp)
  obtain ⟨hr, hrD⟩ := hPp r (by simp)
  have hpq' : p ≠ q := by omega
  have hpr' : p ≠ r := by omega
  have hqr' : q ≠ r := by omega
  set m := n + a + 1 with hmdef
  set F := (Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ {p,q,r})
  set T := F.image (fun j => n + j + 1)
  have hinj : Function.Injective (fun j : ℕ => n + j + 1) := fun i j h => by simp only at h; omega
  have hFT : F.card = T.card := (card_image_of_injective _ hinj).symm
  rw [hFT]
  have hW : E375.Win p q r m D T := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    obtain ⟨hj3, hj4⟩ := mem_Icc.mp hj1
    exact ⟨by omega, hj2, by omega, by omega⟩
  have hkD : D + 1 ≤ k := by omega
  have hm : (D+1)^2 < m := by
    have := Nat.mul_le_mul hkD hkD
    rw [sq]; omega
  have hD1 : 1 ≤ D := le_trans hr.two_le hrD |>.trans' (by norm_num)
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, y₃, hy₃, h01, h02, h03, h12, h13, h23, hxe, ha, hb, hcc,
    ha0, hb0, hc0, hd1, hd2, hd3⟩ :=
    E375.structure_lemma hW hm hD1 hp hq hr hpq' hpr' hqr' (by omega)
  by_cases hdet : detF p q r x y₁ y₂ y₃ = 0
  · exact E375R.hrank2 hp hq hr hpq' hpr' hqr' hm (hW x hx) (hW y₁ hy₁) (hW y₂ hy₂) (hW y₃ hy₃)
      h01 h02 h03 h12 h13 h23 (by rw [detF_eq]; exact hdet)
  · have hsub : ∀ v ∈ ({x, y₁, y₂, y₃} : Finset ℕ),
        v ≠ 0 ∧ v.primeFactors ⊆ {p,q,r} ∧ m ≤ v ∧ v ≤ m + D := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hW _ hx
      · exact hW _ hy₁
      · exact hW _ hy₂
      · exact hW _ hy₃
    have hT := h3 p q r m D x y₁ y₂ y₃ hp hq hr hpq hqr hrD hm hsub h01 h02 h03 h12 h13 h23
      hxe ha hb hcc ha0 hb0 hc0 hd1 hd2 hd3 hdet
    have hle := members_le hW hx hxe ha hb hcc
    have := E375F.finite_check hT hrD hm (S := T) (fun v hv => ⟨(hW v hv).1, (hW v hv).2.1,
      (hW v hv).2.2.1, (hW v hv).2.2.2, hle v hv⟩)
    omega

end E375H1

/-! Erdos375.erdos_375.R1.H2.R1.H1 -- module 6: the rank-3 case (Case B of PROOF.md), single file.
Proves `E375H1.Hrank3` (needs E375H1.lean before it; check with
`tools/chk.sh <E375H1 deps...> E375H1.lean rank3/E375Rank3.lean`). Generated from
rank3/Rank3Analytic.lean + rank3/Rank3Core.lean (see rank3/PLAN.md).
STATUS: KERNEL-VERIFIED (axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide). -/

/-! Erdos375.erdos_375.R1.H2.R1.H1, rank-3 case (Case B of PROOF.md), part 1: analysis and numerics.
Real Cramer core, x-elimination and D-monotonicity without calculus (sqrt substitution),
rigorous log interval certificates (series bound from Mathlib, log 2 to 1e-10), and the case split
`table_of_bound`. See PLAN.md. -/

namespace E375R3

open Real Finset

theorem log_two_near : |log 2 - 287209 / 414355| ≤ 1 / 10 ^ 10 := by
  suffices |log 2 - 287209 / 414355| ≤ 1 / 17179869184 + (1 / 10 ^ 10 - 1 / 2 ^ 34) by
    norm_num1 at *
    assumption
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 34
  rw [t] at z
  norm_num1 at z
  rw [one_div (2 : ℝ), log_inv, ← sub_eq_add_neg, _root_.abs_sub_comm] at z
  apply le_trans (_root_.abs_sub_le _ _ _) (add_le_add z _)
  norm_num

theorem log_two_gt : 0.6931471803 < log 2 :=
  lt_of_lt_of_le (by norm_num1) (sub_le_comm.1 (abs_sub_le_iff.1 log_two_near).2)

theorem log_two_lt : log 2 < 0.6931471808 :=
  lt_of_le_of_lt (sub_le_iff_le_add.1 (abs_sub_le_iff.1 log_two_near).1) (by norm_num)

theorem log_nat_bounds {N k : ℕ} (n : ℕ) {x : ℝ} (hN : (N:ℝ) = 2^k * (1-x)) (hx : |x| < 1) :
    |log N - (k * log 2 - ∑ i ∈ range n, x^(i+1)/(i+1))| ≤ |x|^(n+1)/(1-|x|) := by
  have h1 : 0 < 1 - x := by linarith [le_abs_self x]
  have hl : log N = k * log 2 + log (1-x) := by
    rw [hN, log_mul (by positivity) h1.ne', log_pow]
  have z := Real.abs_log_sub_add_sum_range_le hx n
  rw [hl]
  convert z using 2; ring

theorem sq_trick {K c z : ℝ} (hc : 0 ≤ c) (hK : 2*c ≤ K) (hz : 1 ≤ z) :
    (K + c * log z)^2 ≤ K^2 * z := by
  set y := √z with hy
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.mpr hz
  have hyz : y^2 = z := Real.sq_sqrt (by linarith)
  have hlog : log z ≤ 2*(y-1) := by
    have h1 : log y ≤ y - 1 := log_le_sub_one_of_pos (by linarith)
    have h2 : log y = log z / 2 := Real.log_sqrt (by linarith)
    linarith
  have hl0 : 0 ≤ log z := log_nonneg hz
  have hK0 : 0 ≤ K := by linarith
  have h3 : K + c * log z ≤ K * y := by nlinarith [mul_le_mul_of_nonneg_left hlog hc]
  have h4 : 0 ≤ K + c * log z := by positivity
  calc (K + c * log z)^2 ≤ (K*y)^2 := pow_le_pow_left₀ h4 h3 2
    _ = K^2 * z := by rw [mul_pow, hyz]

/-- `B(D)` of PROOF.md. -/
noncomputable def Bf (D : ℝ) : ℝ := 10/9 * (log (D^2+3*D+2) + 3/D)^2 * D / (D^2+2*D+2)
/-- Monotone surrogate. -/
noncomputable def Gf (D : ℝ) : ℝ := 10/9 * (2 * log (D+2) + 3/D)^2 / (D+2)

theorem B_le_G {D : ℝ} (hD : 0 < D) : Bf D ≤ Gf D := by
  have h1 : log (D^2+3*D+2) ≤ 2 * log (D+2) := by
    have e : 2 * log (D+2) = log ((D+2)^2) := by rw [log_pow]; norm_num
    rw [e]; exact log_le_log (by positivity) (by nlinarith)
  have h0 : 0 ≤ log (D^2+3*D+2) := log_nonneg (by nlinarith)
  have h3 : D / (D^2+2*D+2) ≤ (D+2)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; nlinarith
  have h4 : 0 ≤ D / (D^2+2*D+2) := by positivity
  have h5 : 0 ≤ log (D^2+3*D+2) + 3/D := by positivity
  calc Bf D = 10/9 * (log (D^2+3*D+2) + 3/D)^2 * (D / (D^2+2*D+2)) := by unfold Bf; ring
    _ ≤ 10/9 * (2 * log (D+2) + 3/D)^2 * (D+2)⁻¹ := by gcongr
    _ = Gf D := by unfold Gf; ring

theorem G_mono {Dt D : ℝ} (h0 : 0 < Dt) (hD : Dt ≤ D) (hK : 4 ≤ 2*log (Dt+2) + 3/Dt) :
    Gf D ≤ Gf Dt := by
  unfold Gf
  set K := 2*log (Dt+2) + 3/Dt
  set z := (D+2)/(Dt+2) with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ (by linarith)]; linarith
  have hlog : log (D+2) = log (Dt+2) + log z := by
    rw [hz, log_div (by linarith) (by linarith)]; ring
  have h3 : 3/D ≤ 3/Dt := div_le_div_of_nonneg_left (by norm_num) h0 hD
  have hl0 : 0 ≤ log (D+2) := log_nonneg (by linarith)
  have hY : 0 ≤ 2 * log (D+2) + 3/D := by
    have : 0 ≤ 3/D := div_nonneg (by norm_num) (by linarith)
    linarith
  have h1 : (2 * log (D+2) + 3/D)^2 ≤ (K + 2 * log z)^2 :=
    pow_le_pow_left₀ hY (by rw [hlog]; linarith) 2
  have h2 := sq_trick (K := K) (c := 2) (z := z) (by norm_num) (by linarith) hz1
  have hDz : D + 2 = (Dt+2) * z := by rw [hz]; field_simp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  calc 10/9 * (2 * log (D+2) + 3/D)^2 * (Dt+2) ≤ 10/9 * (K^2 * z) * (Dt+2) := by
        gcongr; exact h1.trans h2
    _ = 10/9 * K^2 * (D+2) := by rw [hDz]; ring

theorem x_elim {D x : ℝ} (hD : 2 ≤ D) (hx : D^2+2*D+2 ≤ x) (hK : 2 ≤ log (D^2+3*D+2) + 3/D) :
    10/9 * (log x + 3/D)^2 * (D / max (x - D) (D^2+2*D+2)) ≤ Bf D := by
  unfold Bf
  have hD0 : 0 < D := by linarith
  have hM : 0 < D^2+2*D+2 := by positivity
  rcases le_total x (D^2+3*D+2) with h | h
  · have h1 : log x ≤ log (D^2+3*D+2) := log_le_log (by linarith) h
    have h0 : 0 ≤ log x := log_nonneg (by nlinarith)
    have h2 : D / max (x - D) (D^2+2*D+2) ≤ D / (D^2+2*D+2) :=
      div_le_div_of_nonneg_left hD0.le hM (le_max_right _ _)
    have h3 : (log x + 3/D)^2 ≤ (log (D^2+3*D+2) + 3/D)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc 10/9 * (log x + 3/D)^2 * (D / max (x - D) (D^2+2*D+2))
        ≤ 10/9 * (log (D^2+3*D+2) + 3/D)^2 * (D / (D^2+2*D+2)) := by gcongr
      _ = _ := by ring
  · set x1 := D^2+3*D+2
    set K := log x1 + 3/D
    set z := x / x1 with hz
    have hx1 : 0 < x1 := by positivity
    have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hx1]; linarith
    have hlog : log x = log x1 + log z := by
      rw [hz, log_div (by linarith) (by linarith)]; ring
    have h2 := sq_trick (K := K) (c := 1) (z := z) (by norm_num) (by linarith) hz1
    rw [one_mul] at h2
    have e : log x + 3/D = K + log z := by rw [hlog]; ring
    rw [e]
    have hxD : (D^2+2*D+2) * z ≤ x - D := by
      rw [hz, mul_div_assoc', div_le_iff₀ hx1]; nlinarith
    have h4 : D / max (x - D) (D^2+2*D+2) ≤ D / ((D^2+2*D+2) * z) :=
      div_le_div_of_nonneg_left hD0.le (by positivity) (hxD.trans (le_max_left _ _))
    have hz0 : 0 < z := by linarith
    calc 10/9 * (K + log z)^2 * (D / max (x - D) (D^2+2*D+2))
        ≤ 10/9 * (K^2 * z) * (D / ((D^2+2*D+2) * z)) := by gcongr
      _ = 10/9 * K^2 * D / (D^2+2*D+2) := by field_simp

theorem lo3 : 1.09861228 ≤ log 3 := by
  have h := log_nat_bounds (N := 3) (k := 2) 16 (x := (1/4)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (1/4))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (1/4))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem lo5 : 1.60943791 ≤ log 5 := by
  have h := log_nat_bounds (N := 5) (k := 2) 16 (x := (-1/4)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-1/4):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-1/4):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem lo7 : 1.94591014 ≤ log 7 := by
  have h := log_nat_bounds (N := 7) (k := 3) 11 (x := (1/8)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (1/8))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (1/8))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem lo11 : 2.39789527 ≤ log 11 := by
  have h := log_nat_bounds (N := 11) (k := 3) 23 (x := (-3/8)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-3/8):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-3/8):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem lo13 : 2.56494935 ≤ log 13 := by
  have h := log_nat_bounds (N := 13) (k := 4) 13 (x := (3/16)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (3/16))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (3/16))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem lo17 : 2.83321334 ≤ log 17 := by
  have h := log_nat_bounds (N := 17) (k := 4) 8 (x := (-1/16)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-1/16):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-1/16):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1, log_two_gt]

theorem hi63 : log 63 ≤ 4.14313473 := by
  have h := log_nat_bounds (N := 63) (k := 6) 5 (x := (1/64)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (1/64))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (1/64))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi44 : log 44 ≤ 3.78418964 := by
  have h := log_nat_bounds (N := 44) (k := 5) 23 (x := (-3/8)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-3/8):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-3/8):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi28 : log 28 ≤ 3.33220452 := by
  have h := log_nat_bounds (N := 28) (k := 5) 11 (x := (1/8)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (1/8))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (1/8))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi24 : log 24 ≤ 3.17805384 := by
  have h := log_nat_bounds (N := 24) (k := 5) 16 (x := (1/4)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (1/4))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (1/4))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi19 : log 19 ≤ 2.94443899 := by
  have h := log_nat_bounds (N := 19) (k := 4) 13 (x := (-3/16)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-3/16):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-3/16):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi13 : log 13 ≤ 2.56494936 := by
  have h := log_nat_bounds (N := 13) (k := 4) 13 (x := (3/16)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (3/16))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (3/16))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi9 : log 9 ≤ 2.19722458 := by
  have h := log_nat_bounds (N := 9) (k := 3) 11 (x := (-1/8)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-1/8):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-1/8):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi1806 : log 1806 ≤ 7.49886974 := by
  have h := log_nat_bounds (N := 1806) (k := 11) 10 (x := (121/1024)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (121/1024))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (121/1024))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi506 : log 506 ≤ 6.22653668 := by
  have h := log_nat_bounds (N := 506) (k := 9) 5 (x := (3/256)) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < (3/256))]; norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < (3/256))] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem hi306 : log 306 ≤ 5.72358511 := by
  have h := log_nat_bounds (N := 306) (k := 8) 14 (x := (-25/128)) (by norm_num) (by rw [abs_of_neg (by norm_num : ((-25/128):ℝ) < 0)]; norm_num)
  rw [abs_of_neg (by norm_num : ((-25/128):ℝ) < 0)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2, log_two_lt]

theorem G61_235 : Gf 61 < log 2 * log 3 * log 5 := by
  rw [Gf, show (61:ℝ) + 2 = 63 by norm_num]
  have h1 := hi63
  have l0 : 0 ≤ log (63:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo5
  calc 10/9 * (2 * log 63 + 3/61)^2 / 63 ≤ 10/9 * (2 * 4.14313473 + 3/61)^2 / 63 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 1.60943791 := by norm_num
    _ ≤ log 2 * log 3 * log 5 := by gcongr

theorem G42_237 : Gf 42 < log 2 * log 3 * log 7 := by
  rw [Gf, show (42:ℝ) + 2 = 44 by norm_num]
  have h1 := hi44
  have l0 : 0 ≤ log (44:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo7
  calc 10/9 * (2 * log 44 + 3/42)^2 / 44 ≤ 10/9 * (2 * 3.78418964 + 3/42)^2 / 44 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 1.94591014 := by norm_num
    _ ≤ log 2 * log 3 * log 7 := by gcongr

theorem G26_2311 : Gf 26 < log 2 * log 3 * log 11 := by
  rw [Gf, show (26:ℝ) + 2 = 28 by norm_num]
  have h1 := hi28
  have l0 : 0 ≤ log (28:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo11
  calc 10/9 * (2 * log 28 + 3/26)^2 / 28 ≤ 10/9 * (2 * 3.33220452 + 3/26)^2 / 28 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 2.39789527 := by norm_num
    _ ≤ log 2 * log 3 * log 11 := by gcongr

theorem G22_2313 : Gf 22 < log 2 * log 3 * log 13 := by
  rw [Gf, show (22:ℝ) + 2 = 24 by norm_num]
  have h1 := hi24
  have l0 : 0 ≤ log (24:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo13
  calc 10/9 * (2 * log 24 + 3/22)^2 / 24 ≤ 10/9 * (2 * 3.17805384 + 3/22)^2 / 24 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 2.56494935 := by norm_num
    _ ≤ log 2 * log 3 * log 13 := by gcongr

theorem G17_257 : Gf 17 < log 2 * log 5 * log 7 := by
  rw [Gf, show (17:ℝ) + 2 = 19 by norm_num]
  have h1 := hi19
  have l0 : 0 ≤ log (19:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo5; have a3 := lo7
  calc 10/9 * (2 * log 19 + 3/17)^2 / 19 ≤ 10/9 * (2 * 2.94443899 + 3/17)^2 / 19 := by gcongr
    _ < 0.6931471803 * 1.60943791 * 1.94591014 := by norm_num
    _ ≤ log 2 * log 5 * log 7 := by gcongr

theorem G17_2317 : Gf 17 < log 2 * log 3 * log 17 := by
  rw [Gf, show (17:ℝ) + 2 = 19 by norm_num]
  have h1 := hi19
  have l0 : 0 ≤ log (19:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo17
  calc 10/9 * (2 * log 19 + 3/17)^2 / 19 ≤ 10/9 * (2 * 2.94443899 + 3/17)^2 / 19 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 2.83321334 := by norm_num
    _ ≤ log 2 * log 3 * log 17 := by gcongr

theorem G11_2511 : Gf 11 < log 2 * log 5 * log 11 := by
  rw [Gf, show (11:ℝ) + 2 = 13 by norm_num]
  have h1 := hi13
  have l0 : 0 ≤ log (13:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo5; have a3 := lo11
  calc 10/9 * (2 * log 13 + 3/11)^2 / 13 ≤ 10/9 * (2 * 2.56494936 + 3/11)^2 / 13 := by gcongr
    _ < 0.6931471803 * 1.60943791 * 2.39789527 := by norm_num
    _ ≤ log 2 * log 5 * log 11 := by gcongr

theorem G7_357 : Gf 7 < log 3 * log 5 * log 7 := by
  rw [Gf, show (7:ℝ) + 2 = 9 by norm_num]
  have h1 := hi9
  have l0 : 0 ≤ log (9:ℝ) := log_nonneg (by norm_num)
  have a1 := lo3; have a2 := lo5; have a3 := lo7
  calc 10/9 * (2 * log 9 + 3/7)^2 / 9 ≤ 10/9 * (2 * 2.19722458 + 3/7)^2 / 9 := by gcongr
    _ < 1.09861228 * 1.60943791 * 1.94591014 := by norm_num
    _ ≤ log 3 * log 5 * log 7 := by gcongr

theorem B41_237 : Bf 41 < log 2 * log 3 * log 7 := by
  rw [Bf, show (41:ℝ)^2 + 3*41 + 2 = 1806 by norm_num, show (41:ℝ)^2 + 2*41 + 2 = 1765 by norm_num]
  have h1 := hi1806
  have l0 : 0 ≤ log (1806:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo7
  calc 10/9 * (log 1806 + 3/41)^2 * 41 / 1765 ≤ 10/9 * (7.49886974 + 3/41)^2 * 41 / 1765 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 1.94591014 := by norm_num
    _ ≤ log 2 * log 3 * log 7 := by gcongr

theorem B21_2313 : Bf 21 < log 2 * log 3 * log 13 := by
  rw [Bf, show (21:ℝ)^2 + 3*21 + 2 = 506 by norm_num, show (21:ℝ)^2 + 2*21 + 2 = 485 by norm_num]
  have h1 := hi506
  have l0 : 0 ≤ log (506:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo3; have a3 := lo13
  calc 10/9 * (log 506 + 3/21)^2 * 21 / 485 ≤ 10/9 * (6.22653668 + 3/21)^2 * 21 / 485 := by gcongr
    _ < 0.6931471803 * 1.09861228 * 2.56494935 := by norm_num
    _ ≤ log 2 * log 3 * log 13 := by gcongr

theorem B16_257 : Bf 16 < log 2 * log 5 * log 7 := by
  rw [Bf, show (16:ℝ)^2 + 3*16 + 2 = 306 by norm_num, show (16:ℝ)^2 + 2*16 + 2 = 290 by norm_num]
  have h1 := hi306
  have l0 : 0 ≤ log (306:ℝ) := log_nonneg (by norm_num)
  have a1 := log_two_gt.le; have a2 := lo5; have a3 := lo7
  calc 10/9 * (log 306 + 3/16)^2 * 16 / 290 ≤ 10/9 * (5.72358511 + 3/16)^2 * 16 / 290 := by gcongr
    _ < 0.6931471803 * 1.60943791 * 1.94591014 := by norm_num
    _ ≤ log 2 * log 5 * log 7 := by gcongr

/-! ### Thresholds and the case split -/

theorem K_ok {Dt : ℝ} (h7 : 7 ≤ Dt) : 4 ≤ 2 * log (Dt+2) + 3/Dt := by
  have h8 : log 8 ≤ log (Dt+2) := log_le_log (by norm_num) (by linarith)
  have e8 : log (8:ℝ) = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have : 0 ≤ 3/Dt := div_nonneg (by norm_num) (by linarith)
  linarith [log_two_gt]

theorem Lthr {D : ℕ} {Dt : ℝ} (h7 : 7 ≤ Dt) (h : Dt ≤ D) : Bf D ≤ Gf Dt :=
  (B_le_G (by linarith)).trans (G_mono (by linarith) h (K_ok h7))

theorem R235 {D : ℕ} (h : 61 ≤ D) : Bf D < log 2 * log 3 * log 5 :=
  (Lthr (Dt := 61) (by norm_num) (by exact_mod_cast h)).trans_lt G61_235

theorem R237 {D : ℕ} (h : 41 ≤ D) : Bf D < log 2 * log 3 * log 7 := by
  rcases (show D = 41 ∨ 42 ≤ D by omega) with rfl | h'
  · simpa using B41_237
  · exact (Lthr (Dt := 42) (by norm_num) (by exact_mod_cast h')).trans_lt G42_237

theorem R2311 {D : ℕ} (h : 26 ≤ D) : Bf D < log 2 * log 3 * log 11 :=
  (Lthr (Dt := 26) (by norm_num) (by exact_mod_cast h)).trans_lt G26_2311

theorem R2313 {D : ℕ} (h : 21 ≤ D) : Bf D < log 2 * log 3 * log 13 := by
  rcases (show D = 21 ∨ 22 ≤ D by omega) with rfl | h'
  · simpa using B21_2313
  · exact (Lthr (Dt := 22) (by norm_num) (by exact_mod_cast h')).trans_lt G22_2313

theorem R257 {D : ℕ} (h : 16 ≤ D) : Bf D < log 2 * log 5 * log 7 := by
  rcases (show D = 16 ∨ 17 ≤ D by omega) with rfl | h'
  · simpa using B16_257
  · exact (Lthr (Dt := 17) (by norm_num) (by exact_mod_cast h')).trans_lt G17_257

theorem R2317 {D : ℕ} (h : 17 ≤ D) : Bf D < log 2 * log 3 * log 17 :=
  (Lthr (Dt := 17) (by norm_num) (by exact_mod_cast h)).trans_lt G17_2317

theorem R2511 {D : ℕ} (h : 11 ≤ D) : Bf D < log 2 * log 5 * log 11 :=
  (Lthr (Dt := 11) (by norm_num) (by exact_mod_cast h)).trans_lt G11_2511

theorem R357 {D : ℕ} (h : 7 ≤ D) : Bf D < log 3 * log 5 * log 7 :=
  (Lthr (Dt := 7) (by norm_num) (by exact_mod_cast h)).trans_lt G7_357

theorem log_mono {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : 0 ≤ log (a:ℝ) ∧ log (a:ℝ) ≤ log (b:ℝ) :=
  ⟨log_nonneg (by exact_mod_cast ha),
   log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast h)⟩

theorem close {p q r D : ℕ} (p0 q0 r0 : ℕ) (h0 : 1 ≤ p0) (h1 : 1 ≤ q0) (h2 : 1 ≤ r0)
    (hp : p0 ≤ p) (hq : q0 ≤ q) (hr : r0 ≤ r)
    (hB : Bf D < log (p0:ℝ) * log (q0:ℝ) * log (r0:ℝ))
    (h : log (p:ℝ) * log (q:ℝ) * log (r:ℝ) ≤ Bf D) : False := by
  obtain ⟨a0, a1⟩ := log_mono h0 hp
  obtain ⟨b0, b1⟩ := log_mono h1 hq
  obtain ⟨c0, c1⟩ := log_mono h2 hr
  have : log (p0:ℝ) * log (q0:ℝ) * log (r0:ℝ) ≤ log (p:ℝ) * log (q:ℝ) * log (r:ℝ) := by
    gcongr
  linarith

/-- The table covered by `E375F.finite_check`. -/
def Table (p q r D : ℕ) : Prop :=
  (p = 2 ∧ q = 3 ∧ r = 5 ∧ D ≤ 60) ∨ (p = 2 ∧ q = 3 ∧ r = 7 ∧ D ≤ 40) ∨
  (p = 2 ∧ q = 3 ∧ r = 11 ∧ D ≤ 25) ∨ (p = 2 ∧ q = 3 ∧ r = 13 ∧ D ≤ 20) ∨
  (p = 2 ∧ q = 5 ∧ r = 7 ∧ D ≤ 15)

theorem table_of_bound {p q r D : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hrD : r ≤ D)
    (h : log (p:ℝ) * log (q:ℝ) * log (r:ℝ) ≤ Bf D) : Table p q r D := by
  have p2 := hp.two_le
  by_cases hr17 : 17 ≤ r
  · exact (close 2 3 17 (by norm_num) (by norm_num) (by norm_num) p2 (by omega) hr17
      (by simpa using R2317 (by omega)) h).elim
  unfold Table
  have r16 : r ≤ 16 := by omega
  interval_cases r <;> (try norm_num at hr) <;> (try norm_num) <;> interval_cases q <;>
    (try norm_num at hq) <;> (try norm_num) <;> interval_cases p <;> (try norm_num at hp) <;>
    (try norm_num) <;> by_contra hc <;>
    (first
    | (refine close 3 5 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R357 ?_; omega)])
    | (refine close 2 5 11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R2511 ?_; omega)])
    | (refine close 2 3 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R235 ?_; omega)])
    | (refine close 2 3 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R237 ?_; omega)])
    | (refine close 2 3 11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R2311 ?_; omega)])
    | (refine close 2 3 13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R2313 ?_; omega)])
    | (refine close 2 5 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> [decide; decide; decide; decide;
        decide; decide; (simp only [Nat.cast_ofNat]; refine R257 ?_; omega)]))

/-! ### Cramer core (pure real algebra) -/

/-- Column-`r` Cramer estimate. Rows: `ℓ₁ = u₁P - v₁Q - w₁R`, `ℓ₂ = -u₂P + v₂Q - w₂R`,
`ℓ₃ = -u₃P - v₃Q + w₃R`. -/
theorem colR {P Q R u1 v1 w1 u2 v2 w2 u3 v3 w3 al be ga l1 l2 l3 t e : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hw1 : 0 ≤ w1) (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2) (hw2 : 0 ≤ w2)
    (hu3 : 0 ≤ u3) (hv3 : 0 ≤ v3) (hw3 : 0 ≤ w3)
    (bu2 : u2*P ≤ al) (bu3 : u3*P ≤ al) (bv1 : v1*Q ≤ be) (bv3 : v3*Q ≤ be)
    (bw1 : w1*R ≤ ga) (bw2 : w2*R ≤ ga)
    (h1 : l1 = u1*P - v1*Q - w1*R) (h2 : l2 = -u2*P + v2*Q - w2*R) (h3 : l3 = -u3*P - v3*Q + w3*R)
    (ht : 0 ≤ t) (t1 : l1 ≤ t) (t2 : l2 ≤ t)
    (e1 : |l1| ≤ e) (e2 : |l2| ≤ e) (e3 : |l3| ≤ e)
    (hdet : 1 ≤ |u1*(v2*w3 - w2*v3) - v1*(u2*w3 + w2*u3) - w1*(u2*v3 + v2*u3)|) :
    P*Q*R ≤ ((al+t + (be+t) + (ga+t))^2 + (al+t)*(be+t)) * e := by
  set det := u1*(v2*w3 - w2*v3) - v1*(u2*w3 + w2*u3) - w1*(u2*v3 + v2*u3)
  set C1 := u2*v3 + v2*u3
  set C2 := u1*v3 + v1*u3
  set C3 := u1*v2 - v1*u2
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have idR : det * R = C1*l1 + C2*l2 + C3*l3 := by rw [h1, h2, h3]; ring
  have he : 0 ≤ e := (abs_nonneg _).trans e1
  have hab : |det| * R ≤ (C1 + C2 + |C3|) * e := by
    have : |det| * R = |C1*l1 + C2*l2 + C3*l3| := by rw [← idR, abs_mul, abs_of_nonneg hR]
    rw [this]
    calc |C1*l1 + C2*l2 + C3*l3| ≤ |C1*l1| + |C2*l2| + |C3*l3| := abs_add_three _ _ _
      _ = C1*|l1| + C2*|l2| + |C3| * |l3| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hC1, abs_of_nonneg hC2]
      _ ≤ C1*e + C2*e + |C3| * e := by gcongr
      _ = (C1 + C2 + |C3|) * e := by ring
  have hR' : R ≤ (C1 + C2 + |C3|) * e := le_trans (le_mul_of_one_le_left hR hdet) hab
  have hal : 0 ≤ al := le_trans (by positivity) bu2
  have hbe : 0 ≤ be := le_trans (by positivity) bv1
  have hga : 0 ≤ ga := le_trans (by positivity) bw1
  -- scaled entries
  have U1 : u1*P ≤ t + be + ga := by linarith
  have V2 : v2*Q ≤ t + al + ga := by linarith
  have x1 : (u2*P)*(v3*Q) ≤ al*be := mul_le_mul bu2 bv3 (by positivity) hal
  have x2 : (v2*Q)*(u3*P) ≤ (t+al+ga)*al := mul_le_mul V2 bu3 (by positivity) (by positivity)
  have x3 : (u1*P)*(v3*Q) ≤ (t+be+ga)*be := mul_le_mul U1 bv3 (by positivity) (by positivity)
  have x4 : (v1*Q)*(u3*P) ≤ be*al := mul_le_mul bv1 bu3 (by positivity) hbe
  have x5 : (u1*P)*(v2*Q) ≤ (t+be+ga)*(t+al+ga) := mul_le_mul U1 V2 (by positivity) (by positivity)
  have x6 : (v1*Q)*(u2*P) ≤ (t+be+ga)*(t+al+ga) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hPQ : 0 ≤ P*Q := by positivity
  have x56 : |C3| * (P*Q) ≤ (t+be+ga)*(t+al+ga) := by
    have e4 : |C3| * (P*Q) = |C3 * (P*Q)| := by rw [abs_mul, abs_of_nonneg hPQ]
    have e5 : C3 * (P*Q) = (u1*P)*(v2*Q) - (v1*Q)*(u2*P) := by ring
    have n5 : 0 ≤ (u1*P)*(v2*Q) := by positivity
    have n6 : 0 ≤ (v1*Q)*(u2*P) := by positivity
    rw [e4, e5, abs_sub_le_iff]
    constructor <;> linarith
  have hsum : (C1 + C2 + |C3|) * (P*Q) ≤ (al+t + (be+t) + (ga+t))^2 + (al+t)*(be+t) := by
    have e12 : (C1 + C2 + |C3|) * (P*Q) =
        (u2*P)*(v3*Q) + (v2*Q)*(u3*P) + ((u1*P)*(v3*Q) + (v1*Q)*(u3*P)) + |C3| * (P*Q) := by ring
    have e13 : (al+t + (be+t) + (ga+t))^2 + (al+t)*(be+t) = al*be + (t+al+ga)*al +
        ((t+be+ga)*be + be*al) + (t+be+ga)*(t+al+ga) + (5*al*t + 5*be*t + 4*ga*t + 9*t^2) := by ring
    have n : 0 ≤ 5*al*t + 5*be*t + 4*ga*t + 9*t^2 := by positivity
    rw [e12, e13]
    linarith
  calc P*Q*R = (P*Q)*R := by ring
    _ ≤ (P*Q) * ((C1 + C2 + |C3|) * e) := mul_le_mul_of_nonneg_left hR' hPQ
    _ = ((C1 + C2 + |C3|) * (P*Q)) * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum he

/-- The real core of Case B: `PQR ≤ (10/9) (aP+bQ+cR+3t)^2 ε`. -/
theorem cramer_core {P Q R u1 v1 w1 u2 v2 w2 u3 v3 w3 al be ga l1 l2 l3 t e : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hw1 : 0 ≤ w1) (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2) (hw2 : 0 ≤ w2)
    (hu3 : 0 ≤ u3) (hv3 : 0 ≤ v3) (hw3 : 0 ≤ w3)
    (bu2 : u2*P ≤ al) (bu3 : u3*P ≤ al) (bv1 : v1*Q ≤ be) (bv3 : v3*Q ≤ be)
    (bw1 : w1*R ≤ ga) (bw2 : w2*R ≤ ga)
    (h1 : l1 = u1*P - v1*Q - w1*R) (h2 : l2 = -u2*P + v2*Q - w2*R) (h3 : l3 = -u3*P - v3*Q + w3*R)
    (ht : 0 ≤ t) (t1 : l1 ≤ t) (t2 : l2 ≤ t) (t3 : l3 ≤ t)
    (e1 : |l1| ≤ e) (e2 : |l2| ≤ e) (e3 : |l3| ≤ e)
    (hdet : 1 ≤ |u1*(v2*w3 - w2*v3) - v1*(u2*w3 + w2*u3) - w1*(u2*v3 + v2*u3)|) :
    P*Q*R ≤ 10/9 * (al + be + ga + 3*t)^2 * e := by
  have k1 := colR hP hQ hR hu1 hv1 hw1 hu2 hv2 hw2 hu3 hv3 hw3 bu2 bu3 bv1 bv3 bw1 bw2
    h1 h2 h3 ht t1 t2 e1 e2 e3 hdet
  have k2 := colR (P := Q) (Q := R) (R := P) (u1 := v2) (v1 := w2) (w1 := u2) (u2 := v3)
    (v2 := w3) (w2 := u3) (u3 := v1) (v3 := w1) (w3 := u1) (al := be) (be := ga) (ga := al)
    (l1 := l2) (l2 := l3) (l3 := l1)
    hQ hR hP hv2 hw2 hu2 hv3 hw3 hu3 hv1 hw1 hu1 bv3 bv1 bw2 bw1 bu2 bu3
    (by rw [h2]; ring) (by rw [h3]; ring) (by rw [h1]; ring) ht t2 t3 e2 e3 e1
    (by convert hdet using 2; ring)
  have k3 := colR (P := R) (Q := P) (R := Q) (u1 := w3) (v1 := u3) (w1 := v3) (u2 := w1)
    (v2 := u1) (w2 := v1) (u3 := w2) (v3 := u2) (w3 := v2) (al := ga) (be := al) (ga := be)
    (l1 := l3) (l2 := l1) (l3 := l2)
    hR hP hQ hw3 hu3 hv3 hw1 hu1 hv1 hw2 hu2 hv2 bw1 bw2 bu3 bu2 bv3 bv1
    (by rw [h3]; ring) (by rw [h1]; ring) (by rw [h2]; ring) ht t3 t1 e3 e1 e2
    (by convert hdet using 2; ring)
  have he : 0 ≤ e := (abs_nonneg _).trans e1
  set A' := al + t
  set B' := be + t
  set G' := ga + t
  have hS : al + be + ga + 3*t = A' + B' + G' := by ring
  rw [hS]
  have hpair : A'*B' + B'*G' + G'*A' ≤ (A'+B'+G')^2/3 := by
    nlinarith [sq_nonneg (A'-B'), sq_nonneg (B'-G'), sq_nonneg (G'-A')]
  have k2' : P*Q*R ≤ ((A'+B'+G')^2 + B'*G') * e :=
    calc P*Q*R = Q*R*P := by ring
      _ ≤ ((B' + G' + A')^2 + B'*G') * e := k2
      _ = ((A'+B'+G')^2 + B'*G') * e := by ring
  have k3' : P*Q*R ≤ ((A'+B'+G')^2 + G'*A') * e :=
    calc P*Q*R = R*P*Q := by ring
      _ ≤ ((G' + A' + B')^2 + G'*A') * e := k3
      _ = ((A'+B'+G')^2 + G'*A') * e := by ring
  have k4 := mul_le_mul_of_nonneg_right hpair he
  have e6 : 10/9 * (A'+B'+G')^2 * e = (1/3) * (((A'+B'+G')^2 + A'*B') * e +
      ((A'+B'+G')^2 + B'*G') * e + ((A'+B'+G')^2 + G'*A') * e) +
      (1/3) * ((A'+B'+G')^2/3 * e - (A'*B' + B'*G' + G'*A') * e) := by ring
  rw [e6]
  linarith


/-! ### Bridge: naturals to reals, and the rank-3 theorem -/

/-- Explicit 3x3 determinant (row expansion). -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℤ) : ℤ :=
  a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31)

theorem log_three {p q r i j k : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    log ((p^i*q^j*r^k : ℕ) : ℝ) = i * log p + j * log q + k * log r := by
  push_cast
  have h1 : (p:ℝ)^i ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h2 : (q:ℝ)^j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have h3 : (r:ℝ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  rw [log_mul (mul_ne_zero h1 h2) h3, log_mul h1 h2, log_pow, log_pow, log_pow]

/-- Two members `X, Y ≥ M > 0` at distance `≤ Dr`. -/
theorem log_gap {X Y Dr M : ℝ} (hM : 0 < M) (hX : M ≤ X) (hY : M ≤ Y)
    (h1 : Y ≤ X + Dr) (h2 : X ≤ Y + Dr) :
    log Y - log X ≤ Dr / X ∧ |log Y - log X| ≤ Dr / M := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hD : 0 ≤ Dr := by linarith
  have up : log Y - log X ≤ Dr / X := by
    rw [← log_div hY0.ne' hX0.ne']
    refine (log_le_sub_one_of_pos (div_pos hY0 hX0)).trans ?_
    rw [div_sub_one hX0.ne']; exact div_le_div_of_nonneg_right (by linarith) hX0.le
  have dn : log X - log Y ≤ Dr / Y := by
    rw [← log_div hX0.ne' hY0.ne']
    refine (log_le_sub_one_of_pos (div_pos hX0 hY0)).trans ?_
    rw [div_sub_one hY0.ne']; exact div_le_div_of_nonneg_right (by linarith) hY0.le
  refine ⟨up, abs_sub_le_iff.mpr ⟨up.trans ?_, dn.trans ?_⟩⟩
  · exact div_le_div_of_nonneg_left hD hM hX
  · exact div_le_div_of_nonneg_left hD hM hY

set_option maxHeartbeats 1000000 in
/-- **Hrank3.** Structure-lemma configuration with `det F ≠ 0` (rows `e(y_i) - e(x)`), primes
`p < q < r`: then `(p,q,r,D)` lies in the table of `E375F.finite_check`. -/
theorem rank3 {p q r D m x y1 y2 y3 a b c A b1 c1 a2 B c2 a3 b3 C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hx : x = p^a * q^b * r^c) (hy1 : y1 = p^A * q^b1 * r^c1)
    (hy2 : y2 = p^a2 * q^B * r^c2) (hy3 : y3 = p^a3 * q^b3 * r^C)
    (o1 : a ≤ A) (o2 : b1 ≤ b) (o3 : c1 ≤ c) (o4 : a2 ≤ a) (o5 : b ≤ B) (o6 : c2 ≤ c)
    (o7 : a3 ≤ a) (o8 : b3 ≤ b) (o9 : c ≤ C)
    (hc : 0 < c) (hrc : r^c ≤ D) (hm : (D+1)^2 < m)
    (wx : m ≤ x ∧ x ≤ m + D) (w1 : m ≤ y1 ∧ y1 ≤ m + D) (w2 : m ≤ y2 ∧ y2 ≤ m + D)
    (w3 : m ≤ y3 ∧ y3 ≤ m + D)
    (hdet : det3 ((A:ℤ)-a) ((b1:ℤ)-b) ((c1:ℤ)-c) ((a2:ℤ)-a) ((B:ℤ)-b) ((c2:ℤ)-c)
      ((a3:ℤ)-a) ((b3:ℤ)-b) ((C:ℤ)-c) ≠ 0) :
    Table p q r D := by
  have hrD : r ≤ D := (Nat.le_self_pow hc.ne' r).trans hrc
  have p2 := hp.two_le
  have hD2 : (2:ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
  have hD0 : (0:ℝ) < D := by linarith
  apply table_of_bound hp hq hr hpq hqr hrD
  set P := log (p:ℝ); set Q := log (q:ℝ); set R := log (r:ℝ)
  have hP : 0 ≤ P := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hQ : 0 ≤ Q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hR : 0 ≤ R := log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have p0 : 0 < p := by omega
  have q0 : 0 < q := by omega
  have r0 : 0 < r := by omega
  have lx : log (x:ℝ) = a*P + b*Q + c*R := by rw [hx]; exact log_three p0 q0 r0
  have ly1 : log (y1:ℝ) = A*P + b1*Q + c1*R := by rw [hy1]; exact log_three p0 q0 r0
  have ly2 : log (y2:ℝ) = a2*P + B*Q + c2*R := by rw [hy2]; exact log_three p0 q0 r0
  have ly3 : log (y3:ℝ) = a3*P + b3*Q + C*R := by rw [hy3]; exact log_three p0 q0 r0
  -- window, as reals
  have hm' : (D:ℝ)^2 + 2*D + 2 ≤ m := by
    have : D^2 + 2*D + 2 ≤ m := by nlinarith
    exact_mod_cast this
  have cast2 : ∀ {u : ℕ}, m ≤ u ∧ u ≤ m + D → (m:ℝ) ≤ u ∧ (u:ℝ) ≤ m + D := fun h =>
    ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨xa, xb⟩ := cast2 wx
  obtain ⟨y1a, y1b⟩ := cast2 w1
  obtain ⟨y2a, y2b⟩ := cast2 w2
  obtain ⟨y3a, y3b⟩ := cast2 w3
  set M := max ((x:ℝ) - D) ((D:ℝ)^2 + 2*D + 2)
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hMx : M ≤ x := max_le (by linarith) (by linarith)
  have hxD : (D:ℝ)^2 ≤ x := by linarith
  have gap : ∀ {y : ℝ}, (m:ℝ) ≤ y → y ≤ m + D →
      log y - log x ≤ 1/D ∧ |log y - log x| ≤ D/M := by
    intro y ha hb
    obtain ⟨g1, g2⟩ := log_gap (Dr := D) hMpos hMx (max_le (by linarith) (by linarith))
      (by linarith) (by linarith)
    refine ⟨g1.trans ?_, g2⟩
    rw [div_le_div_iff₀ (by linarith) hD0, one_mul, ← sq]; exact hxD
  obtain ⟨t1, e1⟩ := gap y1a y1b
  obtain ⟨t2, e2⟩ := gap y2a y2b
  obtain ⟨t3, e3⟩ := gap y3a y3b
  -- determinant
  have hdetR : (1:ℝ) ≤ |((A:ℝ)-a)*(((B:ℝ)-b)*((C:ℝ)-c) - ((c:ℝ)-c2)*((b:ℝ)-b3)) -
      ((b:ℝ)-b1)*(((a:ℝ)-a2)*((C:ℝ)-c) + ((c:ℝ)-c2)*((a:ℝ)-a3)) -
      ((c:ℝ)-c1)*(((a:ℝ)-a2)*((b:ℝ)-b3) + ((B:ℝ)-b)*((a:ℝ)-a3))| := by
    have h1 : (1:ℤ) ≤ |det3 ((A:ℤ)-a) ((b1:ℤ)-b) ((c1:ℤ)-c) ((a2:ℤ)-a) ((B:ℤ)-b) ((c2:ℤ)-c)
      ((a3:ℤ)-a) ((b3:ℤ)-b) ((C:ℤ)-c)| := Int.one_le_abs hdet
    have key : ((A:ℝ)-a)*(((B:ℝ)-b)*((C:ℝ)-c) - ((c:ℝ)-c2)*((b:ℝ)-b3)) -
        ((b:ℝ)-b1)*(((a:ℝ)-a2)*((C:ℝ)-c) + ((c:ℝ)-c2)*((a:ℝ)-a3)) -
        ((c:ℝ)-c1)*(((a:ℝ)-a2)*((b:ℝ)-b3) + ((B:ℝ)-b)*((a:ℝ)-a3)) =
        ((det3 ((A:ℤ)-a) ((b1:ℤ)-b) ((c1:ℤ)-c) ((a2:ℤ)-a) ((B:ℤ)-b) ((c2:ℤ)-c)
          ((a3:ℤ)-a) ((b3:ℤ)-b) ((C:ℤ)-c) : ℤ) : ℝ) := by
      push_cast [det3]; ring
    rw [key, ← Int.cast_abs]
    exact_mod_cast h1
  have core := cramer_core (P := P) (Q := Q) (R := R)
    (u1 := (A:ℝ)-a) (v1 := (b:ℝ)-b1) (w1 := (c:ℝ)-c1) (u2 := (a:ℝ)-a2) (v2 := (B:ℝ)-b)
    (w2 := (c:ℝ)-c2) (u3 := (a:ℝ)-a3) (v3 := (b:ℝ)-b3) (w3 := (C:ℝ)-c)
    (al := a*P) (be := b*Q) (ga := c*R)
    (l1 := log y1 - log x) (l2 := log y2 - log x) (l3 := log y3 - log x) (t := 1/D) (e := D/M)
    hP hQ hR
    (by rw [sub_nonneg]; exact_mod_cast o1) (by rw [sub_nonneg]; exact_mod_cast o2)
    (by rw [sub_nonneg]; exact_mod_cast o3) (by rw [sub_nonneg]; exact_mod_cast o4)
    (by rw [sub_nonneg]; exact_mod_cast o5) (by rw [sub_nonneg]; exact_mod_cast o6)
    (by rw [sub_nonneg]; exact_mod_cast o7) (by rw [sub_nonneg]; exact_mod_cast o8)
    (by rw [sub_nonneg]; exact_mod_cast o9)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hP) (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hP)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hQ) (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hQ)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hR) (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hR)
    (by rw [ly1, lx]; ring) (by rw [ly2, lx]; ring) (by rw [ly3, lx]; ring)
    (by positivity) t1 t2 t3 e1 e2 e3 hdetR
  rw [← lx, show (3:ℝ) * (1/D) = 3/D by ring] at core
  have hK : 2 ≤ log ((D:ℝ)^2 + 3*D + 2) + 3/D := by
    have h8 : log 8 ≤ log ((D:ℝ)^2 + 3*D + 2) := log_le_log (by norm_num) (by nlinarith)
    have e8 : log (8:ℝ) = 3 * log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
    have : 0 ≤ 3/(D:ℝ) := by positivity
    linarith [log_two_gt]
  exact core.trans (x_elim hD2 (by linarith) hK)

theorem three_pow3 {p q r v : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hv0 : v ≠ 0) (hvP : v.primeFactors ⊆ {p,q,r}) :
    v = p^(v.factorization p) * q^(v.factorization q) * r^(v.factorization r) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hv0]
  rw [Finsupp.prod, Nat.support_factorization, Finset.prod_subset hvP (fun x _ hx => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hx
      rw [hx, pow_zero]),
    Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
    Finset.prod_singleton, mul_assoc]


/-- `E375H1.Hrank3`, proved. -/
theorem hrank3_proof : E375H1.Hrank3 := by
  intro p q r m D x y₁ y₂ y₃ hp hq hr hpq hqr _ hm hmem _ _ _ _ _ _ hxe _ _ hrc _ _ hc s₁ s₂ s₃ hdet
  have hpq' : p ≠ q := hpq.ne
  have hpr' : p ≠ r := (hpq.trans hqr).ne
  have hqr' : q ≠ r := hqr.ne
  have mx := hmem x (by simp)
  have m1 := hmem y₁ (by simp)
  have m2 := hmem y₂ (by simp)
  have m3 := hmem y₃ (by simp)
  refine rank3 hp hq hr hpq hqr hxe
    (three_pow3 hpq' hpr' hqr' m1.1 m1.2.1) (three_pow3 hpq' hpr' hqr' m2.1 m2.2.1)
    (three_pow3 hpq' hpr' hqr' m3.1 m3.2.1)
    s₁.1.le s₁.2.1.le s₁.2.2.1.le s₂.2.1.le s₂.1.le s₂.2.2.1.le s₃.2.1.le s₃.2.2.1.le s₃.1.le
    hc hrc hm mx.2.2 m1.2.2 m2.2.2 m3.2.2 ?_
  intro h0
  apply hdet
  rw [← h0]
  unfold E375H1.detF E375H1.dx det3
  ring

end E375R3

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1.H1 :=
  E375H1.h1_of_rank3 E375R3.hrank3_proof
