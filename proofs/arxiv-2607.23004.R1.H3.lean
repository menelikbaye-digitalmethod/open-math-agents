import OMAReductions.R_arxiv_2607_23004_R1

/-!
# Upper bound for starred families (arxiv-2607.23004.R1.H3)

Theorem 1.4 of arXiv:2607.23004 (Erdős Problem #272): a family of distinct subsets of
`{1, …, N}` that share an element `x` and meet pairwise in arithmetic progressions has at
most `C(N,2) + 1 + ⌊(N-1)/4⌋` members. The proof below holds for every `N`; the step only
asks for `N ≥ 13`.

The paper proves its counting lemma (Lemma 3.3) with a dynamic program for parameters up to
500 and an analytic tail. This file has no computation: the lemma is reduced to a count over
a rectangle, and the count is an injection (`nc_le`).

Outline.

1. `private_pair` (Thm 5.2). A set `z` through `x` with at least 4 elements that is not a
   progression has two points `u`, `v` such that no progression inside `z` contains `x`, `u`,
   `v`. Proof: otherwise take `e` in `z` nearest to `x`; each progression inside `z` through
   `x`, `e` has step `g = |e - x|`, so `z` is the set of points between its ends that are
   congruent to `x` modulo `g`.
2. `remove_crooked`. No other member contains both `u` and `v`. Replace each such `z` by the
   triple `{x, u, v}`. The family keeps its size and its properties.
3. `ap_only`. Now every member with at least 4 elements is a progression through `x`, with a
   step `d`, `l` terms below `x` and `r` terms above. A triple `{x, u, v}` inside a member
   that is not a progression cannot be a member. So
   `|A| ≤ C(N,2) + 1 + (number of large members) - (number of such triples)`.
4. `line_le`, `lemmaB`. For a fixed `d`, with `L`, `R` the largest `l`, `r`: count the triples
   whose two distances from `x` have gcd exactly `d`. The cells `(l, r)` with `l, r ≥ 1`
   coprime give the triple of their two end points. The cells `(l, 0)` and `(0, r)` and the
   cells with `gcd(l, r) > 1` are counted against the triples on one side of `x`.
5. `nc_le`. The cells `(l, r)` of an `L × R` rectangle with `gcd(l, r) > 1` number at most
   `|PR L| + |PR R| + 1`, where `PR n` is the set of coprime pairs `2 ≤ p < q ≤ n`, and the
   `+ 1` is needed only when `L, R ≥ 2`. For `l < r` with `g = gcd(l, r)`, `l = g a`,
   `r = g k`, send `(l, r)` to `(k, (g - 1) k + a)`. Division with remainder recovers
   `g, a, k`. The pairs `(q - 1, q)` with `q > R / 2 + 1` are not hit, and they pay for the
   diagonal cells `(g, g)`.
6. `par_le_g`. The `+ 1` occurs only for `4 d ≤ N - 1`, so the sum over `d` adds at most
   `⌊(N-1)/4⌋`.
-/

namespace OMA.Proof_arxiv_2607_23004_R1_H3

open OMA.S_arxiv_2607_23004

/-- What the proofs use about an arithmetic progression: a step `d`, all gaps are multiples of
`d`, and every point between two members at a multiple of `d` from the lower one is a member. -/
theorem ap_props {I : Finset ℕ} (h : IsAP I) :
    ∃ d : ℕ, 0 < d ∧ (∀ p ∈ I, ∀ q ∈ I, p ≤ q → d ∣ q - p) ∧
      (∀ p ∈ I, ∀ q ∈ I, ∀ m, p ≤ m → m ≤ q → d ∣ m - p → m ∈ I) := by
  obtain ⟨a, d, k, hk, hd, rfl⟩ := h
  refine ⟨d, hd, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_image, Finset.mem_range] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    have hij : i * d ≤ j * d := by omega
    have hij' : i ≤ j := Nat.le_of_mul_le_mul_right hij hd
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij'
    exact ⟨t, by rw [Nat.add_mul, Nat.mul_comm d t]; omega⟩
  · intro p hp q hq m hpm hmq hdm
    simp only [Finset.mem_image, Finset.mem_range] at hp hq ⊢
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    obtain ⟨t, ht⟩ := hdm
    refine ⟨i + t, ?_, ?_⟩
    · have h1 : (i + t) * d ≤ j * d := by
        rw [Nat.add_mul, Nat.mul_comm t d]; omega
      have h2 := Nat.le_of_mul_le_mul_right h1 hd
      omega
    · rw [Nat.add_mul, Nat.mul_comm t d]; omega

/-- If `e` is a point of `z` nearest to `x`, a progression inside `z` through `x` and `e` has
step `|e - x|`. -/
theorem step_eq {x e d : ℕ} {z P : Finset ℕ} (hd : 0 < d)
    (hD1 : ∀ p ∈ P, ∀ q ∈ P, p ≤ q → d ∣ q - p)
    (hD2 : ∀ p ∈ P, ∀ q ∈ P, ∀ m, p ≤ m → m ≤ q → d ∣ m - p → m ∈ P)
    (hPz : P ⊆ z) (hxP : x ∈ P) (heP : e ∈ P) (hex : e ≠ x)
    (hmin : ∀ y ∈ z, y ≠ x → (e - x) + (x - e) ≤ (y - x) + (x - y)) :
    d = (e - x) + (x - e) := by
  rcases Nat.lt_or_gt_of_ne hex with h | h
  · have hdv : d ∣ x - e := hD1 e heP x hxP h.le
    have hle : d ≤ x - e := Nat.le_of_dvd (by omega) hdv
    by_contra hne
    have hm : x - d ∈ P := by
      refine hD2 e heP x hxP (x - d) (by omega) (by omega) ?_
      obtain ⟨c, hc⟩ := hdv
      refine ⟨c - 1, ?_⟩
      rw [Nat.mul_sub_one]
      omega
    have h2 := hmin (x - d) (hPz hm) (by omega)
    omega
  · have hdv : d ∣ e - x := hD1 x hxP e heP h.le
    have hle : d ≤ e - x := Nat.le_of_dvd (by omega) hdv
    by_contra hne
    have hm : x + d ∈ P := hD2 x hxP e heP (x + d) (by omega) (by omega) ⟨1, by omega⟩
    have h2 := hmin (x + d) (hPz hm) (by omega)
    omega

/-- Private pair (arXiv:2607.23004, Thm 5.2). If every two points of `z` other than `x` lie with
`x` in a progression inside `z`, then `z` is a progression: take `e` nearest to `x`; every such
progression through `e` has step `g = |e - x|`, so `z` is the set of points between its ends
that are congruent to `x` modulo `g`. -/
theorem private_pair (x : ℕ) (z : Finset ℕ) (hxz : x ∈ z) (hcard : 4 ≤ z.card)
    (hnap : ¬ IsAP z) :
    ∃ u ∈ z, ∃ v ∈ z, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧
      ¬ ∃ P : Finset ℕ, IsAP P ∧ P ⊆ z ∧ x ∈ P ∧ u ∈ P ∧ v ∈ P := by
  by_contra hcon
  apply hnap
  have hcon' : ∀ u ∈ z, ∀ v ∈ z, u ≠ x → v ≠ x → u ≠ v →
      ∃ P : Finset ℕ, IsAP P ∧ P ⊆ z ∧ x ∈ P ∧ u ∈ P ∧ v ∈ P := by
    intro u hu v hv hux hvx huv
    by_contra hno
    exact hcon ⟨u, hu, v, hv, hux, hvx, huv, hno⟩
  have hne : (z.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hxz]; omega
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (z.erase x) (fun y => (y - x) + (x - y)) hne
  rw [Finset.mem_erase] at he
  obtain ⟨hex, hez⟩ := he
  have hmin' : ∀ y ∈ z, y ≠ x → (e - x) + (x - e) ≤ (y - x) + (x - y) :=
    fun y hy hyx => hmin y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  obtain ⟨g, hg⟩ : ∃ g, g = (e - x) + (x - e) := ⟨_, rfl⟩
  have hgpos : 0 < g := by omega
  have key : ∀ v ∈ z, v ≠ x → v ≠ e → ∃ P : Finset ℕ, P ⊆ z ∧ x ∈ P ∧ e ∈ P ∧ v ∈ P ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≤ q → g ∣ q - p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ m, p ≤ m → m ≤ q → g ∣ m - p → m ∈ P) := by
    intro v hv hvx hve
    obtain ⟨P, hPap, hPz, hxP, heP, hvP⟩ := hcon' e hez v hv hex hvx (Ne.symm hve)
    obtain ⟨d, hd, hD1, hD2⟩ := ap_props hPap
    have hdg : d = g := by rw [hg]; exact step_eq hd hD1 hD2 hPz hxP heP hex hmin'
    rw [hdg] at hD1 hD2
    exact ⟨P, hPz, hxP, heP, hvP, hD1, hD2⟩
  have hG : ∀ w ∈ z, w ≠ x → ∃ P : Finset ℕ, P ⊆ z ∧ x ∈ P ∧ w ∈ P ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≤ q → g ∣ q - p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ m, p ≤ m → m ≤ q → g ∣ m - p → m ∈ P) := by
    intro w hw hwx
    by_cases hwe : w = e
    · obtain ⟨v, hv, hvx, hve⟩ : ∃ v ∈ z, v ≠ x ∧ v ≠ e := by
        by_contra hno
        have hsub : z ⊆ {x, e} := by
          intro y hy
          by_contra hy'
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
          exact hno ⟨y, hy, hy'.1, hy'.2⟩
        have h1 := Finset.card_le_card hsub
        have h2 : ({x, e} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨P, hPz, hxP, heP, -, hD1, hD2⟩ := key v hv hvx hve
      exact ⟨P, hPz, hxP, by rw [hwe]; exact heP, hD1, hD2⟩
    · obtain ⟨P, hPz, hxP, -, hwP, hD1, hD2⟩ := key w hw hwx hwe
      exact ⟨P, hPz, hxP, hwP, hD1, hD2⟩
  have hzne : z.Nonempty := ⟨x, hxz⟩
  obtain ⟨lo, hlo, hlo_le⟩ : ∃ lo ∈ z, ∀ y ∈ z, lo ≤ y :=
    ⟨z.min' hzne, z.min'_mem hzne, fun y hy => z.min'_le y hy⟩
  obtain ⟨hi, hhi, hle_hi⟩ : ∃ hi ∈ z, ∀ y ∈ z, y ≤ hi :=
    ⟨z.max' hzne, z.max'_mem hzne, fun y hy => z.le_max' y hy⟩
  have hlox : lo ≤ x := hlo_le x hxz
  have hxhi : x ≤ hi := hle_hi x hxz
  have hdl : g ∣ x - lo := by
    by_cases h : lo = x
    · rw [h]; simp
    · obtain ⟨P, -, hxP, hlP, hD1, -⟩ := hG lo hlo h
      exact hD1 lo hlP x hxP hlox
  have hchar : ∀ y, y ∈ z ↔ (lo ≤ y ∧ y ≤ hi ∧ g ∣ y - lo) := by
    intro y
    constructor
    · intro hy
      refine ⟨hlo_le y hy, hle_hi y hy, ?_⟩
      by_cases hyx : y = x
      · rw [hyx]; exact hdl
      · obtain ⟨P, -, hxP, hyP, hD1, -⟩ := hG y hy hyx
        have hly := hlo_le y hy
        rcases Nat.lt_or_gt_of_ne hyx with h | h
        · have h1 : g ∣ x - y := hD1 y hyP x hxP h.le
          have h2 : y - lo = (x - lo) - (x - y) := by omega
          rw [h2]
          exact Nat.dvd_sub hdl h1
        · have h1 : g ∣ y - x := hD1 x hxP y hyP h.le
          have h2 : y - lo = (y - x) + (x - lo) := by omega
          rw [h2]
          exact dvd_add h1 hdl
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_trichotomy y x with h | h | h
      · have hlx : lo ≠ x := by omega
        obtain ⟨P, hPz, hxP, hlP, -, hD2⟩ := hG lo hlo hlx
        exact hPz (hD2 lo hlP x hxP y h1 h.le h3)
      · rw [h]; exact hxz
      · have hhx : hi ≠ x := by omega
        obtain ⟨P, hPz, hxP, hhP, -, hD2⟩ := hG hi hhi hhx
        refine hPz (hD2 x hxP hi hhP y h.le h2 ?_)
        have h4 : y - x = (y - lo) - (x - lo) := by omega
        rw [h4]
        exact Nat.dvd_sub h3 hdl
  refine ⟨lo, g, (hi - lo) / g + 1, Nat.succ_pos _, hgpos, ?_⟩
  ext y
  rw [hchar]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · have h5 : c ≤ (hi - lo) / g := by
        rw [Nat.le_div_iff_mul_le hgpos, Nat.mul_comm]
        omega
      omega
    · rw [Nat.mul_comm]; omega
  · rintro ⟨i, hi', rfl⟩
    have h1 : i ≤ (hi - lo) / g := by omega
    rw [Nat.le_div_iff_mul_le hgpos] at h1
    have h0 : lo ≤ hi := hle_hi lo hlo
    exact ⟨by omega, by omega, ⟨i, by rw [Nat.mul_comm]; omega⟩⟩


/-- Coprime pairs `(p, q)` with `2 ≤ p < q ≤ n`. -/
def PR (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun c => c.1 < c.2 ∧ Nat.Coprime c.1 c.2)

/-- Cells `(l, r)` with `1 ≤ l < r`, `l ≤ L`, `r ≤ R`, `gcd(l, r) > 1`. -/
def NCu (L R : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 R)).filter (fun c => c.1 < c.2 ∧ ¬ Nat.Coprime c.1 c.2)

/-- Cells `(l, r)` with `1 ≤ l ≤ L`, `1 ≤ r ≤ R`, `gcd(l, r) > 1`. -/
def NC (L R : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 R)).filter (fun c => ¬ Nat.Coprime c.1 c.2)

def psi (c : ℕ × ℕ) : ℕ × ℕ := (c.2 / Nat.gcd c.1 c.2, c.2 - (c.2 - c.1) / Nat.gcd c.1 c.2)

def chi (c : ℕ × ℕ) : ℕ × ℕ := ((c.2 / c.1 + 1) * (c.2 % c.1), (c.2 / c.1 + 1) * c.1)

/-- The pairs `(q - 1, q)` with `n / 2 + 2 ≤ q ≤ n`. -/
def Missed (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc (n / 2 + 2) n).image (fun q => (q - 1, q))

/-- The diagonal cells `(g, g)` with `2 ≤ g ≤ m`. -/
def Dg (m : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 2 m).image (fun g => (g, g))

theorem psi_spec {l r : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hnc : ¬ Nat.Coprime l r) :
    ∃ g a k : ℕ, 1 ≤ g ∧ 1 ≤ a ∧ a < k ∧ Nat.Coprime a k ∧ l = (g + 1) * a ∧ r = (g + 1) * k ∧
      psi (l, r) = (k, g * k + a) := by
  have hgpos : 0 < Nat.gcd l r := Nat.gcd_pos_of_pos_left r (by omega)
  have hg2 : 2 ≤ Nat.gcd l r := by
    by_contra h
    apply hnc
    have h1 : Nat.gcd l r = 1 := by omega
    exact h1
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd l r = g + 1 := ⟨Nat.gcd l r - 1, by omega⟩
  have hcop0 := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left l r
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right l r
  rw [hg] at ha hk hcop0
  have h1 : l / (g + 1) = a := by rw [ha]; exact Nat.mul_div_cancel_left a (by omega)
  have h2 : r / (g + 1) = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
  rw [h1, h2] at hcop0
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at ha; omega
    · exact h0
  have hak : a < k := by
    rw [ha, hk] at hlr
    exact Nat.lt_of_mul_lt_mul_left hlr
  refine ⟨g, a, k, by omega, ha1, hak, hcop0, ha, hk, ?_⟩
  have h3 : (r - l) / (g + 1) = k - a := by
    rw [ha, hk, ← Nat.mul_sub]
    exact Nat.mul_div_cancel_left (k - a) (by omega)
  have h4 : r - (k - a) = g * k + a := by
    have h5 : (g + 1) * k = g * k + k := by ring
    omega
  simp only [psi]
  rw [hg, h2, h3, h4]

theorem chi_psi {l r : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hnc : ¬ Nat.Coprime l r) :
    chi (psi (l, r)) = (l, r) := by
  obtain ⟨g, a, k, hg, ha, hak, hcop, hl', hr', hpsi⟩ := psi_spec hl hlr hnc
  rw [hpsi]
  simp only [chi]
  have h1 : (g * k + a) / k = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hak]
    simp
  have h2 : (g * k + a) % k = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hak]
  rw [h1, h2, hl', hr']

theorem psi_mem {L R : ℕ} {c : ℕ × ℕ} (hc : c ∈ NCu L R) : psi c ∈ PR R \ Missed R := by
  obtain ⟨l, r⟩ := c
  simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
  obtain ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, hlr, hnc⟩ := hc
  obtain ⟨g, a, k, hg, ha, hak, hcop, hl', hr', hpsi⟩ := psi_spec hl1 hlr hnc
  rw [hpsi]
  have hexp : (g + 1) * k = g * k + k := by ring
  have hkk : k ≤ g * k := Nat.le_mul_of_pos_left k (by omega)
  rw [Finset.mem_sdiff]
  constructor
  · simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
    exact (Nat.coprime_mul_right_add_right k a g).mpr hcop.symm
  · simp only [Missed, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, not_exists, not_and]
    rintro q ⟨hq1, hq2⟩ hqk hqq
    have hg1 : g = 1 := by
      by_contra hne
      have h2 : 2 * k ≤ g * k := Nat.mul_le_mul_right k (by omega)
      omega
    subst hg1
    omega

theorem missed_sub (n : ℕ) : Missed n ⊆ PR n := by
  intro c hc
  simp only [Missed, Finset.mem_image, Finset.mem_Icc] at hc
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hc
  simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
  simp

theorem missed_card (n : ℕ) : (Missed n).card = n - (n / 2 + 1) := by
  rw [Missed, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Icc]
  omega

theorem ncu_le (L R : ℕ) : (NCu L R).card + (R - (R / 2 + 1)) ≤ (PR R).card := by
  have hleft : ∀ c ∈ NCu L R, chi (psi c) = c := by
    rintro ⟨l, r⟩ hc
    simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    exact chi_psi hc.1.1.1 hc.2.1 hc.2.2
  have hinj : Set.InjOn psi (NCu L R : Set (ℕ × ℕ)) := by
    intro c hc c' hc' h
    calc c = chi (psi c) := (hleft c (Finset.mem_coe.mp hc)).symm
      _ = chi (psi c') := by rw [h]
      _ = c' := hleft c' (Finset.mem_coe.mp hc')
  have h1 : (NCu L R).card ≤ (PR R \ Missed R).card :=
    Finset.card_le_card_of_injOn psi (fun c hc => psi_mem hc) hinj
  have h2 := Finset.card_sdiff_add_card_eq_card (missed_sub R)
  rw [missed_card] at h2
  omega

/-- The counting inequality: non-coprime cells of an `L × R` rectangle against coprime pairs. -/
theorem nc_le (L R : ℕ) :
    (NC L R).card ≤ (PR L).card + (PR R).card + (if 2 ≤ L ∧ 2 ≤ R then 1 else 0) := by
  have hsub : NC L R ⊆ NCu L R ∪ ((NCu R L).image Prod.swap ∪ Dg (min L R)) := by
    rintro ⟨l, r⟩ hc
    simp only [NC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    obtain ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, hnc⟩ := hc
    rw [Finset.mem_union, Finset.mem_union]
    rcases Nat.lt_trichotomy l r with h | h | h
    · left
      simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hl1, hlL⟩, hr1, hrR⟩, h, hnc⟩
    · right; right
      subst h
      rw [Dg, Finset.mem_image]
      refine ⟨l, ?_, rfl⟩
      rw [Finset.mem_Icc]
      have h1 : l ≠ 1 := by
        rintro rfl
        exact hnc (Nat.coprime_one_left 1)
      omega
    · right; left
      rw [Finset.mem_image]
      refine ⟨(r, l), ?_, rfl⟩
      simp only [NCu, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hr1, hrR⟩, hl1, hlL⟩, h, fun hcop => hnc hcop.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (NCu L R) ((NCu R L).image Prod.swap ∪ Dg (min L R))
  have h3 := Finset.card_union_le ((NCu R L).image Prod.swap) (Dg (min L R))
  have h4 : ((NCu R L).image Prod.swap).card ≤ (NCu R L).card := Finset.card_image_le
  have h5 : (Dg (min L R)).card ≤ min L R + 1 - 2 := by
    have h := Finset.card_image_le (s := Finset.Icc 2 (min L R)) (f := fun g : ℕ => (g, g))
    rw [Nat.card_Icc] at h
    exact h
  have h6 := ncu_le L R
  have h7 := ncu_le R L
  split_ifs with h
  · omega
  · omega



/-! ### Lemma 3.3 in index form

One line of step `d` through `x`. The centre has index `L`. A member is a cell `(l, r)`: it
covers the indices `L - l, …, L + r`. `IPall C L R` is the set of index pairs `i < j`, both
different from `L`, at coprime distances from `L`, not in progression with `L`, and covered by
a cell of `C`. `lemmaB`: `|C| ≤ |IPall C L R| + [2 ≤ L and 2 ≤ R]`. -/

/-- Coprime pairs `(p, q)` with `1 ≤ p < q ≤ n` and `3 ≤ q`. -/
def PL (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 3 n)).filter (fun c => c.1 < c.2 ∧ Nat.Coprime c.1 c.2)

def OneQ (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 3 n).image (fun q => (1, q))

theorem pl_card (n : ℕ) : (PR n).card + (n - 2) ≤ (PL n).card := by
  have hsub : PR n ∪ OneQ n ⊆ PL n := by
    intro c hc
    rw [Finset.mem_union] at hc
    rcases hc with hc | hc
    · simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
      simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hc
      exact ⟨⟨⟨by omega, h2⟩, by omega, h4⟩, h5, h6⟩
    · rw [OneQ, Finset.mem_image] at hc
      obtain ⟨q, hq, rfl⟩ := hc
      rw [Finset.mem_Icc] at hq
      simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨le_refl 1, by omega⟩, hq.1, hq.2⟩, by omega, Nat.coprime_one_left q⟩
  have hdisj : Disjoint (PR n) (OneQ n) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [OneQ, Finset.mem_image] at hc'
    obtain ⟨q, hq, rfl⟩ := hc'
    simp only [PR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    omega
  have h1 := Finset.card_le_card hsub
  have h2 : (OneQ n).card = n + 1 - 3 := by
    rw [OneQ, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Icc]
  rw [Finset.card_union_of_disjoint hdisj, h2] at h1
  omega

def IPall (C : Finset (ℕ × ℕ)) (L R : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + R + 1)) ×ˢ (Finset.range (L + R + 1))).filter (fun p =>
    p.1 < p.2 ∧ p.1 ≠ L ∧ p.2 ≠ L ∧
    Nat.Coprime ((p.1 - L) + (L - p.1)) ((p.2 - L) + (L - p.2)) ∧
    ¬ (p.1 + p.2 = 2 * L ∨ p.1 + L = 2 * p.2 ∨ L + p.2 = 2 * p.1) ∧
    ∃ c ∈ C, L - c.1 ≤ p.1 ∧ p.2 ≤ L + c.2)

/-- Cells with both sides present and coprime. -/
def Ccop (C : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  C.filter (fun c => 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ Nat.Coprime c.1 c.2)

def I1 (C : Finset (ℕ × ℕ)) (L : ℕ) : Finset (ℕ × ℕ) :=
  (Ccop C).image (fun c => (L - c.1, L + c.2))

def I2 (L : ℕ) : Finset (ℕ × ℕ) := (PL L).image (fun c => (L - c.2, L - c.1))

def I3 (L R : ℕ) : Finset (ℕ × ℕ) := (PL R).image (fun c => (L + c.1, L + c.2))

def AxL (L : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 3 L).image (fun l => (l, 0))

def AxR (R : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 3 R).image (fun r => (0, r))

theorem coprime_double {p q : ℕ} (h : Nat.Coprime p q) (hq : q = 2 * p) : q = 2 := by
  have h1 : p ∣ Nat.gcd p q := Nat.dvd_gcd (dvd_refl p) ⟨2, by omega⟩
  have h2 : Nat.gcd p q = 1 := h
  rw [h2] at h1
  have h3 := Nat.dvd_one.mp h1
  omega

theorem i1_card (C : Finset (ℕ × ℕ)) (L : ℕ) (hL : ∀ c ∈ C, c.1 ≤ L) :
    (I1 C L).card = (Ccop C).card := by
  rw [I1]
  apply Finset.card_image_of_injOn
  rintro ⟨l, r⟩ h ⟨l', r'⟩ h' heq
  have h1 := hL _ (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
  have h2 := hL _ (Finset.mem_filter.mp (Finset.mem_coe.mp h')).1
  simp only [Prod.mk.injEq] at heq h1 h2 ⊢
  omega

theorem i2_card (L : ℕ) : (I2 L).card = (PL L).card := by
  rw [I2]
  apply Finset.card_image_of_injOn
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' heq
  have h1 := Finset.mem_coe.mp h
  have h2 := Finset.mem_coe.mp h'
  simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
  simp only [Prod.mk.injEq] at heq ⊢
  omega

theorem i3_card (L R : ℕ) : (I3 L R).card = (PL R).card := by
  rw [I3]
  apply Finset.card_image_of_injOn
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' heq
  simp only [Prod.mk.injEq] at heq ⊢
  omega

theorem i1_sub (C : Finset (ℕ × ℕ)) (L R : ℕ) (hC : ∀ c ∈ C, 3 ≤ c.1 + c.2)
    (hL : ∀ c ∈ C, c.1 ≤ L) (hR : ∀ c ∈ C, c.2 ≤ R) : I1 C L ⊆ IPall C L R := by
  intro p hp
  rw [I1, Finset.mem_image] at hp
  obtain ⟨⟨l, r⟩, hc, rfl⟩ := hp
  rw [Ccop, Finset.mem_filter] at hc
  obtain ⟨hcC, hl1, hr1, hcop⟩ := hc
  have h3 := hC _ hcC
  have hlL := hL _ hcC
  have hrR := hR _ hcC
  simp only at hl1 hr1 hcop h3 hlL hrR
  simp only [IPall, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_, ?_, ⟨(l, r), hcC, le_refl _, le_refl _⟩⟩
  · have e1 : L - l - L + (L - (L - l)) = l := by omega
    have e2 : L + r - L + (L - (L + r)) = r := by omega
    rw [e1, e2]
    exact hcop
  · intro h
    have hlr : l = r := by omega
    rw [hlr] at hcop
    have h5 := (Nat.coprime_self r).mp hcop
    omega

theorem i2_sub (C : Finset (ℕ × ℕ)) (L R : ℕ) (hLa : ∃ c ∈ C, c.1 = L) :
    I2 L ⊆ IPall C L R := by
  intro p hp
  rw [I2, Finset.mem_image] at hp
  obtain ⟨⟨p, q⟩, hc, rfl⟩ := hp
  simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
  obtain ⟨⟨⟨hp1, hpL⟩, hq3, hqL⟩, hpq, hcop⟩ := hc
  obtain ⟨⟨l₀, r₀⟩, hc₀, hl₀⟩ := hLa
  simp only at hl₀
  simp only [IPall, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_, ?_, ⟨(l₀, r₀), hc₀, ?_, ?_⟩⟩
  · have e1 : L - q - L + (L - (L - q)) = q := by omega
    have e2 : L - p - L + (L - (L - p)) = p := by omega
    rw [e1, e2]
    exact hcop.symm
  · intro h
    have hq2 : q = 2 * p := by omega
    have h5 := coprime_double hcop hq2
    omega
  · show L - l₀ ≤ L - q
    omega
  · show L - p ≤ L + r₀
    omega

theorem i3_sub (C : Finset (ℕ × ℕ)) (L R : ℕ) (hRa : ∃ c ∈ C, c.2 = R) :
    I3 L R ⊆ IPall C L R := by
  intro p hp
  rw [I3, Finset.mem_image] at hp
  obtain ⟨⟨p, q⟩, hc, rfl⟩ := hp
  simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
  obtain ⟨⟨⟨hp1, hpL⟩, hq3, hqL⟩, hpq, hcop⟩ := hc
  obtain ⟨⟨l₁, r₁⟩, hc₁, hr₁⟩ := hRa
  simp only at hr₁
  simp only [IPall, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_, ?_, ⟨(l₁, r₁), hc₁, ?_, ?_⟩⟩
  · have e1 : L + p - L + (L - (L + p)) = p := by omega
    have e2 : L + q - L + (L - (L + q)) = q := by omega
    rw [e1, e2]
    exact hcop
  · intro h
    have hq2 : q = 2 * p := by omega
    have h5 := coprime_double hcop hq2
    omega
  · show L - l₁ ≤ L + p
    omega
  · show L + q ≤ L + r₁
    omega

theorem disj1 (C : Finset (ℕ × ℕ)) (L R : ℕ) (hL : ∀ c ∈ C, c.1 ≤ L) :
    Disjoint (I1 C L) (I2 L ∪ I3 L R) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [I1, Finset.mem_image] at hp
  obtain ⟨⟨l, r⟩, hc, rfl⟩ := hp
  rw [Ccop, Finset.mem_filter] at hc
  have hlL := hL _ hc.1
  obtain ⟨-, hl1, hr1, -⟩ := hc
  rw [Finset.mem_union] at hq
  rcases hq with hq | hq
  · rw [I2, Finset.mem_image] at hq
    obtain ⟨⟨p', q'⟩, hpq, heq⟩ := hq
    simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    simp only [Prod.mk.injEq] at heq hl1 hr1 hlL
    omega
  · rw [I3, Finset.mem_image] at hq
    obtain ⟨⟨p', q'⟩, hpq, heq⟩ := hq
    simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    simp only [Prod.mk.injEq] at heq hl1 hr1 hlL
    omega

theorem disj2 (L R : ℕ) : Disjoint (I2 L) (I3 L R) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [I2, Finset.mem_image] at hp
  obtain ⟨⟨p₁, q₁⟩, h1, rfl⟩ := hp
  rw [I3, Finset.mem_image] at hq
  obtain ⟨⟨p₂, q₂⟩, h2, heq⟩ := hq
  simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
  simp only [Prod.mk.injEq] at heq
  omega

theorem cover (C : Finset (ℕ × ℕ)) (L R : ℕ) (hC : ∀ c ∈ C, 3 ≤ c.1 + c.2)
    (hL : ∀ c ∈ C, c.1 ≤ L) (hR : ∀ c ∈ C, c.2 ≤ R) :
    C ⊆ Ccop C ∪ (AxL L ∪ (AxR R ∪ NC L R)) := by
  rintro ⟨l, r⟩ hc
  have h3 := hC _ hc
  have hl := hL _ hc
  have hr := hR _ hc
  simp only at h3 hl hr
  by_cases hl0 : l = 0
  · apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [AxR, Finset.mem_image]
    exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, hr⟩, by rw [hl0]⟩
  · by_cases hr0 : r = 0
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      rw [AxL, Finset.mem_image]
      exact ⟨l, Finset.mem_Icc.mpr ⟨by omega, hl⟩, by rw [hr0]⟩
    · by_cases hcop : Nat.Coprime l r
      · apply Finset.mem_union_left
        rw [Ccop, Finset.mem_filter]
        exact ⟨hc, by omega, by omega, hcop⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        simp only [NC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, hl⟩, by omega, hr⟩, hcop⟩

theorem lemmaB (C : Finset (ℕ × ℕ)) (L R : ℕ) (hC : ∀ c ∈ C, 3 ≤ c.1 + c.2)
    (hL : ∀ c ∈ C, c.1 ≤ L) (hR : ∀ c ∈ C, c.2 ≤ R)
    (hLa : ∃ c ∈ C, c.1 = L) (hRa : ∃ c ∈ C, c.2 = R) :
    C.card ≤ (IPall C L R).card + (if 2 ≤ L ∧ 2 ≤ R then 1 else 0) := by
  have h1 := Finset.card_le_card (cover C L R hC hL hR)
  have h2 := Finset.card_union_le (Ccop C) (AxL L ∪ (AxR R ∪ NC L R))
  have h3 := Finset.card_union_le (AxL L) (AxR R ∪ NC L R)
  have h4 := Finset.card_union_le (AxR R) (NC L R)
  have h5 : (AxL L).card ≤ L + 1 - 3 := by
    have h := Finset.card_image_le (s := Finset.Icc 3 L) (f := fun l : ℕ => ((l, 0) : ℕ × ℕ))
    rw [Nat.card_Icc] at h
    exact h
  have h6 : (AxR R).card ≤ R + 1 - 3 := by
    have h := Finset.card_image_le (s := Finset.Icc 3 R) (f := fun r : ℕ => ((0, r) : ℕ × ℕ))
    rw [Nat.card_Icc] at h
    exact h
  have h7 : (I1 C L ∪ (I2 L ∪ I3 L R)).card ≤ (IPall C L R).card :=
    Finset.card_le_card (Finset.union_subset (i1_sub C L R hC hL hR)
      (Finset.union_subset (i2_sub C L R hLa) (i3_sub C L R hRa)))
  rw [Finset.card_union_of_disjoint (disj1 C L R hL), Finset.card_union_of_disjoint (disj2 L R),
    i1_card C L hL, i2_card, i3_card] at h7
  have h8 := nc_le L R
  have h9 := pl_card L
  have h10 := pl_card R
  split_ifs at h8 ⊢ <;> omega


/-! ### The lines through `x`

A member with at least 4 elements that is a progression has a step `d`, `l` terms below `x` and
`r` terms above: the parameter `(d, (l, r))`. For a fixed `d` the cells `(l, r)` form one line.
`Gset` holds the covered triples `{x, u, v}` that are not progressions, as `(g, (u, v))` with
`u < v` and `g` the gcd of the two distances from `x`. Lemma 3.3 on each line and a sum over
`d` give `|Par| ≤ |Gset| + ⌊(N-1)/4⌋`. -/

/-- The progression with first term `a`, step `d` and `k` terms. -/
def apw (a d k : ℕ) : Finset ℕ := (Finset.range k).image (fun i => a + i * d)

/-- Three members of a progression with at most 3 elements: the middle one is the average. -/
theorem ap3 {T : Finset ℕ} (h : IsAP T) (hc : T.card ≤ 3) {p q r : ℕ} (hp : p ∈ T) (hq : q ∈ T)
    (hr : r ∈ T) (hpq : p < q) (hqr : q < r) : p + r = 2 * q := by
  obtain ⟨d, hd, hD1, hD2⟩ := ap_props h
  obtain ⟨c₁, h1⟩ := hD1 p hp q hq hpq.le
  obtain ⟨c₂, h2⟩ := hD1 q hq r hr hqr.le
  have hc1 : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | h0
    · rw [h0] at h1; omega
    · exact h0
  have hc2 : 1 ≤ c₂ := by
    rcases Nat.eq_zero_or_pos c₂ with h0 | h0
    · rw [h0] at h2; omega
    · exact h0
  have hsub : (Finset.range (c₁ + c₂ + 1)).image (fun t => p + t * d) ⊆ T := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    rw [Finset.mem_range] at ht
    have h3 : t * d ≤ (c₁ + c₂) * d := Nat.mul_le_mul_right d (by omega)
    have h4 : (c₁ + c₂) * d = d * c₁ + d * c₂ := by ring
    exact hD2 p hp r hr (p + t * d) (by omega) (by omega)
      ⟨t, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
  have hinj : Function.Injective (fun t => p + t * d) := by
    intro a b hab
    have hab' : p + a * d = p + b * d := hab
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h5
  have h6 : c₁ = 1 := by omega
  have h7 : c₂ = 1 := by omega
  rw [h6] at h1
  rw [h7] at h2
  omega

theorem dist_mul (a d i L : ℕ) :
    (a + i * d - (a + L * d)) + (a + L * d - (a + i * d)) = ((i - L) + (L - i)) * d := by
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left, Nat.add_mul, Nat.sub_mul, Nat.sub_mul]

theorem mul_lt_of_lt {d i j : ℕ} (hd : 0 < d) (h : i < j) : i * d < j * d := by
  have h1 : (i + 1) * d ≤ j * d := Nat.mul_le_mul_right d h
  have h2 : (i + 1) * d = i * d + d := by ring
  omega

theorem mem_apw_line {x d l r L i : ℕ} (hLd : L * d < x) (hl : l ≤ L) (h1 : L - l ≤ i)
    (h2 : i ≤ L + r) : (x - L * d) + i * d ∈ apw (x - l * d) d (l + r + 1) := by
  rw [apw, Finset.mem_image]
  refine ⟨i - (L - l), Finset.mem_range.mpr (by omega), ?_⟩
  have e1 : (L - l) * d = L * d - l * d := Nat.sub_mul L l d
  have e2 : (i - (L - l)) * d = i * d - (L - l) * d := Nat.sub_mul i (L - l) d
  have e3 : l * d ≤ L * d := Nat.mul_le_mul_right d hl
  have e4 : (L - l) * d ≤ i * d := Nat.mul_le_mul_right d h1
  show x - l * d + (i - (L - l)) * d = x - L * d + i * d
  omega

/-- Parameters `(d, (l, r))` of the members: step `d`, `l` terms below `x`, `r` terms above. -/
def Par (N x : ℕ) (Z : Finset (Finset ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)))).filter (fun p =>
    1 ≤ p.1 ∧ 3 ≤ p.2.1 + p.2.2 ∧ p.2.1 * p.1 < x ∧ x + p.2.2 * p.1 ≤ N ∧
      apw (x - p.2.1 * p.1) p.1 (p.2.1 + p.2.2 + 1) ∈ Z)

open Classical in
/-- Covered triples `{x, u, v}` that are not progressions, as `(g, (u, v))`. -/
noncomputable def Gset (N x : ℕ) (Z : Finset (Finset ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))).filter (fun g =>
    g.2.1 < g.2.2 ∧ g.2.1 ≠ x ∧ g.2.2 ≠ x ∧
    Nat.gcd ((g.2.1 - x) + (x - g.2.1)) ((g.2.2 - x) + (x - g.2.2)) = g.1 ∧
    ¬ IsAP ({x, g.2.1, g.2.2} : Finset ℕ) ∧ ∃ z ∈ Z, g.2.1 ∈ z ∧ g.2.2 ∈ z)

/-- The cells on the line of step `d`. -/
def Cd (N x : ℕ) (Z : Finset (Finset ℕ)) (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Par N x Z).filter (fun p => p.1 = d)).image (fun p => p.2)

theorem mem_Cd {N x : ℕ} {Z : Finset (Finset ℕ)} {d l r : ℕ} :
    (l, r) ∈ Cd N x Z d ↔ (d, l, r) ∈ Par N x Z := by
  rw [Cd, Finset.mem_image]
  constructor
  · rintro ⟨⟨d', l', r'⟩, hp, heq⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hp, hd'⟩ := hp
    simp only [Prod.mk.injEq] at heq
    have hd'' : d' = d := hd'
    obtain ⟨h1, h2⟩ := heq
    rw [← hd'', ← h1, ← h2]
    exact hp
  · intro h
    exact ⟨(d, l, r), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem par_facts {N x : ℕ} {Z : Finset (Finset ℕ)} {d l r : ℕ} (h : (d, l, r) ∈ Par N x Z) :
    d < N + 1 ∧ 1 ≤ d ∧ 3 ≤ l + r ∧ l * d < x ∧ x + r * d ≤ N ∧
      apw (x - l * d) d (l + r + 1) ∈ Z := by
  simp only [Par, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  exact ⟨h.1.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem z_le_par (N x : ℕ) (Z : Finset (Finset ℕ))
    (hZ : ∀ z ∈ Z, z ⊆ Finset.Icc 1 N ∧ x ∈ z ∧ 4 ≤ z.card ∧ IsAP z) :
    Z.card ≤ (Par N x Z).card := by
  have hsub : Z ⊆ (Par N x Z).image
      (fun p => apw (x - p.2.1 * p.1) p.1 (p.2.1 + p.2.2 + 1)) := by
    intro z hz
    obtain ⟨hzs, hxz, hcard, hap⟩ := hZ z hz
    obtain ⟨a, d, k, hk, hd, hzeq⟩ := hap
    have hzeq' : z = apw a d k := hzeq
    have hk4 : 4 ≤ k := by
      have h1 : z.card ≤ (Finset.range k).card := by
        rw [hzeq]
        exact Finset.card_image_le
      rw [Finset.card_range] at h1
      omega
    have hmem : ∀ i, i < k → a + i * d ∈ z := by
      intro i hi
      rw [hzeq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hbd : ∀ i, i < k → 1 ≤ a + i * d ∧ a + i * d ≤ N :=
      fun i hi => Finset.mem_Icc.mp (hzs (hmem i hi))
    obtain ⟨l, hl, hlx⟩ : ∃ l, l < k ∧ a + l * d = x := by
      rw [hzeq] at hxz
      obtain ⟨l, hl, hlx⟩ := Finset.mem_image.mp hxz
      exact ⟨l, Finset.mem_range.mp hl, hlx⟩
    have h0 := hbd 0 (by omega)
    have h1 := hbd 1 (by omega)
    have hk1 := hbd (k - 1) (by omega)
    have hxl := hbd l hl
    have e1 : l ≤ l * d := Nat.le_mul_of_pos_right l hd
    have e3 : (k - 1 - l) * d = (k - 1) * d - l * d := Nat.sub_mul (k - 1) l d
    have e4 : l * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have e5 : k - 1 - l ≤ (k - 1 - l) * d := Nat.le_mul_of_pos_right (k - 1 - l) hd
    have ha : x - l * d = a := by omega
    have hk' : l + (k - 1 - l) + 1 = k := by omega
    rw [Finset.mem_image]
    refine ⟨(d, (l, k - 1 - l)), ?_, ?_⟩
    · simp only [Par, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rw [ha, hk']
      refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, ?_⟩
      rw [← hzeq']
      exact hz
    · show apw (x - l * d) d (l + (k - 1 - l) + 1) = z
      rw [ha, hk', hzeq']
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem line_le (N x : ℕ) (Z : Finset (Finset ℕ)) (d : ℕ) :
    ((Par N x Z).filter (fun p => p.1 = d)).card ≤
      ((Gset N x Z).filter (fun g => g.1 = d)).card +
        (if 1 ≤ d ∧ 4 * d ≤ N - 1 then 1 else 0) := by
  have hfib : ((Par N x Z).filter (fun p => p.1 = d)).card = (Cd N x Z d).card := by
    rw [Cd]
    symm
    apply Finset.card_image_of_injOn
    intro p hp p' hp' heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
    exact Prod.ext (h1.trans h2.symm) heq
  rw [hfib]
  by_cases hne : (Cd N x Z d).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨c₀, hc₀, hL⟩ := Finset.exists_max_image (Cd N x Z d) (fun c => c.1) hne
  obtain ⟨c₁, hc₁, hR⟩ := Finset.exists_max_image (Cd N x Z d) (fun c => c.2) hne
  obtain ⟨L, r₀⟩ := c₀
  obtain ⟨l₁, R⟩ := c₁
  have hL' : ∀ c ∈ Cd N x Z d, c.1 ≤ L := fun c hc => hL c hc
  have hR' : ∀ c ∈ Cd N x Z d, c.2 ≤ R := fun c hc => hR c hc
  obtain ⟨hdN, hd1, -, hLd, -, -⟩ := par_facts (mem_Cd.mp hc₀)
  obtain ⟨-, -, -, -, hRd, -⟩ := par_facts (mem_Cd.mp hc₁)
  have hC3 : ∀ c ∈ Cd N x Z d, 3 ≤ c.1 + c.2 := by
    rintro ⟨l, r⟩ hc
    exact (par_facts (mem_Cd.mp hc)).2.2.1
  have hB := lemmaB (Cd N x Z d) L R hC3 hL' hR' ⟨(L, r₀), hc₀, rfl⟩ ⟨(l₁, R), hc₁, rfl⟩
  have hinj : (IPall (Cd N x Z d) L R).card ≤
      ((Gset N x Z).filter (fun g => g.1 = d)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (d, ((x - L * d) + p.1 * d, (x - L * d) + p.2 * d))) ?_ ?_
    · rintro ⟨i, j⟩ hp0
      have hp : (i, j) ∈ IPall (Cd N x Z d) L R := hp0
      simp only [IPall, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      show (d, ((x - L * d) + i * d, (x - L * d) + j * d)) ∈
        (Gset N x Z).filter (fun g => g.1 = d)
      obtain ⟨⟨hi, hj⟩, hij, hiL, hjL, hcop, hbad, ⟨⟨l, r⟩, hc, hli, hjr⟩⟩ := hp
      obtain ⟨-, -, -, -, -, hzZ⟩ := par_facts (mem_Cd.mp hc)
      have hlL : l ≤ L := hL' _ hc
      have hli' : L - l ≤ i := hli
      have hjr' : j ≤ L + r := hjr
      have a1 : i * d < j * d := mul_lt_of_lt hd1 hij
      have a2 : j * d ≤ (L + R) * d := Nat.mul_le_mul_right d (by omega)
      have a3 : (L + R) * d = L * d + R * d := Nat.add_mul L R d
      have hxe : x - L * d + L * d = x := by omega
      have hiL' : i * d ≠ L * d := fun h => hiL (Nat.eq_of_mul_eq_mul_right hd1 h)
      have hjL' : j * d ≠ L * d := fun h => hjL (Nat.eq_of_mul_eq_mul_right hd1 h)
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      simp only [Gset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨⟨hdN, ⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by omega,
        ?_, ?_, ?_⟩
      · have g1 := dist_mul (x - L * d) d i L
        have g2 := dist_mul (x - L * d) d j L
        rw [hxe] at g1 g2
        rw [g1, g2, Nat.gcd_mul_right]
        have hc1 : Nat.gcd (i - L + (L - i)) (j - L + (L - j)) = 1 := hcop
        rw [hc1, Nat.one_mul]
      · intro hap
        have hT : ({x, x - L * d + i * d, x - L * d + j * d} : Finset ℕ).card ≤ 3 :=
          Finset.card_le_three
        have mx : x ∈ ({x, x - L * d + i * d, x - L * d + j * d} : Finset ℕ) := by simp
        have mu : x - L * d + i * d ∈
            ({x, x - L * d + i * d, x - L * d + j * d} : Finset ℕ) := by simp
        have mv : x - L * d + j * d ∈
            ({x, x - L * d + i * d, x - L * d + j * d} : Finset ℕ) := by simp
        apply hbad
        have b1 : (i + j) * d = i * d + j * d := Nat.add_mul i j d
        have b2 : (i + L) * d = i * d + L * d := Nat.add_mul i L d
        have b3 : (L + j) * d = L * d + j * d := Nat.add_mul L j d
        have b4 : (2 * L) * d = 2 * (L * d) := Nat.mul_assoc 2 L d
        have b5 : (2 * j) * d = 2 * (j * d) := Nat.mul_assoc 2 j d
        have b6 : (2 * i) * d = 2 * (i * d) := Nat.mul_assoc 2 i d
        rcases Nat.lt_or_gt_of_ne hiL with h | h
        · have hi' := mul_lt_of_lt hd1 h
          rcases Nat.lt_or_gt_of_ne hjL with h' | h'
          · have hj' := mul_lt_of_lt hd1 h'
            have e := ap3 hap hT mu mv mx (by omega) (by omega)
            right; left
            exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
          · have hj' := mul_lt_of_lt hd1 h'
            have e := ap3 hap hT mu mx mv (by omega) (by omega)
            left
            exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
        · have hi' := mul_lt_of_lt hd1 h
          have e := ap3 hap hT mx mu mv (by omega) (by omega)
          right; right
          exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
      · exact ⟨apw (x - l * d) d (l + r + 1), hzZ,
          mem_apw_line hLd hlL (by omega) (by omega),
          mem_apw_line hLd hlL (by omega) (by omega)⟩
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' heq
      simp only [Prod.mk.injEq, true_and] at heq
      obtain ⟨h1, h2⟩ := heq
      have e1 : i * d = i' * d := by omega
      have e2 : j * d = j' * d := by omega
      rw [Nat.eq_of_mul_eq_mul_right hd1 e1, Nat.eq_of_mul_eq_mul_right hd1 e2]
  have heps : (if 2 ≤ L ∧ 2 ≤ R then 1 else 0) ≤ (if 1 ≤ d ∧ 4 * d ≤ N - 1 then 1 else 0) := by
    by_cases h1 : 2 ≤ L ∧ 2 ≤ R
    · have h2 : 1 ≤ d ∧ 4 * d ≤ N - 1 := by
        have e1 : 2 * d ≤ L * d := Nat.mul_le_mul_right d h1.1
        have e2 : 2 * d ≤ R * d := Nat.mul_le_mul_right d h1.2
        constructor <;> omega
      simp only [if_pos h1, if_pos h2, le_refl]
    · rw [if_neg h1]
      exact Nat.zero_le _
  exact le_trans hB (Nat.add_le_add hinj heps)

theorem par_le_g (N x : ℕ) (Z : Finset (Finset ℕ)) :
    (Par N x Z).card ≤ (Gset N x Z).card + (N - 1) / 4 := by
  have h1 : (Par N x Z).card =
      ∑ d ∈ Finset.range (N + 1), ((Par N x Z).filter (fun p => p.1 = d)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [Par, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hp
    exact hp.1.1
  have h2 : (Gset N x Z).card =
      ∑ d ∈ Finset.range (N + 1), ((Gset N x Z).filter (fun g => g.1 = d)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro g hg
    simp only [Gset, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hg
    exact hg.1.1
  have h3 : ∑ d ∈ Finset.range (N + 1), (if 1 ≤ d ∧ 4 * d ≤ N - 1 then 1 else 0) ≤
      (N - 1) / 4 := by
    rw [← Finset.card_filter]
    have hsub : (Finset.range (N + 1)).filter (fun d => 1 ≤ d ∧ 4 * d ≤ N - 1) ⊆
        Finset.Icc 1 ((N - 1) / 4) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨-, hd1, hd2⟩ := hd
      rw [Finset.mem_Icc]
      omega
    have h4 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h4
    omega
  rw [h1, h2]
  calc ∑ d ∈ Finset.range (N + 1), ((Par N x Z).filter (fun p => p.1 = d)).card
      ≤ ∑ d ∈ Finset.range (N + 1), (((Gset N x Z).filter (fun g => g.1 = d)).card +
          (if 1 ≤ d ∧ 4 * d ≤ N - 1 then 1 else 0)) :=
        Finset.sum_le_sum (fun d _ => line_le N x Z d)
    _ = ∑ d ∈ Finset.range (N + 1), ((Gset N x Z).filter (fun g => g.1 = d)).card +
          ∑ d ∈ Finset.range (N + 1), (if 1 ≤ d ∧ 4 * d ≤ N - 1 then 1 else 0) :=
        Finset.sum_add_distrib
    _ ≤ ∑ d ∈ Finset.range (N + 1), ((Gset N x Z).filter (fun g => g.1 = d)).card +
          (N - 1) / 4 := Nat.add_le_add_left h3 _


/-! ### Triples through `x` and the bound for progression members -/

/-- The sets through `x` inside `{1, …, N}` with at most 3 elements. -/
def Uset (N x : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 N).powerset).filter (fun T => x ∈ T ∧ T.card ≤ 3)

open Classical in
/-- The sets of `Uset` that are not progressions and lie inside a member of `Z`. None of them
can be a member of the family. -/
noncomputable def Kset (N x : ℕ) (Z : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (Uset N x).filter (fun T => ¬ IsAP T ∧ ∃ z ∈ Z, T ⊆ z)

theorem card_U_le (N x : ℕ) (hx : x ∈ Finset.Icc 1 N) : (Uset N x).card ≤ N.choose 2 + 1 := by
  obtain ⟨E, hE⟩ : ∃ E, E = (Finset.Icc 1 N).erase x := ⟨_, rfl⟩
  have hEc : E.card = N - 1 := by
    rw [hE, Finset.card_erase_of_mem hx, Nat.card_Icc]
    omega
  have hsub : Uset N x ⊆
      (E.powersetCard 0 ∪ (E.powersetCard 1 ∪ E.powersetCard 2)).image (insert x) := by
    intro T hT
    rw [Uset, Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTs, hxT, hc⟩ := hT
    rw [Finset.mem_image]
    refine ⟨T.erase x, ?_, Finset.insert_erase hxT⟩
    have hc' : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hxT
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hxT⟩
    have hsubE : T.erase x ⊆ E := by
      rw [hE]
      exact Finset.erase_subset_erase x hTs
    simp only [Finset.mem_union, Finset.mem_powersetCard]
    have h012 : (T.erase x).card = 0 ∨ (T.erase x).card = 1 ∨ (T.erase x).card = 2 := by omega
    rcases h012 with h | h | h
    · exact Or.inl ⟨hsubE, h⟩
    · exact Or.inr (Or.inl ⟨hsubE, h⟩)
    · exact Or.inr (Or.inr ⟨hsubE, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 : ((E.powersetCard 0 ∪ (E.powersetCard 1 ∪ E.powersetCard 2)).image (insert x)).card ≤
      (E.powersetCard 0 ∪ (E.powersetCard 1 ∪ E.powersetCard 2)).card := Finset.card_image_le
  have h3 := Finset.card_union_le (E.powersetCard 0) (E.powersetCard 1 ∪ E.powersetCard 2)
  have h4 := Finset.card_union_le (E.powersetCard 1) (E.powersetCard 2)
  have c0 : (E.powersetCard 0).card = 1 := by
    rw [Finset.card_powersetCard, Nat.choose_zero_right]
  have c1 : (E.powersetCard 1).card = N - 1 := by
    rw [Finset.card_powersetCard, hEc, Nat.choose_one_right]
  have c2 : (E.powersetCard 2).card = (N - 1).choose 2 := by
    rw [Finset.card_powersetCard, hEc]
  have hch : N.choose 2 = (N - 1) + (N - 1).choose 2 := by
    have hN : 1 ≤ N := by
      have h := Finset.mem_Icc.mp hx
      omega
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h := Nat.choose_succ_succ' M 1
    rw [Nat.choose_one_right] at h
    rw [Nat.add_sub_cancel]
    exact h
  omega

theorem g_le_k (N x : ℕ) (hx : x ∈ Finset.Icc 1 N) (Z : Finset (Finset ℕ))
    (hZ : ∀ z ∈ Z, x ∈ z) : (Gset N x Z).card ≤ (Kset N x Z).card := by
  apply Finset.card_le_card_of_injOn (fun g => ({x, g.2.1, g.2.2} : Finset ℕ))
  · rintro ⟨d, u, v⟩ hg0
    have hg : (d, u, v) ∈ Gset N x Z := hg0
    simp only [Gset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hg
    obtain ⟨⟨-, ⟨hu1, hu2⟩, hv1, hv2⟩, huv, hux, hvx, -, hnap, z, hz, huz, hvz⟩ := hg
    have hgoal : ({x, u, v} : Finset ℕ) ∈ Kset N x Z := by
      simp only [Kset, Uset, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, by simp, Finset.card_le_three⟩, hnap, z, hz, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h
        · rw [h]; exact hx
        · rw [h]; exact Finset.mem_Icc.mpr ⟨hu1, hu2⟩
        · rw [h]; exact Finset.mem_Icc.mpr ⟨hv1, hv2⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h
        · rw [h]; exact hZ z hz
        · rw [h]; exact huz
        · rw [h]; exact hvz
    exact hgoal
  · rintro ⟨d, u, v⟩ hg ⟨d', u', v'⟩ hg' heq
    have hg1 := Finset.mem_coe.mp hg
    have hg2 := Finset.mem_coe.mp hg'
    simp only [Gset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hg1 hg2
    obtain ⟨-, huv, hux, hvx, hgcd, -⟩ := hg1
    obtain ⟨-, huv', hux', hvx', hgcd', -⟩ := hg2
    have heq' : ({x, u, v} : Finset ℕ) = {x, u', v'} := heq
    have m1 : u ∈ ({x, u', v'} : Finset ℕ) := by rw [← heq']; simp
    have m2 : v ∈ ({x, u', v'} : Finset ℕ) := by rw [← heq']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have hu : u = u' := by omega
    have hv : v = v' := by omega
    rw [← hu, ← hv] at hgcd'
    have hd : d = d' := hgcd.symm.trans hgcd'
    rw [hd, hu, hv]

/-- The bound when every member with at least 4 elements is a progression. -/
theorem ap_only (N : ℕ) (A : Finset (Finset ℕ)) (hA : IsArithInterFamily N A) (x : ℕ)
    (hx : ∀ S ∈ A, x ∈ S) (hlarge : ∀ S ∈ A, 4 ≤ S.card → IsAP S) :
    A.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  classical
  obtain ⟨hA1, hA2⟩ := hA
  rcases A.eq_empty_or_nonempty with hAe | ⟨S₀, hS₀⟩
  · rw [hAe, Finset.card_empty]
    exact Nat.zero_le _
  have hxN : x ∈ Finset.Icc 1 N := Finset.mem_powerset.mp (hA1 hS₀) (hx S₀ hS₀)
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = A.filter (fun S => 4 ≤ S.card) := ⟨_, rfl⟩
  obtain ⟨Sm, hSmdef⟩ : ∃ Sm, Sm = A.filter (fun S => ¬ 4 ≤ S.card) := ⟨_, rfl⟩
  have hZ : ∀ z ∈ Z, z ⊆ Finset.Icc 1 N ∧ x ∈ z ∧ 4 ≤ z.card ∧ IsAP z := by
    intro z hz
    rw [hZdef, Finset.mem_filter] at hz
    exact ⟨Finset.mem_powerset.mp (hA1 hz.1), hx z hz.1, hz.2, hlarge z hz.1 hz.2⟩
  have hsplit : Z.card + Sm.card = A.card := by
    rw [hZdef, hSmdef]
    exact Finset.card_filter_add_card_filter_not _
  have hsmallU : Sm ∪ Kset N x Z ⊆ Uset N x := by
    intro T hT
    rw [Finset.mem_union] at hT
    rcases hT with hT | hT
    · rw [hSmdef, Finset.mem_filter] at hT
      rw [Uset, Finset.mem_filter]
      have h3 := hT.2
      exact ⟨hA1 hT.1, hx T hT.1, by omega⟩
    · rw [Kset, Finset.mem_filter] at hT
      exact hT.1
  have hdisj : Disjoint Sm (Kset N x Z) := by
    rw [Finset.disjoint_left]
    intro T hT hTK
    rw [hSmdef, Finset.mem_filter] at hT
    rw [Kset, Finset.mem_filter] at hTK
    obtain ⟨-, hnap, z, hz, hTz⟩ := hTK
    rw [hZdef, Finset.mem_filter] at hz
    have hne : T ≠ z := by
      intro h
      rw [h] at hT
      exact hT.2 hz.2
    have hap := hA2 T hT.1 z hz.1 hne
    rw [Finset.inter_eq_left.mpr hTz] at hap
    exact hnap hap
  have h1 := Finset.card_le_card hsmallU
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := card_U_le N x hxN
  have h3 := z_le_par N x Z hZ
  have h4 := par_le_g N x Z
  have h5 := g_le_k N x hxN Z (fun z hz => (hZ z hz).2.1)
  omega

/-! ### Members that are not progressions -/

theorem isAP_pair {a b : ℕ} (hab : a < b) : IsAP ({a, b} : Finset ℕ) := by
  refine ⟨a, b - a, 2, by norm_num, by omega, ?_⟩
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · left; simp
    · right; omega

theorem isAP_of_card_le_two {S : Finset ℕ} (hne : S.Nonempty) (h : S.card ≤ 2) : IsAP S := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨a, 1, 1, by norm_num, by norm_num, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact isAP_pair hlt
    · rw [Finset.pair_comm]
      exact isAP_pair hgt

/-- Replace every member with at least 4 elements that is not a progression by the triple
`{x, u, v}` of its private pair. The family keeps its size and its properties, and all its
members with at least 4 elements are progressions. -/
theorem remove_crooked (N : ℕ) (A : Finset (Finset ℕ)) (hA : IsArithInterFamily N A) (x : ℕ)
    (hx : ∀ S ∈ A, x ∈ S) :
    ∃ A' : Finset (Finset ℕ), A'.card = A.card ∧ IsArithInterFamily N A' ∧
      (∀ S ∈ A', x ∈ S) ∧ (∀ S ∈ A', 4 ≤ S.card → IsAP S) := by
  obtain ⟨hA1, hA2⟩ := hA
  classical
  have hpp : ∀ z : Finset ℕ, z ∈ A → 4 ≤ z.card → ¬ IsAP z →
      ∃ u v : ℕ, u ∈ z ∧ v ∈ z ∧ u ≠ v ∧ ∀ S ∈ A, S ≠ z → ¬ (u ∈ S ∧ v ∈ S) := by
    intro z hz hc hnap
    obtain ⟨u, hu, v, hv, -, -, huv, hpriv⟩ := private_pair x z (hx z hz) hc hnap
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rintro S hS hSz ⟨huS, hvS⟩
    exact hpriv ⟨z ∩ S, hA2 z hz S hS (Ne.symm hSz), Finset.inter_subset_left,
      Finset.mem_inter.mpr ⟨hx z hz, hx S hS⟩, Finset.mem_inter.mpr ⟨hu, huS⟩,
      Finset.mem_inter.mpr ⟨hv, hvS⟩⟩
  choose! fu fv hf using hpp
  obtain ⟨T, hTpos, hTneg⟩ : ∃ T : Finset ℕ → Finset ℕ,
      (∀ z, (4 ≤ z.card ∧ ¬ IsAP z) → T z = {x, fu z, fv z}) ∧
      (∀ z, ¬ (4 ≤ z.card ∧ ¬ IsAP z) → T z = z) :=
    ⟨fun z => if 4 ≤ z.card ∧ ¬ IsAP z then {x, fu z, fv z} else z,
      fun z h => if_pos h, fun z h => if_neg h⟩
  have F1 : ∀ z ∈ A, T z ⊆ z := by
    intro z hz
    by_cases hc : 4 ≤ z.card ∧ ¬ IsAP z
    · rw [hTpos z hc]
      obtain ⟨hu, hv, -, -⟩ := hf z hz hc.1 hc.2
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h
      · rw [h]; exact hx z hz
      · rw [h]; exact hu
      · rw [h]; exact hv
    · rw [hTneg z hc]
  have F2 : ∀ z ∈ A, x ∈ T z := by
    intro z hz
    by_cases hc : 4 ≤ z.card ∧ ¬ IsAP z
    · rw [hTpos z hc]; simp
    · rw [hTneg z hc]; exact hx z hz
  have F3 : ∀ z ∈ A, (4 ≤ z.card ∧ ¬ IsAP z) → ∀ S ∈ A, S ≠ z → ¬ (fu z ∈ S ∧ fv z ∈ S) :=
    fun z hz hc => (hf z hz hc.1 hc.2).2.2.2
  have F4 : ∀ z, (4 ≤ z.card ∧ ¬ IsAP z) → (T z).card ≤ 3 := by
    intro z hc
    rw [hTpos z hc]
    exact Finset.card_le_three
  have memT : ∀ z, (4 ≤ z.card ∧ ¬ IsAP z) → fu z ∈ T z ∧ fv z ∈ T z := by
    intro z hc
    rw [hTpos z hc]
    simp
  have F5 : ∀ z ∈ A, (4 ≤ z.card ∧ ¬ IsAP z) → T z ∉ A := by
    intro z hz hc hTA
    have hne : T z ≠ z := by
      intro h
      have h3 := F4 z hc
      rw [h] at h3
      have h4 := hc.1
      omega
    exact F3 z hz hc (T z) hTA hne (memT z hc)
  have hinj : Set.InjOn T (A : Set (Finset ℕ)) := by
    intro S₁ h₁ S₂ h₂ hTT
    have h₁' : S₁ ∈ A := Finset.mem_coe.mp h₁
    have h₂' : S₂ ∈ A := Finset.mem_coe.mp h₂
    by_cases c1 : 4 ≤ S₁.card ∧ ¬ IsAP S₁
    · by_cases c2 : 4 ≤ S₂.card ∧ ¬ IsAP S₂
      · by_contra hne
        have hm := memT S₁ c1
        rw [hTT] at hm
        exact F3 S₁ h₁' c1 S₂ h₂' (Ne.symm hne) ⟨F1 S₂ h₂' hm.1, F1 S₂ h₂' hm.2⟩
      · exfalso
        apply F5 S₁ h₁' c1
        rw [hTT, hTneg S₂ c2]
        exact h₂'
    · by_cases c2 : 4 ≤ S₂.card ∧ ¬ IsAP S₂
      · exfalso
        apply F5 S₂ h₂' c2
        rw [← hTT, hTneg S₁ c1]
        exact h₁'
      · rw [hTneg S₁ c1, hTneg S₂ c2] at hTT
        exact hTT
  have hL : ∀ z₁ ∈ A, ∀ z₂ ∈ A, z₁ ≠ z₂ → (4 ≤ z₁.card ∧ ¬ IsAP z₁) →
      IsAP (T z₁ ∩ T z₂) := by
    intro z₁ hz₁ z₂ hz₂ hne c1
    apply isAP_of_card_le_two
    · exact ⟨x, Finset.mem_inter.mpr ⟨F2 z₁ hz₁, F2 z₂ hz₂⟩⟩
    · have hm := memT z₁ c1
      have h3 := F4 z₁ c1
      have hnot : ¬ (fu z₁ ∈ T z₂ ∧ fv z₁ ∈ T z₂) := fun h =>
        F3 z₁ hz₁ c1 z₂ hz₂ (Ne.symm hne) ⟨F1 z₂ hz₂ h.1, F1 z₂ hz₂ h.2⟩
      by_cases hu : fu z₁ ∈ T z₂
      · have hv : fv z₁ ∉ T z₂ := fun h => hnot ⟨hu, h⟩
        have hsub : T z₁ ∩ T z₂ ⊆ (T z₁).erase (fv z₁) := by
          intro y hy
          rw [Finset.mem_inter] at hy
          rw [Finset.mem_erase]
          refine ⟨?_, hy.1⟩
          intro hyv
          rw [hyv] at hy
          exact hv hy.2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm.2] at hle
        omega
      · have hsub : T z₁ ∩ T z₂ ⊆ (T z₁).erase (fu z₁) := by
          intro y hy
          rw [Finset.mem_inter] at hy
          rw [Finset.mem_erase]
          refine ⟨?_, hy.1⟩
          intro hyu
          rw [hyu] at hy
          exact hu hy.2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm.1] at hle
        omega
  refine ⟨A.image T, Finset.card_image_of_injOn hinj, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro S' hS'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hS'
    exact Finset.mem_powerset.mpr ((F1 z hz).trans (Finset.mem_powerset.mp (hA1 hz)))
  · intro S' hS' T' hT' hne
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hT'
    have hzne : z₁ ≠ z₂ := fun h => hne (by rw [h])
    by_cases c1 : 4 ≤ z₁.card ∧ ¬ IsAP z₁
    · exact hL z₁ hz₁ z₂ hz₂ hzne c1
    · by_cases c2 : 4 ≤ z₂.card ∧ ¬ IsAP z₂
      · rw [Finset.inter_comm]
        exact hL z₂ hz₂ z₁ hz₁ (Ne.symm hzne) c2
      · rw [hTneg z₁ c1, hTneg z₂ c2]
        exact hA2 z₁ hz₁ z₂ hz₂ hzne
  · intro S' hS'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hS'
    exact F2 z hz
  · intro S' hS' h4
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hS'
    by_cases c : 4 ≤ z.card ∧ ¬ IsAP z
    · have h3 := F4 z c
      omega
    · rw [hTneg z c] at h4 ⊢
      by_contra hn
      exact c ⟨h4, hn⟩

/-- Theorem 1.4 of arXiv:2607.23004 for every `N` (the hypothesis `N ≥ 13` is not used). -/
theorem starred_bound (N : ℕ) (A : Finset (Finset ℕ)) (hA : IsArithInterFamily N A) (x : ℕ)
    (hx : ∀ S ∈ A, x ∈ S) : A.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  obtain ⟨A', hcard, hA', hx', hlarge⟩ := remove_crooked N A hA x hx
  rw [← hcard]
  exact ap_only N A' hA' x hx' hlarge

end OMA.Proof_arxiv_2607_23004_R1_H3

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1.H3 := by
  intro N _ A hA hstar
  obtain ⟨x, hx⟩ := hstar
  exact OMA.Proof_arxiv_2607_23004_R1_H3.starred_bound N A hA x hx
