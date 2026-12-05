import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @e-zl

/-!
# Four possible intersections in the repeated-11 branch

Free ordinary divisors of q+1 occur only once in the balance. For each
excluded pattern a finite divisor enumeration bounds the eligible small primes.
Weights for their increasing supplier chains, followed by uniform geometric
tails, fall strictly short of the required residual product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (tail_bound zleaf_bound facts prime_dvd_prime_pow exists_child two_mul_le path_bound
   one_add_le_B B_step B_nonneg B_anti zleaf_form five_dvd_two_pow_add_one)

/- The path and fibre estimates below specialize the merged repeated-17 residual-prime
   bounds to 11. The core, obstruction certificates and numerical bounds are specific to 11. -/
private theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


/-- Bound the weight of numbers with successor a power of two times a fixed odd part. -/
private theorem one_fiber {Q : Finset ℕ} {u b : ℕ} (hb : 4 ≤ b)
    (lo : ∀ x ∈ Q, b ≤ x) (form : ∀ x ∈ Q, ∃ k, x + 1 = 2 ^ k * u) :
    ∏ x ∈ Q, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) := by
  apply tail_bound Q.card Q b rfl hb lo
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := form x hx
  obtain ⟨l, hl⟩ := form y hy
  have hkl : k < l := by
    by_contra! hn
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2 u, ← hk, ← hl] at this
  omega

/-- Separate the finitely many low powers of 11 and bound all remaining powers together. -/
private theorem smooth_tail {S : Finset ℕ} {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 11 ^ j)
    (lo : ∀ p ∈ S, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 11 ^ j → b j ≤ p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
      ((11 : ℚ) ^ l / (11 ^ l - 3)) := by
  classical
  choose! K J spec using form
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let low := S.filter (fun p => J p < l)
  have small : ∏ x ∈ low, B x ≤
      ∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range l)
      (fun p (hp : p ∈ low) => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    apply Finset.prod_le_prod
    · intro j _
      apply Finset.prod_nonneg
      intro p hp
      exact B_nonneg (prime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le
    · intro j hj
      apply one_fiber (u := 11 ^ j) (hb j (Finset.mem_range.mp hj))
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        have hpS := (Finset.mem_filter.mp hp').1
        exact lo p hpS (K p) j (Finset.mem_range.mp hj) (hpJ ▸ (spec p hpS).2)
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, hpJ ▸ (spec p (Finset.mem_filter.mp hp').1).2⟩
  have large := zleaf_bound (z := 11) (by decide) l hl
      (S.filter (fun p => ¬ J p < l)) (fun p hp => by
        obtain ⟨hpS, hj⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, J p, (spec p hpS).1, Nat.le_of_not_gt hj, (spec p hpS).2⟩)
  change (∏ p ∈ S, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => J p < l)]
  apply mul_le_mul small large
  · exact Finset.prod_nonneg fun p hp => B_nonneg (prime p (Finset.mem_filter.mp hp).1).1.one_le
  · apply Finset.prod_nonneg
    intro j hj
    have h : (4 : ℚ) ≤ b j := by exact_mod_cast hb j (Finset.mem_range.mp hj)
    exact div_nonneg (by linarith) (by linarith)

/-- Follow a decreasing odd-prime-divisor path within the primes left after removing a core.
A path either reaches a pure 2,11 successor or uses one of the available core primes.
Each available prime can end at most one path. -/
private theorem residual_weight_slots {a e l : ℕ} {H : Finset ℕ} (W : ℕ → ℚ) (hH : ∀ p ∈ H, 1 ≤ W p) {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (base : ∀ p ∈ P \ C, 1 + 1 / (p : ℚ) ≤ W p)
    (upper : ∀ p ∈ P \ C, W p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P \ C, ∀ q ∈ P \ C, p ∣ q + 1 →
      (1 + 1 / (p : ℚ)) * W q ≤ W p)
    (F : ℕ → ℚ) (hF : ∀ d ∈ D, 1 ≤ F d)
    (cost : ∀ p ∈ P \ C, ∀ d ∈ D, d ∣ p + 1 → W p ≤ F d)
    (hl : 1 ≤ l) (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, p ∉ H → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 11 ^ j → b j ≤ p) :
    ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) ≤
      ((∏ p ∈ H, W p) * ((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
       ((11 : ℚ) ^ l / (11 ^ l - 3)))) * (∏ d ∈ D, F d) := by
  classical
  let Q := P \ C
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have prime (p : ℕ) (hp : p ∈ Q) := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  obtain ⟨g, hg⟩ := exists_child ({11} : Finset ℕ)
  have neOne {p : ℕ} (h : g p ∈ Q) : g p ≠ 1 := (prime _ h).1.ne_one
  have step (p : ℕ) (hp : p ∈ Q) (hc : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (prime _ hc).1 (prime _ hc).2 (prime _ hp).1 (prime _ hp).2 (hg p).1
  have inj {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hn : g p ≠ 1) (eq : g p = g r) : p = r := by
    obtain ⟨hc, h2, h11⟩ := (hg p).2.2.1 hn
    exact unique _ hc h2 h11 p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (hg p).1 (eq ▸ (hg r).1)
  let L := Q.filter (fun p => g p ∉ Q)
  have nonneg (p : ℕ) (hp : p ∈ Q) : 0 ≤ W p := (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans (base p hp)
  have path : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, W p :=
    path_bound g W Q.card Q rfl (fun p hp => (prime p hp).1.pos)
      (fun p hp hc => by have := step p hp hc; have := (prime _ hc).1.two_le; omega)
      (fun _ hp _ hr hc eq => inj hp hr (neOne hc) eq)
      base (fun p hp hc => hstep _ hc _ hp (hg p).1)
  let S := L.filter (fun p => g p = 1)
  let X := L.filter (fun p => ¬ g p = 1)
  have toQ {p : ℕ} (hp : p ∈ L) : p ∈ Q := (Finset.mem_filter.mp hp).1
  have toS {p : ℕ} (hp : p ∈ S) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have toX {p : ℕ} (hp : p ∈ X) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have form (p : ℕ) (hp : p ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 11 ^ j := by
    have hleaf := (hg p).2.1 (Finset.mem_filter.mp hp).2
    by_cases pow2 : ∃ k : ℕ, p + 1 = 2 ^ k
    · obtain ⟨k, hk⟩ := pow2
      exact ⟨k, 0, by
        by_contra! h
        have hz : k = 0 := by omega
        have := (prime p (toS hp)).1.pos
        simp [hz] at hk
        omega, by simpa using hk⟩
    · obtain ⟨k, j, hk, _, hj⟩ := zleaf_form (by decide : Nat.Prime 11) (by decide)
          (prime p (toS hp)).1 (prime p (toS hp)).2 hleaf pow2
      exact ⟨k, j, hk, hj⟩
  have label (p : ℕ) (hpX : p ∈ X) : g p ∈ D := by
    obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hpX
    obtain ⟨hc, h2, h11⟩ := (hg p).2.2.1 hn
    have hgp := close (g p) hc h2 h11 p (Finset.mem_sdiff.mp (toX hpX)).1 (hg p).1
    have hcC : g p ∈ C := by
      by_contra hno
      exact (Finset.mem_filter.mp hpL).2 (Finset.mem_sdiff.mpr ⟨hgp, hno⟩)
    exact available p (toX hpX) (g p) hcC (hg p).1
  have assign : Set.InjOn g ↑X := fun p hp r hr eq =>
    inj (toX hp) (toX hr) (Finset.mem_filter.mp (show p ∈ X from hp)).2 eq
  have xweight : ∏ p ∈ X, W p ≤ ∏ d ∈ D, F d := by
    calc
      ∏ p ∈ X, W p ≤ ∏ p ∈ X, F (g p) :=
        Finset.prod_le_prod (fun p hp => nonneg p (toX hp))
          (fun p hp => cost p (toX hp) (g p) (label p hp) (hg p).1)
      _ = ∏ d ∈ X.image g, F d := (Finset.prod_image assign).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact label p hp
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact zero_le_one.trans (hF _ (label p hp))
        · exact fun d hd _ => hF d hd
  let G := S.filter (fun p => p ∈ H)
  let N := S.filter (fun p => p ∉ H)
  have hn : ∏ p ∈ N, B p ≤ _ := smooth_tail hl b hb
    (fun p hp => prime p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => form p (Finset.mem_filter.mp hp).1)
    (fun p hp => lo p (toS (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2)
  have hur : ∏ p ∈ N, W p ≤ ∏ p ∈ N, B p := Finset.prod_le_prod
    (fun p hp => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => upper p (toS (Finset.mem_filter.mp hp).1))
  have hg₀ : ∏ p ∈ G, W p ≤ ∏ p ∈ H, W p := by
    apply Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
    · intro p hp
      exact nonneg p (toS (Finset.mem_filter.mp hp).1)
    · exact fun p hp _ => hH p hp
  have sw := mul_le_mul hg₀ (hur.trans hn)
    (Finset.prod_nonneg fun p (hp : p ∈ N) => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (Finset.prod_nonneg fun p hp => (zero_le_one.trans (hH p hp)))
  change (∏ p ∈ S.filter (fun p => p ∈ H), W p) * (∏ p ∈ S.filter (fun p => ¬p ∈ H), W p) ≤ _ at sw
  rw [Finset.prod_filter_mul_prod_filter_not S] at sw
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => g p = 1)]
  exact mul_le_mul sw xweight
    (Finset.prod_nonneg fun p hp => nonneg p (toX hp))
    (le_trans (Finset.prod_nonneg fun p hp => nonneg p (toS hp)) sw)

private theorem composite_of_divisor {p : ℕ} {witnesses : Finset ℕ}
    (h : ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p) : ¬ p.Prime := by
  obtain ⟨d, _, h1, h2, hd⟩ := h
  intro prime
  rcases (Nat.dvd_prime prime).mp hd with eq | eq <;> omega

/-- A finite check of the low powers suffices because every remaining power of two
already exceeds the proposed bound. -/
private theorem fiber_floor_ex {t l : ℕ} {H : Finset ℕ} {b : ℕ → ℕ}
    (witnesses : Finset ℕ)
    (cap : ∀ j < l, b j < 2 ^ 24)
    (table : ∀ k : Fin 24, ∀ j : Fin l, let p := 2 ^ k.val * 11 ^ j.val - 1
      t < p → p ∉ H → p < b j.val → ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p)
    {p k j : ℕ} (hp : p.Prime) (ht : t < p) (hH : p ∉ H) (hj : j < l)
    (eq : p + 1 = 2 ^ k * 11 ^ j) : b j ≤ p := by
  by_contra! small
  have hk : k < 24 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 11 ^ j)
    have := cap j hj
    omega
  have ep : 2 ^ k * 11 ^ j - 1 = p := by omega
  have h := table ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  rw [ep] at h
  exact composite_of_divisor (h ht hH small) hp

/-- Remove the known components from the exact unitary abundancy identity. -/
private theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (11 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 11 ^ e) E
  have seed : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

/-- Check only divisors below the cutoff. A branch is discarded as soon as its
partial product exceeds the cutoff, independently of the remaining factors. -/
private abbrev checkDivs (cap : ℕ) (test : ℕ → Bool) (parts : List (ℕ × ℕ)) : ℕ → Bool :=
  parts.foldr (fun pe next d => (List.range (pe.2+1)).all (fun k =>
    decide (cap < d*pe.1^k) || next (d*pe.1^k))) test

private theorem checked_divisor {cap n acc : ℕ} (test : ℕ → Bool) (parts : List (ℕ × ℕ))
    (pr : ∀ pe ∈ parts, pe.1.Prime) (hn : acc*n ≤ cap)
    (dv : n ∣ (parts.map (fun pe => pe.1^pe.2)).prod)
    (checked : checkDivs cap test parts acc = true) : test (acc*n) = true := by
  induction parts generalizing n acc with
  | nil =>
    have eq : n=1 := Nat.dvd_one.mp (by simpa using dv)
    simpa [eq] using checked
  | cons pe rest ih =>
    simp only [List.map_cons,List.prod_cons] at dv
    obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨k,hk,hpow⟩ := (Nat.dvd_prime_pow (pr pe (by simp))).mp ha
    have posb : 0 < b := by
      apply Nat.pos_of_dvd_of_pos hb
      apply List.prod_pos
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact pow_pos (pr v (by simp [hv])).pos _
    have small : acc*pe.1^k ≤ cap := by
      rw [eq,hpow,← Nat.mul_assoc] at hn
      exact (Nat.le_mul_of_pos_right _ posb).trans hn
    have go := List.all_eq_true.mp checked k (List.mem_range.mpr (by omega : k<pe.2+1))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at go
    have sub := ih (fun t ht => pr t (by simp [ht])) (n := b) (acc := acc*pe.1^k)
      (by simpa only [Nat.mul_assoc,← hpow,← eq] using hn) hb (go.resolve_left (by omega))
    simpa only [Nat.mul_assoc,← hpow,← eq] using sub

private theorem closure_table {cap M : ℕ} {C S X : Finset ℕ} (parts : List (ℕ × ℕ))
    (divs : List ℕ)
    (pr : ∀ pe ∈ parts, pe.1.Prime) (prod : (parts.map (fun pe => pe.1^pe.2)).prod=M)
    (test : checkDivs (cap+1) (fun n => let p := n-1
      decide (p ∈ S ∨ p ∈ C ∨ p ∈ X ∨ p = 13 ∨ p < 2 ∨
        ∃ d ∈ divs, 1<d ∧ d<p ∧ d ∣ p)) parts 1 = true) :
    ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S := by
  intro k p dvd hp pp nc nx ne
  rw [← prod] at dvd
  have h := checked_divisor _ parts pr (by omega : 1*(p+1)≤cap+1) dvd test
  simp only [one_mul,Nat.add_sub_cancel,decide_eq_true_eq] at h
  rcases h with good | c | x | eq | low | ⟨d,_,lo,hi,dd⟩
  · exact good
  · exact (nc c).elim
  · exact (nx x).elim
  · exact (ne eq).elim
  · have := pp.two_le
    omega
  · rcases (Nat.dvd_prime pp).mp dd with h | h <;> omega


private abbrev B (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
private abbrev fiberBase (j : ℕ) : ℕ := if j = 5 then 10000000 else 16000000
private abbrev exceptions : Finset ℕ := {5323,8191,117127,131071,524287,7496191}
private abbrev lowPure : Finset ℕ := {3,7,31,43,127,241,967}

/-- A support prime below the cutoff must occur in the certified list. The proper
ordinary prime divisors of its successor have already been classified by induction.
The power bounds on 2 and 11 follow from the cutoff alone. -/
private theorem small_support {a e cap M : ℕ} {P C D S X : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ex : 13 ∉ P) (excluded : ∀ p ∈ X, p ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ d ∈ C, d ∣ p+1 → d ∈ D)
    (upper : cap ≤ 2000000) (evenM : 2^22 ∣ M) (elevenM : 11^7 ∣ M)
    (slots : ∀ r ∈ D, r ∣ M) (res : ∀ r ∈ S, r ∣ M)
    (table : ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S) :
    ∀ p, p ≤ cap → p ∈ P \ C → p ∈ S := by
  obtain ⟨close, _, _, _, _, square, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp mem
    obtain ⟨inp,outC⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨prime,ne2⟩ := hP p inp
    have dvd : p+1 ∣ M := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro r k pr dv
      have small := Nat.le_of_dvd (by omega : 0 < p+1) dv
      by_cases z : k=0
      · simp [z]
      have rd : r ∣ p+1 := (dvd_pow_self r (by omega : k≠0)).trans dv
      by_cases two : r=2
      · subst r
        apply Dvd.dvd.trans _ evenM
        apply pow_dvd_pow
        by_contra! big
        have := Nat.pow_le_pow_right (by decide : 0<2) (show 22≤k by omega)
        norm_num at this
        omega
      by_cases el : r=11
      · subst r
        apply Dvd.dvd.trans _ elevenM
        apply pow_dvd_pow
        by_contra! big
        have := Nat.pow_le_pow_right (by decide : 0<11) (show 7≤k by omega)
        norm_num at this
        omega
      have nz : r ∉ ({11} : Finset ℕ) := by simpa using el
      have h1 : k=1 := by
        by_contra ne
        have hsq : r^2 ∣ p+1 := (pow_dvd_pow r (by omega : 2≤k)).trans dv
        exact square r pr two nz p inp (by simpa [pow_two] using hsq)
      rw [h1,pow_one]
      by_cases inside : r ∈ C
      · exact slots _ (available p mem r inside rd)
      have ir := close r pr two nz p inp rd
      have before := two_mul_le pr two prime ne2 rd
      have r2 := pr.two_le
      exact res _ (ih r (by omega) (by omega) (Finset.mem_sdiff.mpr ⟨ir,inside⟩))
    have odd := prime.odd_of_ne_two ne2
    obtain ⟨k,hk⟩ := odd
    have t := table ⟨k,by omega⟩
    dsimp only at t
    rw [show 2*k+1=p by omega] at t
    exact t dvd hp prime outC (fun m => excluded p m inp) (fun eq => ex (eq ▸ inp))

/-- A table entry bounds the weight of a chain starting at a listed prime. Above the
cutoff the elementary bound B applies. The transition test includes every listed
successor and the smallest possible unlisted successor. -/
private theorem obstruction {a e cap M : ℕ} {P C D S X : Finset ℕ} (W F : ℕ → ℚ) (R : ℚ)
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : C ⊆ P) (ex : 13 ∉ P) (excluded : ∀ p ∈ X, p ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (reserved : ∀ d ∈ C, d ∉ D → d=5 ∨
      (d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ ∃ r ∈ C, d ∣ r+1))
    (lower : 8191 ≤ cap) (upper : cap ≤ 2000000) (evenM : 2^22 ∣ M) (elevenM : 11^7 ∣ M)
    (slots : ∀ r ∈ D, r ∣ M) (res : ∀ r ∈ S, r ∣ M)
    (table : ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S)
    (pure : ∀ p ∈ lowPure, p ∉ S)
    (weight : ∀ p ∈ S, 1+1/(p:ℚ) ≤ W p ∧ W p ≤ B p ∧
      (1+1/(p:ℚ))*B (max (cap+1) (2*p-1)) ≤ W p ∧
      ∀ q ∈ S, p ∣ q+1 → (1+1/(p:ℚ))*W q ≤ W p)
    (unit : ∀ p ∈ exceptions, 1 ≤ W p)
    (largeExc : ∀ p ∈ exceptions, cap < p → W p=B p)
    (price : ∀ d ∈ D, 1 ≤ F d ∧ B (cap+1) ≤ F d ∧ ∀ p ∈ S, d ∣ p+1 → W p ≤ F d)
    (coreValue : R*(∏ p ∈ C, (1+1/(p:ℚ)))=2)
    (gap : (1+1/(2:ℚ)^32)*(1+1/(11:ℚ)^12)*
      (((∏ p ∈ exceptions, W p) * ((∏ j ∈ Finset.range 8,
        (((fiberBase j : ℕ) : ℚ)+1)/(((fiberBase j : ℕ) : ℚ)-3)) * ((11:ℚ)^8/(11^8-3)))) *
        (∏ d ∈ D, F d)) < R) : False := by
  obtain ⟨_,_,unique,seed,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have av (p : ℕ) (hp : p ∈ P \ C) (d : ℕ) (hd : d ∈ C) (dv : d ∣ p+1) : d ∈ D := by
    by_contra out
    obtain ⟨inp,outC⟩ := Finset.mem_sdiff.mp hp
    rcases reserved d hd out with rfl | ⟨pr,n2,n11,r,ir,dr⟩
    · exact seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4) p inp dv
    · have eq := unique _ pr n2 (by simpa using n11) p inp r (incl ir) dv dr
      exact outC (eq ▸ ir)
  have small := small_support hP ex excluded E av upper evenM elevenM slots res table
  let V (p : ℕ) := if p ≤ cap then W p else B p
  have prime (p : ℕ) (hp : p ∈ P \ C) := hP p (Finset.mem_sdiff.mp hp).1
  have base (p : ℕ) (hp : p ∈ P \ C) : 1+1/(p:ℚ) ≤ V p := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (weight p (small p h hp)).1
    · simpa [V,h] using one_add_le_B (prime p hp).1.two_le
  have up (p : ℕ) (hp : p ∈ P \ C) : V p ≤ B p := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (weight p (small p h hp)).2.1
    · simp [V,h]
  have step (p : ℕ) (hp : p ∈ P \ C) (q : ℕ) (hq : q ∈ P \ C) (dvd : p ∣ q+1) :
      (1+1/(p:ℚ))*V q ≤ V p := by
    have grow := two_mul_le (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2 dvd
    by_cases sm : p ≤ cap
    · obtain ⟨_,_,above,nextW⟩ := weight p (small p sm hp)
      by_cases sq : q ≤ cap
      · simpa [V,sm,sq] using nextW q (small q sq hq) dvd
      · have cmp := B_anti (show 2 ≤ max (cap+1) (2*p-1) by omega)
            (show max (cap+1) (2*p-1) ≤ q by omega)
        simpa [V,sm,sq] using (mul_le_mul_of_nonneg_left cmp (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ))).trans above
    · rw [show V p=B p by simp [V,sm]]
      exact (mul_le_mul_of_nonneg_left (up q hq) (by positivity)).trans (B_step (prime p hp).1.two_le grow)
  have cost (p : ℕ) (hp : p ∈ P \ C) (d : ℕ) (hd : d ∈ D) (dvd : d ∣ p+1) : V p ≤ F d := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (price d hd).2.2 p (small p h hp) dvd
    · simpa [V,h] using (B_anti (show 2≤cap+1 by omega) (show cap+1≤p by omega)).trans (price d hd).2.1
  have excEq (p : ℕ) (hp : p ∈ exceptions) : V p=W p := by
    by_cases sm : p ≤ cap
    · simp [V,sm]
    · simp [V,sm,largeExc p hp (by omega)]
  have w := residual_weight_slots (C := C) (D := D) (H := exceptions) V
    (fun p hp => (excEq p hp).symm ▸ unit p hp) hP E av base up step F (fun d hd => (price d hd).1) cost
    (l := 8) (by decide) fiberBase (by intro j hj; interval_cases j <;> decide)
    (fun p hp nex k j hj feq => fiber_floor_ex (t := 1) (l := 8) (H := exceptions ∪ lowPure)
      {2,3,5,7,17,19,23,41,47,83,229,257,457,743} (by intro j hj; interval_cases j <;> decide)
      (by decide +kernel) (prime p hp).1 (prime p hp).1.one_lt
      (fun m => (Finset.mem_union.mp m).elim nex (fun h =>
        pure p h (small p (by have := (by decide : ∀ r ∈ lowPure, r ≤ 967) p h; omega) hp))) hj feq)
  rw [Finset.prod_congr rfl excEq] at w
  have eq := residual_eq hP E incl coreValue
  have pow2 : (2:ℚ)^32 ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have pow11 : (11:ℚ)^12 ≤ 11^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
  have s11 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow11) 1
  have nn : (0:ℚ) ≤ ∏ p ∈ P \ C, (1+1/(p:ℚ)) := Finset.prod_nonneg fun p hp => by positivity
  have final := mul_le_mul (mul_le_mul s2 s11 (by positivity) (by positivity)) w nn (by positivity)
  rw [eq] at final
  exact (not_lt_of_ge final) gap

private abbrev core : Finset ℕ := {3,5,7,31,43,61,127,241}
private abbrev hits : Finset ℕ := {223,307,487,601,853,967}

private theorem case_incl {P I : Finset ℕ} (inc : core ⊆ P) (eq : P ∩ hits = I) : core ∪ I ⊆ P := by
  rw [← eq]
  exact Finset.union_subset inc Finset.inter_subset_left

private theorem case_excl {P I : Finset ℕ} (eq : P ∩ hits = I) : ∀ p ∈ hits \ I, p ∉ P := by
  rintro p hp mem
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hp
  exact n (eq ▸ Finset.mem_inter.mpr ⟨mem,h⟩)

private theorem remaining_floor {a e L : ℕ} {C P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (inc : C ⊆ P) (v : R*(∏ p ∈ C, (1+1/(p:ℚ)))=2)
    (bound : 0<L ∧ R < 1+1/((L:ℚ)-1)) : ∀ p ∈ P \ C, L ≤ p := by
  intro p hp
  by_contra! low
  have pp := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have den : (0:ℚ) < p := by exact_mod_cast pp
  have cmp : (p:ℚ) ≤ (L:ℚ)-1 := by exact_mod_cast (show (p:ℤ) ≤ (L:ℤ)-1 by omega)
  have lower := add_le_add_right (one_div_le_one_div_of_le den cmp) 1
  have all : 1+1/(p:ℚ) ≤ ∏ r ∈ P \ C, (1+1/(r:ℚ)) := by
    rw [← Finset.mul_prod_erase _ (fun r : ℕ => 1+1/(r:ℚ)) hp]
    exact le_mul_of_one_le_right (by positivity)
      (Finset.one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity)))
  have eq := residual_eq hP E inc v
  have x : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have y : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
  have prodle := le_mul_of_one_le_left
    (by positivity : 0 ≤ ∏ r ∈ P \ C, (1+1/(r:ℚ))) (one_le_mul_of_one_le_of_one_le x y)
  rw [eq] at prodle
  exact (not_lt_of_ge (lower.trans (all.trans prodle))) bound.2

private theorem excess {a e : ℕ} {C P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : C ⊆ P) (v : R * (∏ p ∈ C, (1+1/(p:ℚ)))=2) (low : R<1) : False := by
  have eq := residual_eq hP E incl v
  have a1 : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have e1 : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
  have pp : (1:ℚ) ≤ ∏ p ∈ P \ C, (1+1/(p:ℚ)) := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 e1) pp
  rw [eq] at h
  exact (not_lt_of_ge h) low

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem rejectEmpty {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = ∅) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 61 => 249917/249728
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 2582035624950447583059885335818826405204060589742352236544) (S := {1231,1693,1777,1951,2683,3373,3583,5323,5503,8191}) (D := {7,43,61,127,241})
    W F (2809875635/2791309312) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 2582035624950447583059885335818826405204060589742352236544) [(2, 22), (11, 7), (7, 1), (43, 1), (61, 1), (127, 1), (241, 1), (1231, 1), (1693, 1), (1777, 1), (1951, 1), (2683, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject223 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {223}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1783 => 5352223/5349000
    | 1951 => 5856244/5852625
    | 2683 => 16104671/16098000
    | 5323 => 31945331/31938000
    | 5503 => 2064086/2063625
    | 8191 => 6144256/6142875
    | 9811 => 58874453/58866000
    | 15493 => 185935747/185916000
    | 15607 => 46825951/46821000
    | 16381 => 196592191/196572000
    | 20983 => 62954623/62949000
    | 29401 => 14701/14700
    | 30271 => 15136/15135
    | 31231 => 15616/15615
    | 42943 => 21472/21471
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 223 => 5352223/5349000
    | 43 => 2064086/2063625
    | 241 => 14701/14700
    | 61 => 5856244/5852625
    | 127 => 185935747/185916000
    | _ => 1
  apply obstruction (cap := 48000) (M := 3189320522368442760830173280928689554419312266196008208405780345004296179695115829248) (S := {1783,1951,2683,5323,5503,8191,9811,15493,15607,16381,20983,29401,30271,31231,42943}) (D := {43,61,127,223,241})
    W F (89514609515/89321897984) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 48000) (M := 3189320522368442760830173280928689554419312266196008208405780345004296179695115829248) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (223, 1), (241, 1), (1783, 1), (1951, 1), (2683, 1), (5323, 1), (5503, 1), (8191, 1), (9811, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 67, 73, 97, 107, 109, 127, 181]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject307 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 613 => 9824307/9806000
    | 1951 => 1952061/1950875
    | 2683 => 21472671/21464000
    | 4903 => 19616613/19612000
    | 5323 => 42593331/42584000
    | 5503 => 1376043/1375750
    | 8191 => 2048064/2047625
    | 15493 => 247911747/247888000
    | 15607 => 62433951/62428000
    | 16381 => 262120191/262096000
    | 20983 => 83938623/83932000
    | 29401 => 470446701/470416000
    | 30271 => 15136473/15135500
    | 31231 => 3904122/3903875
    | 42943 => 21472/21471
    | 58321 => 29161/29160
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => 1376043/1375750
    | 241 => 470446701/470416000
    | 307 => 9824307/9806000
    | 61 => 1952061/1950875
    | 127 => 247911747/247888000
    | _ => 1
  apply obstruction (cap := 64000) (M := 43996121298859904559767886973790643905050237816182240002395151916058166564468699552546816) (S := {613,1951,2683,4903,5323,5503,8191,15493,15607,16381,20983,29401,30271,31231,42943,58321}) (D := {43,61,127,241,307})
    W F (123233117135/122817609728) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 64000) (M := 43996121298859904559767886973790643905050237816182240002395151916058166564468699552546816) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (241, 1), (307, 1), (613, 1), (1951, 1), (2683, 1), (4903, 1), (5323, 1), (5503, 1), (8191, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1), (58321, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 61, 67, 71, 73, 97, 107, 109, 127, 137, 149, 181]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 4097/4096
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 3938069842474111929405474289664014649567694559379456) (S := {1231,1693,1777,3373,3583,5323,5503,8191}) (D := {7,43,127,241,487})
    W F (22432941545/22330474496) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 3938069842474111929405474289664014649567694559379456) [(2, 22), (11, 7), (7, 1), (43, 1), (127, 1), (241, 1), (487, 1), (1231, 1), (1693, 1), (1777, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject601 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {601}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 601 => 2462297/2459648
    | 241 => 4097/4096
    | 61 => 249917/249728
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 25139006649037643477058055668880419848192) (S := {1201,1951,2683,5323,8191}) (D := {61,127,241,601})
    W F (5610416135/5582618624) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 25139006649037643477058055668880419848192) [(2, 22), (11, 7), (61, 1), (127, 1), (241, 1), (601, 1), (1201, 1), (1951, 1), (2683, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject853 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {853}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 6823 => 3412/3411
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 241 => 4097/4096
    | 43 => 2752/2751
    | 853 => 3412/3411
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 150215665849275819384434488773793808384) (S := {5323,5503,6823,8191}) (D := {43,127,241,853})
    W F (5613170765/5582618624) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 150215665849275819384434488773793808384) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (853, 1), (5323, 1), (5503, 1), (6823, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 1933 => 3961799/3958784
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 61 => 249917/249728
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 4826369392549251077178951328451244323697887299012891966422646784) (S := {1231,1693,1777,1933,1951,2683,3373,3583,5323,5503,8191}) (D := {7,43,61,127,241,967})
    W F (2717149739045/2701987414016) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 4826369392549251077178951328451244323697887299012891966422646784) [(2, 22), (11, 7), (7, 1), (43, 1), (61, 1), (127, 1), (241, 1), (967, 1), (1231, 1), (1693, 1), (1777, 1), (1933, 1), (1951, 1), (2683, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_601 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,601}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 601 => 2462297/2459648
    | 241 => 4097/4096
    | 127 => 4097/4096
    | 487 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 38341517443715068766315058254839808) (S := {1201,5323,8191}) (D := {127,241,487,601})
    W F (44791355045/44660948992) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 38341517443715068766315058254839808) [(2, 22), (11, 7), (127, 1), (241, 1), (487, 1), (601, 1), (1201, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 924077/923250
    | 1693 => 10164847/10158000
    | 1777 => 10668889/10662000
    | 1933 => 11604967/11598000
    | 3373 => 20245687/20238000
    | 3583 => 1344112/1343625
    | 5323 => 15973331/15969000
    | 5503 => 2064172/2063625
    | 8191 => 4096/4095
    | 9631 => 3612301/3611625
    | 13537 => 6769/6768
    | 15583 => 7792/7791
    | 16381 => 8191/8190
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 11604967/11598000
    | 487 => 7792/7791
    | 7 => 924077/923250
    | 43 => 2064172/2063625
    | 241 => 20245687/20238000
    | 127 => 10668889/10662000
    | _ => 1
  apply obstruction (cap := 24000) (M := 244977971966638042224944631389939514917412052501275060539630371658421764096) (S := {1231,1693,1777,1933,3373,3583,5323,5503,8191,9631,13537,15583,16381}) (D := {7,43,127,241,487,967})
    W F (21692654474015/21615899312128) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 24000) (M := 244977971966638042224944631389939514917412052501275060539630371658421764096) [(2, 22), (11, 7), (7, 1), (43, 1), (127, 1), (241, 1), (487, 1), (967, 1), (1231, 1), (1693, 1), (1777, 1), (1933, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1), (9631, 1), (13537, 1), (15583, 1), (16381, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 137]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject601_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {601,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 1933 => 3961799/3958784
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 241 => 4097/4096
    | 601 => 2462297/2459648
    | 61 => 249917/249728
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 46990107757454302601395165294883638464858816512) (S := {1201,1933,1951,2683,5323,8191}) (D := {61,127,241,601,967})
    W F (5425272402545/5403974828032) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 46990107757454302601395165294883638464858816512) [(2, 22), (11, 7), (61, 1), (127, 1), (241, 1), (601, 1), (967, 1), (1201, 1), (1933, 1), (1951, 1), (2683, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject853_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {853,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1933 => 3961799/3958784
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 6823 => 3412/3411
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 43 => 2752/2751
    | 241 => 4097/4096
    | 853 => 3412/3411
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 280784774977790703627398175195351898363265024) (S := {1933,5323,5503,6823,8191}) (D := {43,127,241,853,967})
    W F (5427936129755/5403974828032) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 280784774977790703627398175195351898363265024) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (853, 1), (967, 1), (1933, 1), (5323, 1), (5503, 1), (6823, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject307_487 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307,487}) : False := by
  by_cases h613 : 613 ∈ P
  · have inC : (insert 613 (core ∪ {307,487}) : Finset ℕ) ⊆ P := Finset.insert_subset h613 (case_incl incl eq)
    exact excess hP E inC (R := 1964484738155/1965081755648) (by decide +kernel) (by decide +kernel)
  have omitted : ∀ p ∈ insert 613 (hits \ {307,487}), p ∉ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | m
    · exact h613
    · exact case_excl eq p m
  let W : ℕ → ℚ := fun p => match p with
    | 5323 => 15973331/15969000
    | 5503 => 2064172/2063625
    | 8191 => 4096/4095
    | 15583 => 7792/7791
    | 16381 => 8191/8190
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 7792/7791
    | 43 => 2064172/2063625
    | 241 => 12001/12000
    | 307 => 12001/12000
    | 127 => 12001/12000
    | _ => 1
  apply obstruction (cap := 24000) (M := 985030419334601563893423066728494806390013952) (S := {5323,5503,8191,15583,16381}) (D := {43,127,241,307,487})
    W F (983844722045/982540877824) ha ha4 he hP (case_incl incl eq) ex omitted E
  case table =>
    apply closure_table (cap := 24000) (M := 985030419334601563893423066728494806390013952) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (307, 1), (487, 1), (5323, 1), (5503, 1), (8191, 1), (15583, 1), (16381, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 67]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_601_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,601,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 601001202/600484375
    | 1933 => 483500967/483250000
    | 5323 => 7320514641/7319078125
    | 8191 => 360448/360381
    | 15583 => 243500487/243484375
    | 16381 => 360404/360381
    | 19231 => 4808009616/4807609375
    | 38431 => 600501201/600484375
    | 38461 => 9615519231/9615218750
    | 58321 => 14580529161/14580218750
    | 85711 => 2678505357/2678468750
    | 117127 => 7320514641/7320437500
    | 131071 => 2048004096/2047984375
    | 145441 => 36360572721/36360250000
    | 234211 => 29276558553/29276312500
    | 234733 => 58683617367/58683250000
    | 262111 => 131056/131055
    | 307687 => 19230538461/19230437500
    | 307711 => 4808009616/4807984375
    | 342847 => 5357010714/5356984375
    | 423103 => 6611013222/6610984375
    | 466567 => 29160558321/29160437500
    | 468421 => 117105734211/117105250000
    | 493567 => 7712015424/7711984375
    | 524221 => 262111/262110
    | 524287 => 262144/262143
    | 578881 => 289441/289440
    | 581767 => 290884/290883
    | 676147 => 338074/338073
    | 680767 => 340384/340383
    | 720763 => 360382/360381
    | 933151 => 466576/466575
    | 979423 => 489712/489711
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 243500487/243484375
    | 967 => 483500967/483250000
    | 241 => 14580529161/14580218750
    | 601 => 601001202/600484375
    | 127 => 338074/338073
    | _ => 1
  apply obstruction (cap := 1000000) (M := 3477548961671860210431019291685386508254926364111098715588094573619879534142430241191922032728876201875712576700920178558687501700794830719807791442703238640751824627652910458252244222225414094848) (S := {1201,1933,5323,8191,15583,16381,19231,38431,38461,58321,85711,117127,131071,145441,234211,234733,262111,307687,307711,342847,423103,466567,468421,493567,524221,524287,578881,581767,676147,680767,720763,933151,979423}) (D := {127,241,487,601,967})
    W F (43313240328515/43231798624256) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 1000000) (M := 3477548961671860210431019291685386508254926364111098715588094573619879534142430241191922032728876201875712576700920178558687501700794830719807791442703238640751824627652910458252244222225414094848) [(2, 22), (11, 7), (127, 1), (241, 1), (487, 1), (601, 1), (967, 1), (1201, 1), (1933, 1), (5323, 1), (8191, 1), (15583, 1), (16381, 1), (19231, 1), (38431, 1), (38461, 1), (58321, 1), (85711, 1), (117127, 1), (131071, 1), (145441, 1), (234211, 1), (234733, 1), (262111, 1), (307687, 1), (307711, 1), (342847, 1), (423103, 1), (466567, 1), (468421, 1), (493567, 1), (524221, 1), (524287, 1), (578881, 1), (581767, 1), (676147, 1), (680767, 1), (720763, 1), (933151, 1), (979423, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 73, 79, 89, 97, 101, 109, 139, 157, 163, 181, 229, 257, 271, 293, 359, 383, 433, 773]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem force613 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307,967}) : 613 ∈ P := by
  by_contra h613
  have omitted : ∀ p ∈ insert 613 (hits \ {307,967}), p ∉ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | m
    · exact h613
    · exact case_excl eq p m
  let W : ℕ → ℚ := fun p => match p with
    | 1933 => 15472967/15464000
    | 1951 => 1952122/1950875
    | 2683 => 10736671/10732000
    | 5323 => 21297331/21292000
    | 5503 => 688043/687875
    | 8191 => 4096/4095
    | 15493 => 123959747/123944000
    | 15607 => 31217951/31214000
    | 16381 => 8191/8190
    | 20983 => 10492/10491
    | 29401 => 14701/14700
    | 30271 => 15136/15135
    | 31231 => 15616/15615
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 15472967/15464000
    | 43 => 688043/687875
    | 241 => 14701/14700
    | 307 => 16001/16000
    | 61 => 1952122/1950875
    | 127 => 123959747/123944000
    | _ => 1
  apply obstruction (cap := 32000) (M := 10925290866055590083184971772459381949552064890755995702921090905788739148054528) (S := {1933,1951,2683,5323,5503,8191,15493,15607,16381,20983,29401,30271,31231}) (D := {43,61,127,241,307,967})
    W F (119166424269545/118887446216704) ha ha4 he hP (case_incl incl eq) ex omitted E
  case table =>
    apply closure_table (cap := 32000) (M := 10925290866055590083184971772459381949552064890755995702921090905788739148054528) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (241, 1), (307, 1), (967, 1), (1933, 1), (1951, 1), (2683, 1), (5323, 1), (5503, 1), (8191, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 67, 73, 109]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

private abbrev patterns : Finset (Finset ℕ) := {{223,487},{223,967},{307,967},{307,487,967}}

/-- Every possible support has one of these four intersections. -/
theorem four_patterns {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : P ∩ hits ∈ patterns := by
  classical
  let I := P ∩ hits
  have sub : I ∈ hits.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have tbl := (by decide +kernel : ∀ I ∈ hits.powerset, I ∈ patterns ∨
    (∃ d ∈ ({7,43,61} : Finset ℕ), ∃ p ∈ I, ∃ q ∈ I, p≠q ∧ d ∣ p+1 ∧ d ∣ q+1) ∨
    I = {223,487,967} ∨ I = ∅ ∨ I = {223} ∨ I = {307} ∨ I = {487} ∨ I = {601} ∨ I = {853} ∨ I = {967} ∨ I = {487,601} ∨ I = {487,967} ∨ I = {601,967} ∨ I = {853,967} ∨ I = {307,487} ∨ I = {487,601,967}) I sub
  rcases tbl with ok | clash | above | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12
  · exact ok
  · obtain ⟨d,hd,p,hp,q,hq,ne,dp,dq⟩ := clash
    obtain ⟨pr,n2,n11⟩ := (by decide : ∀ r ∈ ({7,43,61} : Finset ℕ), r.Prime ∧ r≠2 ∧ r ∉ ({11} : Finset ℕ)) d hd
    have un := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
    exact (ne (un d pr n2 n11 p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1 dp dq)).elim
  · have inc := case_incl incl above
    have eq := residual_eq (R := 691065992529335/691708777988096) hP E inc (by decide +kernel)
    have q2 : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
    have q11 : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
    have pp : (1:ℚ) ≤ ∏ p ∈ P \ (core ∪ {223,487,967}), (1+1/(p:ℚ)) :=
      Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
    have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q2 q11) pp
    rw [eq] at h
    norm_num at h
  · exact (rejectEmpty ha ha4 he hP incl ex E b0).elim
  · exact (reject223 ha ha4 he hP incl ex E b1).elim
  · exact (reject307 ha ha4 he hP incl ex E b2).elim
  · exact (reject487 ha ha4 he hP incl ex E b3).elim
  · exact (reject601 ha ha4 he hP incl ex E b4).elim
  · exact (reject853 ha ha4 he hP incl ex E b5).elim
  · exact (reject967 ha ha4 he hP incl ex E b6).elim
  · exact (reject487_601 ha ha4 he hP incl ex E b7).elim
  · exact (reject487_967 ha ha4 he hP incl ex E b8).elim
  · exact (reject601_967 ha ha4 he hP incl ex E b9).elim
  · exact (reject853_967 ha ha4 he hP incl ex E b10).elim
  · exact (reject307_487 ha ha4 he hP incl ex E b11).elim
  · exact (reject487_601_967 ha ha4 he hP incl ex E b12).elim
/-- Every simple prime congruent to three modulo four has a unique larger
supplier. Both distinguished factors are one plus a square. -/
private abbrev linked (P : Finset ℕ) : Prop :=
  ∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1

private theorem linked_of_balance {a e : ℕ} {P : Finset ℕ} (ha : Even a) (he : Even e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (zP : 11 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : linked P := by
  intro r hr h3
  obtain ⟨pr,n2⟩ := hP r hr
  have nz : r ∉ ({11} : Finset ℕ) := by simpa using (show r ≠ 11 from fun eq => zP (eq ▸ hr))
  have rhs := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hr).mul_left (2^(a+1)*11^e)
  rw [← E] at rhs
  rcases pr.dvd_mul.mp rhs with distinguished | prod
  · rcases pr.dvd_mul.mp distinguished with binary | other
    · have m := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        pr n2 ha (by simpa only [Nat.add_comm] using binary : r ∣ 1+2^a)
      omega
    · have m := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        pr n2 he other
      omega
  · obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp prod
    refine ⟨q,⟨hq,two_mul_le pr n2 (hP q hq).1 (hP q hq).2 dv,dv⟩,?_⟩
    rintro t ⟨ht,_,hd⟩
    exact (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1 r pr n2 nz t ht q hq hd dv


private abbrev seven : Finset ℕ := {223,307,487,601,613,853,967}
private abbrev fullPatterns : Finset (Finset ℕ) := {{223,487},{223,967},{307,613,967},{307,487,967}}

/-- The support contains exactly one of 223 and 307. In the latter case 967 occurs,
and exactly one of 487 and 613 occurs. -/
theorem support_patterns {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (excl : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : P ∩ seven ∈ fullPatterns := by
  classical
  have pat := four_patterns ha ha4 he hP incl excl E
  have merge : P ∩ seven = (P ∩ hits) ∪ (P ∩ {613}) := by
    rw [show seven = hits ∪ {613} by decide, Finset.inter_union_distrib_left]
  have in613 (h : 613 ∈ P) : P ∩ ({613} : Finset ℕ) = {613} := Finset.inter_eq_right.mpr (by simpa using h)
  have out613 (h : 613 ∉ P) : P ∩ ({613} : Finset ℕ) = ∅ := by
    ext r
    simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
    rintro hp rfl
    exact h hp
  have consume (h : 613 ∈ P) : 307 ∈ P ∩ hits := by
    have cl := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).1
    exact Finset.mem_inter.mpr ⟨cl 307 (by norm_num1) (by decide) (by decide) 613 h (by decide),by decide⟩
  simp only [patterns,Finset.mem_insert,Finset.mem_singleton] at pat
  rcases pat with pat | pat | pat | pat
  · have no : 613 ∉ P := by
      intro h
      have bad := consume h
      rw [pat] at bad
      exact (by decide : 307 ∉ ({223,487} : Finset ℕ)) bad
    rw [merge,pat,out613 no]
    decide
  · have no : 613 ∉ P := by
      intro h
      have bad := consume h
      rw [pat] at bad
      exact (by decide : 307 ∉ ({223,967} : Finset ℕ)) bad
    rw [merge,pat,out613 no]
    decide
  · rw [merge,pat,in613 (force613 ha ha4 he hP incl excl E pat)]
    decide
  · have no : 613 ∉ P := by
      intro hp
      have inc := Finset.insert_subset hp (case_incl incl pat)
      exact excess hP E inc (R := 1899656741795885/1902199139467264) (by decide +kernel) (by decide +kernel)
    rw [merge,pat,out613 no]
    decide

/-- Any odd prime divisor of 1+11^e is 1 modulo 16384 if 8192 divides e. -/
theorem high_order_prime {e q : ℕ} (divE : 8192 ∣ e) (prime : q.Prime)
    (odd : q ≠ 2) (divides : q ∣ 1+11^e) : 16384 ∣ q-1 := by
  obtain ⟨b,rfl⟩ := divE
  let : Fact q.Prime := ⟨prime⟩
  let x : ZMod q := (11 : ZMod q)^b
  have h := (ZMod.natCast_eq_zero_iff (1+11^(8192*b)) q).mpr divides
  push_cast at h
  have neg : x^8192 = -1 := by
    dsimp [x]
    rw [← pow_mul,Nat.mul_comm b 8192]
    linear_combination h
  have dbl : x^16384=1 := by
    rw [show 16384=8192*2 by decide,pow_mul,neg]
    norm_num
  have dist : (-1 : ZMod q) ≠ 1 := by
    intro eq
    have z : (2 : ZMod q)=0 := by linear_combination -eq
    have dq := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    have qle := Nat.le_of_dvd (by decide : 0 < 2) dq
    have := prime.two_le
    omega
  have od : orderOf x ∣ 2^14 := orderOf_dvd_of_pow_eq_one dbl
  obtain ⟨i,hi,ei⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp od
  have ii : i=14 := by
    by_contra! ne
    have hd : orderOf x ∣ 8192 := by
      rw [ei]
      exact pow_dvd_pow 2 (show i ≤ 13 by omega)
    exact dist (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have nz : x≠0 := by
    intro z
    rw [z,zero_pow (by decide)] at dbl
    exact zero_ne_one dbl
  have last := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rwa [ei,ii] at last

/-- The odd part of 1+11^e supplies at least one such prime to the simple support. -/
theorem high_order_supplier {a e : ℕ} {P : Finset ℕ} (he : 194 ≤ e) (de : 8192 ∣ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    ∃ q ∈ P, q.Prime ∧ q ∣ 1+11^e ∧ 16384 ∣ q-1 := by
  have rem : (1+11^e)%4=2 := by
    obtain ⟨b,eb⟩ := de
    have hh := (show Nat.ModEq 4 (11^2) 1 by decide).pow (4096*b)
    rw [← pow_mul, ← Nat.mul_assoc, one_pow] at hh
    change 11^(8192*b)%4=1 at hh
    rw [eb]; omega
  let z := (1+11^e)/2
  have large : 11^2 ≤ 11^e := Nat.pow_le_pow_right (by decide) (by omega)
  have nz : z ≠ 1 := by dsimp [z]; omega
  let q := z.minFac
  have pr : q.Prime := Nat.minFac_prime nz
  have dz : q ∣ z := Nat.minFac_dvd z
  have even : 2*z=1+11^e := by dsimp [z]; omega
  have dv : q ∣ 1+11^e := even ▸ dvd_mul_of_dvd_right dz 2
  have n2 : q≠2 := by
    intro eq
    rw [eq] at dz
    dsimp [z] at dz
    omega
  have ord := high_order_prime de pr n2 dv
  have n11 : q ≠ 11 := by intro eq; rw [eq] at ord; exact (by decide : ¬16384 ∣ 11-1) ord
  have f := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.2.2.2.2.1
  exact ⟨q,f q pr n2 (by simpa only [Finset.mem_singleton] using n11) dv,pr,dv,ord⟩

private abbrev primeTags : List ℕ := [13,17,19,23,29,37,41,47,53,59,67,71,73,79,83,89,101,103,107,113,131,137,139,149,151,157,163,167,173,179,181,191,197,199,211,227,229,233,257,269,277,283,311,349,359,373,379,389,397,401,409,421,431,439,443,449,457,463,491,521,569,587,593,617,647,653,683,701,751,829,863,911,929,937,947,971,983,1013,1019,1039,1069,1087,1229,1301,1303,1307,1409,1487,1973,2027,2039,2081,2083,2357,2399,2467,2539,2753,2791,3089,3119,3137,3361,3457,3491,3881,3923,4111,4159,4229,4673,4933,6047,6143,6659,7039,7129,8209,9281,10259,12547,28927,32479,35747,37123,57853,59263,68041,71699,100279,127997,141769,156577,228127,257857,284881,315409,319489,366497,415159,426913,461239,530197,581047,663991,727249,737719,773027,783799,802231,826807,860599,907397,921601,999043,1039327,1376257,1383391,1465987,1597441,1608611,1794049,1843201,1928099,2493347,2526721,2654209,2829751,3072001,3321271,3391489,3476387,3689911,3956737,4079617,4189091,4582307,4866049,5053441,5196707,5311927,5737379,5828023,5901751,6270391,6417847,6474659,6537217,6782977,6884791,7815169,8122369,8134657,8257537,8380417,8973751,9166849,10027009,10106881,10838017,11059201,11575297,13664257,14155777,14942209,15052801,15556609,15974401,16244737,16465921,16588801,17448961,17522689,18382849,18800641,20213761,21577729,22142977,22794241,23961601,24035329,24576001,26787841,26910721,28336129,29147137,29245441,30007297,30105601,31113217,31469569,31948801,33005569,33189889,34652161,35094529,36372481,37920769,38535169,39223297,40058881,40329217,40427521,41680897,42786817,43081729,43327489,43769857,43868161,45588481,45907969,49274881,50896897,52617217,54878209,55197697,57335809,58441729,61808641,62939137,63356929,63897601,64757761,65028097,66379777,67411969,67903489,69206017,71393281,72744961,72990721,73678849,74981377,75399169,75472897,76185601,77291521,79527937]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem primeTags_sound {r : ℕ} (h : r ∈ primeTags) : r.Prime := by
  simp only [primeTags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private abbrev absentRow (q : ℕ) : List ℕ → Bool
  | [] => decide (q < 2 ∨ q=13 ∨ (q≠5 ∧ 3 ∣ q+1) ∨ 5 ∣ q+1)
  | r::rs => decide (1<r ∧ r<q ∧ r∣q) ||
      (decide (r ∈ primeTags ∧ r≠2 ∧ r≠11 ∧ r∣q+1) && absentRow r rs)

private theorem absentRow_sound {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (no13 : 13 ∉ P)
    (n3 : ∀ p ∈ P, 3 ∣ p+1 → p=5) (n5 : ∀ p ∈ P, ¬5 ∣ p+1)
    (close : ∀ r : ℕ, r.Prime → r≠2 → r≠11 → ∀ p ∈ P, r∣p+1 → r∈P)
    {q : ℕ} {rs : List ℕ} (cert : absentRow q rs = true) : q ∉ P := by
  intro mem
  induction rs generalizing q with
  | nil =>
    simp only [absentRow,decide_eq_true_eq] at cert
    rcases cert with tiny|rfl|⟨ne,d⟩|d
    · exact (hP q mem).1.two_le.not_gt tiny
    · exact no13 mem
    · exact ne (n3 q mem d)
    · exact n5 q mem d
  | cons r rs ih =>
    simp only [absentRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cert
    rcases cert with ⟨gt,lt,d⟩ | ⟨⟨prime,n2,n11,d⟩,tail⟩
    · rcases (Nat.dvd_prime (hP q mem).1).mp d with one|same <;> omega
    · exact ih tail (close r (primeTags_sound prime) n2 n11 q mem d)

private abbrev absentBlock (start : ℕ) (rows : List (List ℕ)) : Bool :=
  (rows.zipIdx start).all (fun (r,i) => absentRow (16384*i+1) r)

private theorem block_sound {start m : ℕ} {rows : List (List ℕ)}
    (lo : start ≤ m) (hi : m < start+rows.length) (ok : absentBlock start rows=true) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  induction rows generalizing start with
  | nil => simp at hi; omega
  | cons r rows ih =>
    simp only [absentBlock,List.zipIdx_cons,List.all_cons,Bool.and_eq_true] at ok
    by_cases eq : m=start
    · subst m
      exact ⟨r,ok.1⟩
    · exact ih (start := start+1) (by omega) (by simp at hi; omega) ok.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock0 {m : ℕ} (lo : 0 ≤ m) (hi : m < 256) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[],[13],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[53],[],[],[41],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[17],[],[],[7],[],[3],[5],[],[3],[319489],[],[3],[],[],[3],[13],[],[],[35747],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[19],[],[],[19],[],[3],[5],[],[3],[37,19],[],[3],[],[],[3],[7],[],[],[101],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[389],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[59],[],[],[1303,163,41],[],[3],[5],[],[3],[113],[],[3],[],[],[3],[13],[],[],[11],[],[3],[5],[],[3],[181],[],[3],[],[],[3],[23],[],[],[7],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[971],[],[],[31],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[1033],[],[],[1376257,13],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[7],[],[],[17],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[1597441,23],[],[],[13],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[1579],[],[],[17],[],[3],[5],[],[3],[1794049],[],[3],[],[],[3],[1843201,921601,163,41],[],[],[113],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[47],[],[],[7],[],[3],[5],[],[3],[257],[],[3],[],[],[3],[11]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 256 = 0+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock256 {m : ℕ} (lo : 256 ≤ m) (hi : m < 512) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[557],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[23],[],[],[23],[],[3],[5],[],[3],[1187],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[67,17],[],[3],[],[],[3],[43],[],[],[1867],[],[3],[5],[],[3],[179],[],[3],[],[],[3],[13],[],[],[59],[],[3],[5],[],[3],[2654209],[],[3],[],[],[3],[71],[],[],[53],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[521],[],[],[139],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[3072001,17],[],[],[29],[],[3],[5],[],[3],[347],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[1087,17],[],[3],[],[],[3],[19],[],[],[23],[],[3],[5],[],[3],[3391489],[],[3],[],[],[3],[11],[],[],[37],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[479],[],[],[17],[],[3],[5],[],[3],[823],[],[3],[],[],[3],[811],[],[],[7],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[29],[],[],[17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[23],[],[],[3956737,8209],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[4079617,257],[],[3],[5],[],[3],[137],[],[3],[],[],[3],[13],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 512 = 256+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock512 {m : ℕ} (lo : 512 ≤ m) (hi : m < 768) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[31],[],[],[41],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[17],[],[],[71],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[2027],[],[],[7],[],[3],[5],[],[3],[1787],[],[3],[],[],[3],[17],[],[],[19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[13],[],[3],[5],[],[3],[4866049],[],[3],[],[],[3],[7],[],[],[167],[],[3],[5],[],[3],[107],[],[3],[],[],[3],[23],[],[],[11],[],[3],[5],[],[3],[37,19],[],[3],[],[],[3],[19],[],[],[41],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[37],[],[],[1523],[],[3],[5],[],[3],[12547,3137],[],[3],[],[],[3],[79],[],[],[7],[],[3],[5],[],[3],[83],[],[3],[],[],[3],[10259],[],[],[541],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[19],[],[],[17],[],[3],[5],[],[3],[433],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[73],[],[3],[],[],[3],[367],[],[],[89],[],[3],[5],[],[3],[1069],[],[3],[],[],[3],[37,19],[],[],[2719],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[151],[],[3],[5],[],[3],[1361],[],[3],[],[],[3],[103],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 768 = 512+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock768 {m : ℕ} (lo : 768 ≤ m) (hi : m < 1024) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[7],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[139],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[6537217,1087,17],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[7],[],[],[29],[],[3],[5],[],[3],[653],[],[3],[],[],[3],[23],[],[],[6782977,3391489],[],[3],[5],[],[3],[359],[],[3],[],[],[3],[2741],[],[],[29],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[877],[],[],[19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[1613],[],[],[7],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[277,139],[],[],[109],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[2539],[],[3],[5],[],[3],[397,199],[],[3],[],[],[3],[7],[],[],[83],[],[3],[5],[],[3],[809],[],[3],[],[],[3],[107],[],[],[73],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[43],[],[],[11],[],[3],[5],[],[3],[7815169],[],[3],[],[],[3],[173],[],[],[23],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[31],[],[],[8134657,581047,13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[68041,13],[],[],[8257537,137],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[8380417,23]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 1024 = 768+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock1024 {m : ℕ} (lo : 1024 ≤ m) (hi : m < 1280) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[5],[],[3],[19],[],[3],[],[],[3],[457,229],[],[],[773027],[],[3],[5],[],[3],[251],[],[3],[],[],[3],[17],[],[],[151,19],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[101],[],[],[149],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[13],[],[],[223],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[683],[],[],[11],[],[3],[5],[],[3],[9166849],[],[3],[],[],[3],[7],[],[],[53],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[383],[],[],[19],[],[3],[5],[],[3],[431],[],[3],[],[],[3],[3833],[],[],[1979],[],[3],[5],[],[3],[4933,2467,617],[],[3],[],[],[3],[23],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[47],[],[],[7],[],[3],[5],[],[3],[349],[],[3],[],[],[3],[19],[],[],[17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[109],[],[],[97],[],[3],[5],[],[3],[10027009],[],[3],[],[],[3],[7],[],[],[2953],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[11],[],[],[29],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[389],[],[],[2003],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[2693],[],[],[11],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 1280 = 1024+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock1280 {m : ℕ} (lo : 1280 ≤ m) (hi : m < 1536) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[5],[],[3],[3023],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[509],[],[3],[],[],[3],[17],[],[],[23],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[79],[],[],[10838017,19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[1129],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[11059201,10259],[],[],[67],[],[3],[5],[],[3],[647],[],[3],[],[],[3],[29],[],[],[13],[],[3],[5],[],[3],[1549],[],[3],[],[],[3],[59],[],[],[103],[],[3],[5],[],[3],[467],[],[3],[],[],[3],[71],[],[],[7],[],[3],[5],[],[3],[293],[],[3],[],[],[3],[11],[],[],[11575297,826807,181,13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[61],[],[],[19],[],[3],[5],[],[3],[163],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[31],[],[],[17],[],[3],[5],[],[3],[1531],[],[3],[],[],[3],[113],[],[],[983],[],[3],[5],[],[3],[173],[],[3],[],[],[3],[13],[],[],[3863],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[67,17],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[23],[],[],[1913],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[103,13],[],[],[37],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 1536 = 1280+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock1536 {m : ℕ} (lo : 1536 ≤ m) (hi : m < 1792) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[5],[],[3],[1297],[],[3],[],[],[3],[7],[],[],[31],[],[3],[5],[],[3],[67],[],[3],[],[],[3],[17],[],[],[13],[],[3],[5],[],[3],[643],[],[3],[],[],[3],[11],[],[],[677],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[43],[],[],[101],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[53],[],[],[7],[],[3],[5],[],[3],[139],[],[3],[],[],[3],[547],[],[],[37,19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[41],[],[],[653],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[7],[],[],[23],[],[3],[5],[],[3],[151],[],[3],[],[],[3],[83],[],[],[13664257,359],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[13],[],[],[29],[],[3],[5],[],[3],[277],[],[3],[],[],[3],[739],[],[],[307],[],[3],[5],[],[3],[284881,13],[],[3],[],[],[3],[3203],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[71],[],[],[14155777,13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[17],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[19],[],[],[11],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[751,47],[],[],[23],[],[3],[5]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 1792 = 1536+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock1792 {m : ℕ} (lo : 1792 ≤ m) (hi : m < 2048) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[199],[],[3],[],[],[3],[97],[],[],[1181],[],[3],[5],[],[3],[73],[],[3],[],[],[3],[17],[],[],[7],[],[3],[5],[],[3],[14942209],[],[3],[],[],[3],[1087],[],[],[227],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[79],[],[],[43],[],[3],[5],[],[3],[156577,79],[],[3],[],[],[3],[7],[],[],[41],[],[3],[5],[],[3],[109],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[47],[],[],[107],[],[3],[5],[],[3],[15556609],[],[3],[],[],[3],[11],[],[],[661],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[31],[],[],[7],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[37123,9281],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[15974401,19],[],[],[13],[],[3],[5],[],[3],[263],[],[3],[],[],[3],[7],[],[],[17],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[89],[],[],[16244737,8122369],[],[3],[5],[],[3],[1559],[],[3],[],[],[3],[13],[],[],[19],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[16465921,68041,13],[],[],[31],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[16588801,37,19],[],[],[7],[],[3],[5],[],[3],[71],[],[3],[],[],[3],[523],[],[],[2447],[],[3],[5],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 2048 = 1792+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock2048 {m : ℕ} (lo : 2048 ≤ m) (hi : m < 2304) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[7],[],[3],[],[],[3],[19],[],[],[89],[],[3],[5],[],[3],[607],[],[3],[],[],[3],[7],[],[],[47],[],[3],[5],[],[3],[409],[],[3],[],[],[3],[73,37,19],[],[],[37],[],[3],[5],[],[3],[141769],[],[3],[],[],[3],[2273],[],[],[11],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[19],[],[],[29],[],[3],[5],[],[3],[3547],[],[3],[],[],[3],[17448961,101],[],[],[7],[],[3],[5],[],[3],[17522689],[],[3],[],[],[3],[967],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[1608611],[],[],[83],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[37,19],[],[3],[5],[],[3],[2957],[],[3],[],[],[3],[13],[],[],[4799],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[23],[],[],[167],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[683],[],[],[17],[],[3],[5],[],[3],[829],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[18382849],[],[3],[],[],[3],[4091],[],[],[2677],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[11],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[19],[],[3],[5],[],[3],[383],[],[3],[],[],[3],[18800641,29],[],[],[3947],[],[3],[5],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 2304 = 2048+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock2304 {m : ℕ} (lo : 2304 ≤ m) (hi : m < 2560) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[13],[],[3],[],[],[3],[37],[],[],[47],[],[3],[5],[],[3],[79],[],[3],[],[],[3],[17],[],[],[929],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[821],[],[3],[],[],[3],[41],[],[],[67],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[673],[],[],[727],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[7],[],[],[1223],[],[3],[5],[],[3],[139],[],[3],[],[],[3],[11],[],[],[3361,41],[],[3],[5],[],[3],[149],[],[3],[],[],[3],[233],[],[],[2829751,17],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[3919],[],[],[11],[],[3],[5],[],[3],[173],[],[3],[],[],[3],[449],[],[],[7],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[419],[],[],[17],[],[3],[5],[],[3],[599],[],[3],[],[],[3],[7],[],[],[43],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[67,17],[],[],[229],[],[3],[5],[],[3],[227],[],[3],[],[],[3],[277],[],[],[61],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[107],[],[],[13],[],[3],[5],[],[3],[1013],[],[3],[],[],[3],[23],[],[],[7],[],[3],[5],[],[3],[53]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 2560 = 2304+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock2560 {m : ℕ} (lo : 2560 ≤ m) (hi : m < 2816) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[],[],[3],[11],[],[],[19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[29],[],[3],[5],[],[3],[1928099],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[269],[],[3],[],[],[3],[17],[],[],[3119],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[19],[],[],[733],[],[3],[5],[],[3],[21577729],[],[3],[],[],[3],[29],[],[],[37],[],[3],[5],[],[3],[131],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[29],[],[],[71],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[73],[],[],[23],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[22142977,13],[],[3],[5],[],[3],[167],[],[3],[],[],[3],[2437],[],[],[53],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[11],[],[],[13],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[2089],[],[],[193],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[67],[],[],[7],[],[3],[5],[],[3],[271],[],[3],[],[],[3],[1039],[],[],[47],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[467],[],[],[79],[],[3],[5],[],[3],[3583],[],[3],[],[],[3],[7],[],[],[3847],[],[3],[5],[],[3],[29],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 2816 = 2560+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock2816 {m : ℕ} (lo : 2816 ≤ m) (hi : m < 3072) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[],[],[3],[211],[],[],[257],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[17],[],[],[3321271,415159],[],[3],[5],[],[3],[181],[],[3],[],[],[3],[13],[],[],[19],[],[3],[5],[],[3],[89],[],[3],[],[],[3],[37],[],[],[7],[],[3],[5],[],[3],[1973],[],[3],[],[],[3],[43],[],[],[811],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[701],[],[3],[5],[],[3],[73],[],[3],[],[],[3],[7],[],[],[823],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[23961601,17],[],[],[11],[],[3],[5],[],[3],[24035329],[],[3],[],[],[3],[113],[],[],[31],[],[3],[5],[],[3],[197],[],[3],[],[],[3],[1693],[],[],[173],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[41],[],[],[7],[],[3],[5],[],[3],[2753],[],[3],[],[],[3],[227],[],[],[17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[24576001,67,17],[],[],[71],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[7],[],[],[151],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[79],[],[],[23],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[937],[],[3],[],[],[3],[11],[],[],[971],[],[3],[5],[],[3],[631],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 3072 = 2816+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock3072 {m : ℕ} (lo : 3072 ≤ m) (hi : m < 3328) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[3],[29],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[17],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[223],[],[],[101],[],[3],[5],[],[3],[233],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[953],[],[],[19],[],[3],[5],[],[3],[107],[],[3],[],[],[3],[59],[],[],[3689911,461239],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[113],[],[],[6277],[],[3],[5],[],[3],[127],[],[3],[],[],[3],[641],[],[],[7],[],[3],[5],[],[3],[5087],[],[3],[],[],[3],[19],[],[],[37],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[4241],[],[],[2609],[],[3],[5],[],[3],[1759],[],[3],[],[],[3],[7],[],[],[2579],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[13],[],[],[17],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[61],[],[],[11],[],[3],[5],[],[3],[1033],[],[3],[],[],[3],[26787841,41],[],[],[17],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[26910721,2039],[],[],[7],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[47],[],[],[149],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[31],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 3328 = 3072+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock3328 {m : ℕ} (lo : 3328 ≤ m) (hi : m < 3584) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[7],[],[],[131],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[17],[],[],[2493347],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[1861],[],[],[67],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[439],[],[],[23],[],[3],[5],[],[3],[103,13],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[6659],[],[3],[],[],[3],[401],[],[],[31],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[37],[],[],[11],[],[3],[5],[],[3],[5563],[],[3],[],[],[3],[7],[],[],[61],[],[3],[5],[],[3],[3343],[],[3],[],[],[3],[1831],[],[],[211],[],[3],[5],[],[3],[28336129],[],[3],[],[],[3],[107],[],[],[157],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[19],[],[],[47],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[3001],[],[],[7],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[29],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[43],[],[],[17],[],[3],[5],[],[3],[197],[],[3],[],[],[3],[7],[],[],[1049],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[11],[],[],[29147137,53],[],[3],[5],[],[3],[67],[],[3],[],[],[3],[29245441,751,47],[],[],[5519],[],[3],[5],[],[3],[191],[],[3],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 3584 = 3328+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock3584 {m : ℕ} (lo : 3584 ≤ m) (hi : m < 3840) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[23],[],[],[11],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[17],[],[],[7],[],[3],[5],[],[3],[167],[],[3],[],[],[3],[1949],[],[],[73,37,19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[157,79],[],[3],[],[],[3],[7],[],[],[359],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[89],[],[],[30007297,71],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[30105601,15052801,59263,463,29],[],[],[1277],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[79],[],[],[103,13],[],[3],[5],[],[3],[139],[],[3],[],[],[3],[3881],[],[],[7],[],[3],[5],[],[3],[101],[],[3],[],[],[3],[11],[],[],[23],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[1231],[],[],[71],[],[3],[5],[],[3],[659],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[5927],[],[3],[],[],[3],[19],[],[],[19],[],[3],[5],[],[3],[223],[],[3],[],[],[3],[31],[],[],[43],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[2399],[],[],[31113217,15556609],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[373,17],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[13],[],[],[131],[],[3],[5],[],[3],[7],[],[3],[],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 3840 = 3584+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock3840 {m : ℕ} (lo : 3840 ≤ m) (hi : m < 4096) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[1187],[],[],[113],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[7],[],[],[29],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[6271],[],[],[31],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[11],[],[],[29],[],[3],[5],[],[3],[2081],[],[3],[],[],[3],[31948801,15974401,19],[],[],[13],[],[3],[5],[],[3],[491],[],[3],[],[],[3],[4451],[],[],[7],[],[3],[5],[],[3],[151],[],[3],[],[],[3],[23],[],[],[1039327,32479],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[29],[],[],[530197,179],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[7],[],[],[1303],[],[3],[5],[],[3],[617],[],[3],[],[],[3],[37],[],[],[79],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[53],[],[],[19],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[2237],[],[],[17],[],[3],[5],[],[3],[7039],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[33005569],[],[3],[],[],[3],[59],[],[],[4909],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[23],[],[3],[5],[],[3],[173],[],[3],[],[],[3],[773],[],[],[11],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[8191]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 4096 = 3840+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock4096 {m : ℕ} (lo : 4096 ≤ m) (hi : m < 4352) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[13],[],[3],[5],[],[3],[257],[],[3],[],[],[3],[17],[],[],[2969],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[197],[],[],[7],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[107],[],[],[373],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[83],[],[],[109],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[7],[],[],[1697],[],[3],[5],[],[3],[283],[],[3],[],[],[3],[199],[],[],[47],[],[3],[5],[],[3],[89],[],[3],[],[],[3],[41],[],[],[23],[],[3],[5],[],[3],[7793],[],[3],[],[],[3],[11],[],[],[73],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[34652161,19],[],[],[7],[],[3],[5],[],[3],[4289],[],[3],[],[],[3],[31],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[2053],[],[],[17],[],[3],[5],[],[3],[1433],[],[3],[],[],[3],[7],[],[],[19],[],[3],[5],[],[3],[35094529],[],[3],[],[],[3],[1721],[],[],[13],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[331],[],[],[37],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[101],[],[],[41],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[727249],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 4352 = 4096+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock4352 {m : ℕ} (lo : 4352 ≤ m) (hi : m < 4608) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[61],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[67],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[89],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[271],[],[],[1619],[],[3],[5],[],[3],[83],[],[3],[],[],[3],[13],[],[],[11],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[911],[],[],[43],[],[3],[5],[],[3],[4093],[],[3],[],[],[3],[36372481,683],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[1307],[],[],[829],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[47],[],[],[103],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[71],[],[3],[],[],[3],[6301],[],[],[6329],[],[3],[5],[],[3],[4673],[],[3],[],[],[3],[67,17],[],[],[17],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[37],[],[],[139],[],[3],[5],[],[3],[5311927,663991,71],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[1019],[],[],[19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[1847],[],[],[11],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[7],[],[],[173],[],[3],[5],[],[3],[1301],[],[3],[],[],[3],[13],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 4608 = 4352+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock4608 {m : ℕ} (lo : 4608 ≤ m) (hi : m < 4864) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[401],[],[3],[5],[],[3],[131],[],[3],[],[],[3],[17],[],[],[101],[],[3],[5],[],[3],[37920769],[],[3],[],[],[3],[7283],[],[],[79],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[17],[],[],[7],[],[3],[5],[],[3],[569],[],[3],[],[],[3],[1069],[],[],[3476387],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[19],[],[],[13],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[7],[],[],[127],[],[3],[5],[],[3],[38535169],[],[3],[],[],[3],[11],[],[],[239],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[191],[],[],[29],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[577],[],[],[11],[],[3],[5],[],[3],[6491],[],[3],[],[],[3],[2357],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[67],[],[],[17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[53],[],[],[39223297,139],[],[3],[5],[],[3],[1637],[],[3],[],[],[3],[7],[],[],[31],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[29],[],[],[1597],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[151],[],[],[991],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[4483],[],[],[19],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[113],[],[],[7]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 4864 = 4608+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock4864 {m : ℕ} (lo : 4864 ≤ m) (hi : m < 5120) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[5],[],[3],[1109],[],[3],[],[],[3],[11],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[40058881,449],[],[],[47],[],[3],[5],[],[3],[463],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[179],[],[3],[],[],[3],[59],[],[],[40329217,157,79],[],[3],[5],[],[3],[1381],[],[3],[],[],[3],[40427521,20213761,10106881,5053441,2526721,53],[],[],[41],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[139],[],[],[37,19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[23],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[5828023,173],[],[],[2887],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[311],[],[3],[5],[],[3],[859],[],[3],[],[],[3],[7],[],[],[277],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[743],[],[],[17],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[5901751,737719],[],[3],[5],[],[3],[521],[],[3],[],[],[3],[426913,113],[],[],[17],[],[3],[5],[],[3],[193],[],[3],[],[],[3],[1229],[],[],[7],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[37],[],[],[41680897,1013],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[431],[],[],[23],[],[3],[5],[],[3],[2281],[],[3],[],[],[3],[7],[],[],[7901],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 5120 = 4864+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock5120 {m : ℕ} (lo : 5120 ≤ m) (hi : m < 5376) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[5],[],[3],[367],[],[3],[],[],[3],[17],[],[],[19],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[4243],[],[],[457,229],[],[3],[5],[],[3],[503],[],[3],[],[],[3],[3673],[],[],[29],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[31],[],[],[7],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[271],[],[3],[5],[],[3],[167],[],[3],[],[],[3],[7],[],[],[42786817,103,13],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[1383391,17],[],[],[11],[],[3],[5],[],[3],[999043,379],[],[3],[],[],[3],[29],[],[],[443],[],[3],[5],[],[3],[43081729],[],[3],[],[],[3],[149],[],[],[13],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[1213],[],[],[7],[],[3],[5],[],[3],[43327489],[],[3],[],[],[3],[1301],[],[],[191],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[23],[],[],[73],[],[3],[5],[],[3],[67,17],[],[3],[],[],[3],[7],[],[],[127997],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[1571],[],[],[43769857,59],[],[3],[5],[],[3],[827],[],[3],[],[],[3],[43868161,13],[],[],[6270391,783799],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[11],[],[],[67],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 5376 = 5120+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock5376 {m : ℕ} (lo : 5376 ≤ m) (hi : m < 5632) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[5],[],[3],[23],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[1409],[],[3],[],[],[3],[79],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[1907],[],[],[19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[439],[],[3],[5],[],[3],[191],[],[3],[],[],[3],[23],[],[],[23],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[43],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[19],[],[],[1709],[],[3],[5],[],[3],[6417847,802231,100279],[],[3],[],[],[3],[691],[],[],[7],[],[3],[5],[],[3],[3923],[],[3],[],[],[3],[1459],[],[],[37,19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[67,17],[],[],[2749],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[7],[],[],[17],[],[3],[5],[],[3],[1789],[],[3],[],[],[3],[1039],[],[],[41],[],[3],[5],[],[3],[181],[],[3],[],[],[3],[45588481,22794241,23],[],[],[11],[],[3],[5],[],[3],[67],[],[3],[],[],[3],[13],[],[],[97],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[137],[],[],[7],[],[3],[5],[],[3],[45907969],[],[3],[],[],[3],[101],[],[],[167],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[4189091],[],[],[59],[],[3],[5]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 5632 = 5376+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock5632 {m : ℕ} (lo : 5632 ≤ m) (hi : m < 5888) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[11],[],[3],[],[],[3],[7],[],[],[193],[],[3],[5],[],[3],[83],[],[3],[],[],[3],[23],[],[],[13],[],[3],[5],[],[3],[1289],[],[3],[],[],[3],[17],[],[],[397,199],[],[3],[5],[],[3],[179],[],[3],[],[],[3],[29],[],[],[181,13],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[103],[],[3],[],[],[3],[29],[],[],[43],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[37,19],[],[],[11],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[7],[],[],[839],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[19],[],[],[2857],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[13],[],[],[809],[],[3],[5],[],[3],[139],[],[3],[],[],[3],[23],[],[],[17],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[59],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[19],[],[],[157],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[101],[],[],[7129],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[11],[],[],[71],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[47],[],[],[6884791,860599],[],[3],[5],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 5888 = 5632+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock5888 {m : ℕ} (lo : 5888 ≤ m) (hi : m < 6144) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[29],[],[3],[],[],[3],[17],[],[],[11],[],[3],[5],[],[3],[197],[],[3],[],[],[3],[233],[],[],[7],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[1787],[],[],[389],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[41],[],[],[229],[],[3],[5],[],[3],[443],[],[3],[],[],[3],[7],[],[],[2753],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[13],[],[],[37],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[149],[],[],[19],[],[3],[5],[],[3],[953],[],[3],[],[],[3],[23],[],[],[379],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[49274881,67,17],[],[],[7],[],[3],[5],[],[3],[57853,28927,113],[],[3],[],[],[3],[11],[],[],[29],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[19],[],[],[13],[],[3],[5],[],[3],[593],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[257857,4159],[],[],[599],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[13],[],[],[2999],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[31],[],[],[937,67,17],[],[3],[5],[],[3],[167],[],[3],[],[],[3],[29],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[23],[],[],[23],[],[3],[5],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 6144 = 5888+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock6144 {m : ℕ} (lo : 6144 ≤ m) (hi : m < 6400) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[7],[],[3],[],[],[3],[17],[],[],[4582307],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[7],[],[],[41],[],[3],[5],[],[3],[37,19],[],[3],[],[],[3],[17],[],[],[61],[],[3],[5],[],[3],[73],[],[3],[],[],[3],[11],[],[],[31],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[228127,7129],[],[],[50896897,13],[],[3],[5],[],[3],[8513],[],[3],[],[],[3],[367],[],[],[7],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[1493],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[2131],[],[],[137],[],[3],[5],[],[3],[311],[],[3],[],[],[3],[7],[],[],[19],[],[3],[5],[],[3],[857],[],[3],[],[],[3],[787],[],[],[463],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[59],[],[],[17],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[251],[],[],[2711],[],[3],[5],[],[3],[163],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[6793],[],[3],[],[],[3],[23],[],[],[79],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[43],[],[3],[5],[],[3],[1259],[],[3],[],[],[3],[7],[],[],[67],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[8689],[],[],[11],[],[3],[5],[],[3],[13]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 6400 = 6144+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock6400 {m : ℕ} (lo : 6400 ≤ m) (hi : m < 6656) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[],[],[3],[17],[],[],[73],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[2389],[],[],[52617217,4229],[],[3],[5],[],[3],[349],[],[3],[],[],[3],[1427],[],[],[7],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[223],[],[],[1229],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[73,37,19],[],[],[29],[],[3],[5],[],[3],[1951],[],[3],[],[],[3],[7],[],[],[23],[],[3],[5],[],[3],[317],[],[3],[],[],[3],[197],[],[],[29],[],[3],[5],[],[3],[9203],[],[3],[],[],[3],[4337],[],[],[59],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[37],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[2393],[],[],[7],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[13],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[31],[],[],[6247],[],[3],[5],[],[3],[67],[],[3],[],[],[3],[7],[],[],[3253],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[227],[],[],[127],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[19],[],[],[139],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[229],[],[],[13],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[83],[],[],[7],[],[3],[5],[],[3],[59],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 6656 = 6400+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock6656 {m : ℕ} (lo : 6656 ≤ m) (hi : m < 6912) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[],[],[3],[17],[],[],[31],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[277],[],[],[257],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[7],[],[],[53],[],[3],[5],[],[3],[54878209],[],[3],[],[],[3],[863],[],[],[107],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[71],[],[],[11],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[727],[],[],[55197697,19],[],[3],[5],[],[3],[101],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[157],[],[],[1481],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[67],[],[],[41],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[6659],[],[3],[5],[],[3],[7547],[],[3],[],[],[3],[401],[],[],[17],[],[3],[5],[],[3],[5701],[],[3],[],[],[3],[1151],[],[],[13],[],[3],[5],[],[3],[271],[],[3],[],[],[3],[37,19],[],[],[19],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[2377],[],[],[6047],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[383],[],[],[11],[],[3],[5],[],[3],[83],[],[3],[],[],[3],[7],[],[],[29],[],[3],[5],[],[3],[1171],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 6912 = 6656+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock6912 {m : ℕ} (lo : 6912 ≤ m) (hi : m < 7168) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[3],[17],[],[],[5881],[],[3],[5],[],[3],[1409],[],[3],[],[],[3],[2803],[],[],[71],[],[3],[5],[],[3],[7703],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[1423],[],[3],[],[],[3],[1823],[],[],[5196707],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[29],[],[],[467],[],[3],[5],[],[3],[57335809],[],[3],[],[],[3],[7],[],[],[43],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[11],[],[],[13],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[23],[],[],[97],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[71],[],[],[11],[],[3],[5],[],[3],[79],[],[3],[],[],[3],[73],[],[],[7],[],[3],[5],[],[3],[281],[],[3],[],[],[3],[137],[],[],[37],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[151],[],[],[61],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[7],[],[],[757],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[101],[],[],[19],[],[3],[5],[],[3],[58441729],[],[3],[],[],[3],[13],[],[],[83],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[8053],[],[],[191],[],[3],[5],[],[3],[29],[],[3],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 7168 = 6912+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock7168 {m : ℕ} (lo : 7168 ≤ m) (hi : m < 7424) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[17],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[173],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[829],[],[3],[5],[],[3],[8627],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[307],[],[3],[],[],[3],[8783],[],[],[113],[],[3],[5],[],[3],[137],[],[3],[],[],[3],[19],[],[],[47],[],[3],[5],[],[3],[103],[],[3],[],[],[3],[13],[],[],[71],[],[3],[5],[],[3],[1009],[],[3],[],[],[3],[41],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[47],[],[],[41],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[37],[],[],[233],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[7],[],[],[17],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[13],[],[],[29],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[11],[],[],[1093],[],[3],[5],[],[3],[71],[],[3],[],[],[3],[127],[],[],[7069],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[23],[],[],[7],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[43],[],[],[41],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[3881],[],[],[13],[],[3],[5],[],[3],[883],[],[3],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 7424 = 7168+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock7424 {m : ℕ} (lo : 7424 ≤ m) (hi : m < 7680) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[7],[],[],[109],[],[3],[5],[],[3],[5659],[],[3],[],[],[3],[317],[],[],[929],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[881],[],[],[8219],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[19],[],[],[647],[],[3],[5],[],[3],[499],[],[3],[],[],[3],[571],[],[],[7],[],[3],[5],[],[3],[7211],[],[3],[],[],[3],[31],[],[],[73],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[23],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[7],[],[],[79],[],[3],[5],[],[3],[1117],[],[3],[],[],[3],[61808641,1487],[],[],[11],[],[3],[5],[],[3],[421,211,53],[],[3],[],[],[3],[73,37,19],[],[],[103],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[59],[],[],[17],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[191],[],[],[7],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[2221],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[97],[],[],[337],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[37],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[137],[],[],[43],[],[3],[5],[],[3],[4073],[],[3],[],[],[3],[89],[],[],[8973751,41],[],[3],[5],[],[3],[4639],[],[3],[],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 7680 = 7424+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock7680 {m : ℕ} (lo : 7680 ≤ m) (hi : m < 7936) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[11],[],[],[62939137,31469569],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[1465987,366497],[],[],[7],[],[3],[5],[],[3],[5737379],[],[3],[],[],[3],[17],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[63356929],[],[3],[],[],[3],[7],[],[],[2531],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[19],[],[],[131],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[79],[],[],[29],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[67],[],[],[223],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[63897601,31948801,15974401,19],[],[],[7],[],[3],[5],[],[3],[1429],[],[3],[],[],[3],[4363],[],[],[1237],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[61],[],[],[17],[],[3],[5],[],[3],[37,19],[],[3],[],[],[3],[7],[],[],[10289],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[29],[],[],[23],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[599],[],[],[11],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[41],[],[],[241],[],[3],[5],[],[3],[701],[],[3],[],[],[3],[64757761,83],[],[],[7],[],[3],[5],[],[3],[2729],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 7936 = 7680+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock7936 {m : ℕ} (lo : 7936 ≤ m) (hi : m < 8192) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[],[65028097,617],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[47],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[31],[],[],[6607],[],[3],[5],[],[3],[461],[],[3],[],[],[3],[53],[],[],[19],[],[3],[5],[],[3],[3221],[],[3],[],[],[3],[47],[],[],[13],[],[3],[5],[],[3],[229],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[103,13],[],[3],[],[],[3],[7309],[],[],[7039],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[19],[],[],[11],[],[3],[5],[],[3],[1993],[],[3],[],[],[3],[7],[],[],[31],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[23],[],[],[569],[],[3],[5],[],[3],[4373],[],[3],[],[],[3],[4111,257],[],[],[17],[],[3],[5],[],[3],[47],[],[3],[],[],[3],[19],[],[],[66379777,33189889],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[853],[],[],[67,17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[307],[],[],[2351],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[191],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[11],[],[],[157],[],[3],[5],[],[3],[547],[],[3],[],[],[3],[17],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 8192 = 7936+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock8192 {m : ℕ} (lo : 8192 ≤ m) (hi : m < 8448) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[13],[],[3],[5],[],[3],[89],[],[3],[],[],[3],[809],[],[],[11],[],[3],[5],[],[3],[3323],[],[3],[],[],[3],[149],[],[],[7],[],[3],[5],[],[3],[67411969],[],[3],[],[],[3],[13],[],[],[6151],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[113],[],[],[269],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[7],[],[],[19],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[163],[],[],[53],[],[3],[5],[],[3],[67903489],[],[3],[],[],[3],[29],[],[],[43],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[13],[],[],[107],[],[3],[5],[],[3],[4903],[],[3],[],[],[3],[19],[],[],[7],[],[3],[5],[],[3],[9733],[],[3],[],[],[3],[11],[],[],[17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[389],[],[],[283,71],[],[3],[5],[],[3],[179],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[61],[],[3],[],[],[3],[19],[],[],[13],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[9479],[],[],[181,13],[],[3],[5],[],[3],[109],[],[3],[],[],[3],[23],[],[],[47],[],[3],[5],[],[3],[71],[],[3],[],[],[3],[31],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[17],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 8448 = 8192+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock8448 {m : ℕ} (lo : 8448 ≤ m) (hi : m < 8704) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[69206017,19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[59],[],[],[617],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[7],[],[],[1873],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[103],[],[],[97],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[11],[],[],[127],[],[3],[5],[],[3],[3491],[],[3],[],[],[3],[2539],[],[],[31],[],[3],[5],[],[3],[907397],[],[3],[],[],[3],[6827],[],[],[7],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[23],[],[],[19],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[269],[],[],[1433],[],[3],[5],[],[3],[251],[],[3],[],[],[3],[7],[],[],[13],[],[3],[5],[],[3],[67],[],[3],[],[],[3],[379],[],[],[17],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[19],[],[],[557],[],[3],[5],[],[3],[167],[],[3],[],[],[3],[13],[],[],[41],[],[3],[5],[],[3],[107],[],[3],[],[],[3],[101],[],[],[7],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[653],[],[],[47],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[11],[],[],[29],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[23],[],[3],[5],[],[3],[6474659],[],[3],[],[],[3],[13],[],[],[11]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 8704 = 8448+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock8704 {m : ℕ} (lo : 8704 ≤ m) (hi : m < 8960) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[5],[],[3],[31],[],[3],[],[],[3],[71393281,47],[],[],[79],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[29],[],[],[89],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[61],[],[],[7],[],[3],[5],[],[3],[71],[],[3],[],[],[3],[23],[],[],[2557],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[53],[],[],[13],[],[3],[5],[],[3],[97],[],[3],[],[],[3],[7],[],[],[541],[],[3],[5],[],[3],[103],[],[3],[],[],[3],[211,53],[],[],[83],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[3643],[],[],[2083,521],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[11],[],[],[19],[],[3],[5],[],[3],[983],[],[3],[],[],[3],[71],[],[],[7],[],[3],[5],[],[3],[37],[],[3],[],[],[3],[101],[],[],[11],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[72744961,36372481,683],[],[],[137],[],[3],[5],[],[3],[127],[],[3],[],[],[3],[7],[],[],[23],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[72990721,1307],[],[],[3457,13],[],[3],[5],[],[3],[53],[],[3],[],[],[3],[1361],[],[],[61],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[1193],[],[],[43],[],[3],[5],[],[3],[641],[],[3],[],[],[3],[17],[],[],[7],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 8960 = 8704+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock8960 {m : ℕ} (lo : 8960 ≤ m) (hi : m < 9216) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[5],[],[3],[2141],[],[3],[],[],[3],[37],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[31],[],[3],[5],[],[3],[73678849],[],[3],[],[],[3],[7],[],[],[997],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[239],[],[],[4673],[],[3],[5],[],[3],[233],[],[3],[],[],[3],[5657],[],[],[11],[],[3],[5],[],[3],[971],[],[3],[],[],[3],[911],[],[],[947],[],[3],[5],[],[3],[2621],[],[3],[],[],[3],[263],[],[],[7],[],[3],[5],[],[3],[6761],[],[3],[],[],[3],[97],[],[],[29],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[7],[],[],[17],[],[3],[5],[],[3],[149],[],[3],[],[],[3],[41],[],[],[19],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[83],[],[],[17],[],[3],[5],[],[3],[2791,349],[],[3],[],[],[3],[211],[],[],[74981377,653],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[11],[],[],[7],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[19],[],[],[383],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[5987],[],[],[11],[],[3],[5],[],[3],[75399169],[],[3],[],[],[3],[7],[],[],[75472897,6143],[],[3]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 9216 = 8960+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock9216 {m : ℕ} (lo : 9216 ≤ m) (hi : m < 9472) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[5],[],[3],[313],[],[3],[],[],[3],[733],[],[],[1063],[],[3],[5],[],[3],[587],[],[3],[],[],[3],[17],[],[],[23],[],[3],[5],[],[3],[3271],[],[3],[],[],[3],[73],[],[],[163],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[127],[],[],[7],[],[3],[5],[],[3],[315409],[],[3],[],[],[3],[13],[],[],[13],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[76185601,17],[],[],[37],[],[3],[5],[],[3],[191],[],[3],[],[],[3],[7],[],[],[569],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[11],[],[],[3557],[],[3],[5],[],[3],[29],[],[3],[],[],[3],[59],[],[],[607],[],[3],[5],[],[3],[2693],[],[3],[],[],[3],[31],[],[],[11],[],[3],[5],[],[3],[353],[],[3],[],[],[3],[3319],[],[],[7],[],[3],[5],[],[3],[83],[],[3],[],[],[3],[109],[],[],[67],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[47],[],[],[19],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[7],[],[],[2539],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[77291521,71699],[],[],[179],[],[3],[5],[],[3],[1543],[],[3],[],[],[3],[23],[],[],[31],[],[3],[5],[],[3],[43],[],[3],[],[],[3],[17],[],[],[4519],[],[3],[5]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 9472 = 9216+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock9472 {m : ℕ} (lo : 9472 ≤ m) (hi : m < 9728) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[],[3],[73],[],[3],[],[],[3],[13],[],[],[7],[],[3],[5],[],[3],[41],[],[3],[],[],[3],[11],[],[],[1123],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[2357],[],[],[29],[],[3],[5],[],[3],[13],[],[3],[],[],[3],[7],[],[],[11],[],[3],[5],[],[3],[89],[],[3],[],[],[3],[67,17],[],[],[9007],[],[3],[5],[],[3],[5431],[],[3],[],[],[3],[53],[],[],[13],[],[3],[5],[],[3],[1097],[],[3],[],[],[3],[349],[],[],[947],[],[3],[5],[],[3],[19],[],[3],[],[],[3],[5051],[],[],[7],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[29],[],[],[281],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[37,19],[],[],[17],[],[3],[5],[],[3],[2269],[],[3],[],[],[3],[7],[],[],[83],[],[3],[5],[],[3],[31],[],[3],[],[],[3],[337],[],[],[17],[],[3],[5],[],[3],[23],[],[3],[],[],[3],[11],[],[],[311],[],[3],[5],[],[3],[17],[],[3],[],[],[3],[13],[],[],[3163],[],[3],[5],[],[3],[1579],[],[3],[],[],[3],[829],[],[],[7],[],[3],[5],[],[3],[59],[],[3],[],[],[3],[137],[],[],[79527937,17],[],[3],[5],[],[3],[7],[],[3],[],[],[3],[17],[],[],[131],[],[3],[5],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 9728 = 9472+rows.length) ▸ hi)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowBlock9728 {m : ℕ} (lo : 9728 ≤ m) (hi : m < 9768) :
    ∃ rs, absentRow (16384*m+1) rs=true := by
  let rows : List (List ℕ) := [[3],[1607],[],[3],[],[],[3],[7],[],[],[373],[],[3],[5],[],[3],[3089],[],[3],[],[],[3],[19],[],[],[13],[],[3],[5],[],[3],[11],[],[3],[],[],[3],[941],[],[]]
  exact block_sound (rows := rows) lo ((by decide +kernel : 9768 = 9728+rows.length) ▸ hi)
    (by decide +kernel)

private theorem coveringRows {m : ℕ} (hm : m<9768) : ∃ rs, absentRow (16384*m+1) rs=true := by
  by_cases h4864 : m < 4864
  · by_cases h2304 : m < 2304
    · by_cases h1024 : m < 1024
      · by_cases h512 : m < 512
        · by_cases h256 : m < 256
          · exact rowBlock0 (by omega) (by omega)
          · exact rowBlock256 (by omega) (by omega)
        · by_cases h768 : m < 768
          · exact rowBlock512 (by omega) (by omega)
          · exact rowBlock768 (by omega) (by omega)
      · by_cases h1536 : m < 1536
        · by_cases h1280 : m < 1280
          · exact rowBlock1024 (by omega) (by omega)
          · exact rowBlock1280 (by omega) (by omega)
        · by_cases h1792 : m < 1792
          · exact rowBlock1536 (by omega) (by omega)
          · by_cases h2048 : m < 2048
            · exact rowBlock1792 (by omega) (by omega)
            · exact rowBlock2048 (by omega) (by omega)
    · by_cases h3584 : m < 3584
      · by_cases h2816 : m < 2816
        · by_cases h2560 : m < 2560
          · exact rowBlock2304 (by omega) (by omega)
          · exact rowBlock2560 (by omega) (by omega)
        · by_cases h3072 : m < 3072
          · exact rowBlock2816 (by omega) (by omega)
          · by_cases h3328 : m < 3328
            · exact rowBlock3072 (by omega) (by omega)
            · exact rowBlock3328 (by omega) (by omega)
      · by_cases h4096 : m < 4096
        · by_cases h3840 : m < 3840
          · exact rowBlock3584 (by omega) (by omega)
          · exact rowBlock3840 (by omega) (by omega)
        · by_cases h4352 : m < 4352
          · exact rowBlock4096 (by omega) (by omega)
          · by_cases h4608 : m < 4608
            · exact rowBlock4352 (by omega) (by omega)
            · exact rowBlock4608 (by omega) (by omega)
  · by_cases h7424 : m < 7424
    · by_cases h6144 : m < 6144
      · by_cases h5376 : m < 5376
        · by_cases h5120 : m < 5120
          · exact rowBlock4864 (by omega) (by omega)
          · exact rowBlock5120 (by omega) (by omega)
        · by_cases h5632 : m < 5632
          · exact rowBlock5376 (by omega) (by omega)
          · by_cases h5888 : m < 5888
            · exact rowBlock5632 (by omega) (by omega)
            · exact rowBlock5888 (by omega) (by omega)
      · by_cases h6656 : m < 6656
        · by_cases h6400 : m < 6400
          · exact rowBlock6144 (by omega) (by omega)
          · exact rowBlock6400 (by omega) (by omega)
        · by_cases h6912 : m < 6912
          · exact rowBlock6656 (by omega) (by omega)
          · by_cases h7168 : m < 7168
            · exact rowBlock6912 (by omega) (by omega)
            · exact rowBlock7168 (by omega) (by omega)
    · by_cases h8704 : m < 8704
      · by_cases h7936 : m < 7936
        · by_cases h7680 : m < 7680
          · exact rowBlock7424 (by omega) (by omega)
          · exact rowBlock7680 (by omega) (by omega)
        · by_cases h8192 : m < 8192
          · exact rowBlock7936 (by omega) (by omega)
          · by_cases h8448 : m < 8448
            · exact rowBlock8192 (by omega) (by omega)
            · exact rowBlock8448 (by omega) (by omega)
      · by_cases h9216 : m < 9216
        · by_cases h8960 : m < 8960
          · exact rowBlock8704 (by omega) (by omega)
          · exact rowBlock8960 (by omega) (by omega)
        · by_cases h9472 : m < 9472
          · exact rowBlock9216 (by omega) (by omega)
          · by_cases h9728 : m < 9728
            · exact rowBlock9472 (by omega) (by omega)
            · exact rowBlock9728 (by omega) (by omega)

/-- The 487 branches force a large prime from the odd part of 1+11^e. -/
theorem large_supplier {a e : ℕ} {P : Finset ℕ} (he : 194 ≤ e) (de : 8192 ∣ e)
    (ha4 : a%4=2) (no13 : 13 ∉ P) (five : 5 ∈ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    ∃ q ∈ P, 160038913 ≤ q ∧ q ∣ 1+11^e ∧ 16384 ∣ q-1 := by
  obtain ⟨q,mem,prime,d,ord⟩ := high_order_supplier he de hP E
  refine ⟨q,mem,?_,d,ord⟩
  obtain ⟨m,hm⟩ := ord
  have qgt := prime.two_le
  have eq : q=16384*m+1 := by omega
  by_contra! small
  obtain ⟨rs,cert⟩ := coveringRows (m := m) (by omega)
  obtain ⟨close,_,uniq,seed,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  apply absentRow_sound hP no13 (fun p hp dv => uniq 3 (by decide) (by decide) (by decide) p hp 5 five dv (by decide))
    (seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4))
    (fun r pr ne ne11 => close r pr ne (by simpa only [Finset.mem_singleton] using ne11))
    cert (eq ▸ mem)


set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem required_223_487 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (pat : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,487})
    (floor : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), 9626 ≤ r) :
    ∃ q ∈ ({9811,15583} : Finset ℕ), q ∈ P := by
  by_contra! none
  have forbid (p : ℕ) (hp : p ∈ ({307,601,613,853,967,1783,5323,5503,8191,9811,15583} : Finset ℕ)) (mem : p ∈ P) : False := by
    obtain bad | small | listed := (by decide +kernel : ∀ r ∈ ({307,601,613,853,967,1783,5323,5503,8191,9811,15583} : Finset ℕ),
      (r ∈ ({223,307,487,601,613,853,967} : Finset ℕ) ∧ r ∉ ({223,487} : Finset ℕ)) ∨
      (r ∉ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ∧ r < 9626) ∨ r ∈ ({9811,15583} : Finset ℕ)) p hp
    · exact bad.2 (pat ▸ Finset.mem_inter.mpr ⟨mem,bad.1⟩)
    · exact small.2.not_ge (floor p (Finset.mem_sdiff.mpr ⟨mem,small.1⟩))
    · exact none p listed mem
  let W : ℕ → ℚ := fun p => match p with
    | 30271 => (665984/665961)
    | 58321 => (29161029161/29160437500)
    | 82903 => (10363010363/10362875000)
    | 85711 => (5357005357/5356937500)
    | 117127 => (14641014641/14640875000)
    | 131071 => (2048002048/2047984375)
    | 215863 => (863456/863451)
    | 217201 => (108601108601/108600500000)
    | 234733 => (117367117367/117366500000)
    | 240283 => (60071060071/60070750000)
    | 306847 => (9589009589/9588968750)
    | 342847 => (5357005357/5356984375)
    | 429943 => (53743053743/53742875000)
    | 466567 => (58321058321/58320875000)
    | 493567 => (7712007712/7711984375)
    | 524287 => (262144/262143)
    | 665983 => (10406010406/10405984375)
    | 676147 => (338074/338073)
    | 699007 => (10922010922/10921984375)
    | 915727 => (57233057233/57232937500)
    | 933151 => (466576/466575)
    | 979423 => (30607030607/30606968750)
    | 1048573 => (524287/524286)
    | 1283083 => (641542/641541)
    | 1326463 => (663232/663231)
    | 1331923 => (665962/665961)
    | 1352293 => (676147/676146)
    | 1726903 => (863452/863451)
    | 1866301 => (933151/933150)
    | 7496191 => (3748096/3748095)
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => (665984/665961)
    | 127 => (60071060071/60070750000)
    | 223 => (863456/863451)
    | 241 => (29161029161/29160437500)
    | 487 => (5357005357/5356937500)
    | _ => 1
  apply obstruction (cap := 2000000) (M := 88669779821450350579958136905671617586702083053847722350403452614000376046720783125950867424049584544054612306958687093173550649866398143320247130180694158494718030325621551347247574155264) (S := {30271,58321,82903,85711,117127,131071,215863,217201,234733,240283,306847,342847,429943,466567,493567,524287,665983,676147,699007,915727,933151,979423,1048573,1283083,1326463,1331923,1352293,1726903,1866301}) (D := {43,127,223,241,487})
    W F (714649423505/714575183872) ha ha4 he hP incl ex forbid E
  case table =>
    apply closure_table (cap := 2000000) (M := 88669779821450350579958136905671617586702083053847722350403452614000376046720783125950867424049584544054612306958687093173550649866398143320247130180694158494718030325621551347247574155264) [(2, 22), (11, 7), (43, 1), (127, 1), (223, 1), (241, 1), (487, 1), (30271, 1), (58321, 1), (82903, 1), (85711, 1), (117127, 1), (131071, 1), (215863, 1), (217201, 1), (234733, 1), (240283, 1), (306847, 1), (342847, 1), (429943, 1), (466567, 1), (493567, 1), (524287, 1), (665983, 1), (676147, 1), (699007, 1), (915727, 1), (933151, 1), (979423, 1), (1048573, 1), (1283083, 1), (1326463, 1), (1331923, 1), (1352293, 1), (1726903, 1), (1866301, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 73, 79, 83, 97, 107, 109, 127, 139, 163, 173, 211, 229, 233, 257, 307, 347, 433]
    · intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem required_223_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (pat : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,967})
    (floor : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), 892 ≤ r) :
    ∃ q ∈ ({1783,1933,1951,2683} : Finset ℕ), q ∈ P := by
  by_contra! none
  have forbid (p : ℕ) (hp : p ∈ ({307,487,601,613,853,1783,1933,1951,2683} : Finset ℕ)) (mem : p ∈ P) : False := by
    obtain bad | small | listed := (by decide +kernel : ∀ r ∈ ({307,487,601,613,853,1783,1933,1951,2683} : Finset ℕ),
      (r ∈ ({223,307,487,601,613,853,967} : Finset ℕ) ∧ r ∉ ({223,967} : Finset ℕ)) ∨
      (r ∉ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ∧ r < 892) ∨ r ∈ ({1783,1933,1951,2683} : Finset ℕ)) p hp
    · exact bad.2 (pat ▸ Finset.mem_inter.mpr ⟨mem,bad.1⟩)
    · exact small.2.not_ge (floor p (Finset.mem_sdiff.mpr ⟨mem,small.1⟩))
    · exact none p listed mem
  let W : ℕ → ℚ := fun p => match p with
    | 5323 => (42593331/42584000)
    | 5503 => (1376043/1375750)
    | 8191 => (2048064/2047625)
    | 9811 => (78498453/78488000)
    | 15493 => (247911747/247888000)
    | 16381 => (262120191/262096000)
    | 20983 => (83938623/83932000)
    | 29401 => (470446701/470416000)
    | 30271 => (15136473/15135500)
    | 31231 => (3904122/3903875)
    | 42943 => (21472/21471)
    | 58321 => (29161/29160)
    | 117127 => (58564/58563)
    | 131071 => (65536/65535)
    | 524287 => (262144/262143)
    | 7496191 => (3748096/3748095)
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => (1376043/1375750)
    | 61 => (247911747/247888000)
    | 127 => (247911747/247888000)
    | 223 => (78498453/78488000)
    | 241 => (470446701/470416000)
    | 967 => (32001/32000)
    | _ => 1
  apply obstruction (cap := 64000) (M := 1234812132396099239563994801571082818633706666353748602381858539926741091090432) (S := {5323,5503,8191,9811,15493,16381,20983,29401,30271,31231,42943,58321}) (D := {43,61,127,223,241,967})
    W F (86560627401005/86463597248512) ha ha4 he hP incl ex forbid E
  case table =>
    apply closure_table (cap := 64000) (M := 1234812132396099239563994801571082818633706666353748602381858539926741091090432) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (223, 1), (241, 1), (967, 1), (5323, 1), (5503, 1), (8191, 1), (9811, 1), (15493, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1), (58321, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 67, 73, 97, 107, 109, 127, 137, 157, 181]
    · intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem required_307_613_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (pat : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,613,967})
    (floor : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), 1401 ≤ r) :
    ∃ q ∈ ({1933,1951,2683,4903,5323} : Finset ℕ), q ∈ P := by
  by_contra! none
  have forbid (p : ℕ) (hp : p ∈ ({223,487,601,853,1933,1951,2683,4903,5323} : Finset ℕ)) (mem : p ∈ P) : False := by
    obtain bad | small | listed := (by decide +kernel : ∀ r ∈ ({223,487,601,853,1933,1951,2683,4903,5323} : Finset ℕ),
      (r ∈ ({223,307,487,601,613,853,967} : Finset ℕ) ∧ r ∉ ({307,613,967} : Finset ℕ)) ∨
      (r ∉ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ∧ r < 1401) ∨ r ∈ ({1933,1951,2683,4903,5323} : Finset ℕ)) p hp
    · exact bad.2 (pat ▸ Finset.mem_inter.mpr ⟨mem,bad.1⟩)
    · exact small.2.not_ge (floor p (Finset.mem_sdiff.mpr ⟨mem,small.1⟩))
    · exact none p listed mem
  let W : ℕ → ℚ := fun p => match p with
    | 5503 => (2064043/2063625)
    | 8191 => (6144128/6142875)
    | 15493 => (371863747/371832000)
    | 16381 => (393176191/393144000)
    | 20983 => (125906623/125898000)
    | 29401 => (705662701/705624000)
    | 30271 => (22704473/22703250)
    | 31231 => (11712244/11711625)
    | 42943 => (32208671/32207250)
    | 58321 => (29161/29160)
    | 82903 => (41452/41451)
    | 117127 => (58564/58563)
    | 131071 => (65536/65535)
    | 524287 => (262144/262143)
    | 7496191 => (3748096/3748095)
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => (2064043/2063625)
    | 61 => (371863747/371832000)
    | 127 => (371863747/371832000)
    | 241 => (705662701/705624000)
    | 613 => (48001/48000)
    | 967 => (48001/48000)
    | _ => 1
  apply obstruction (cap := 96000) (M := 5388364969684743335597439969785830123554614309009421266950495062183737556992) (S := {5503,8191,15493,16381,20983,29401,30271,31231,42943,58321,82903}) (D := {43,61,127,241,613,967})
    W F (237944684290655/237774892433408) ha ha4 he hP incl ex forbid E
  case table =>
    apply closure_table (cap := 96000) (M := 5388364969684743335597439969785830123554614309009421266950495062183737556992) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (241, 1), (613, 1), (967, 1), (5503, 1), (8191, 1), (15493, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1), (58321, 1), (82903, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 67, 73, 83, 107, 109, 127, 137, 157, 181]
    · intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem required_307_487_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (pat : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,487,967})
    (floor : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), 3418 ≤ r) :
    ∃ q ∈ ({5323,5503,8191} : Finset ℕ), q ∈ P := by
  by_contra! none
  have forbid (p : ℕ) (hp : p ∈ ({223,601,613,853,1933,5323,5503,8191} : Finset ℕ)) (mem : p ∈ P) : False := by
    obtain bad | small | listed := (by decide +kernel : ∀ r ∈ ({223,601,613,853,1933,5323,5503,8191} : Finset ℕ),
      (r ∈ ({223,307,487,601,613,853,967} : Finset ℕ) ∧ r ∉ ({307,487,967} : Finset ℕ)) ∨
      (r ∉ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ∧ r < 3418) ∨ r ∈ ({5323,5503,8191} : Finset ℕ)) p hp
    · exact bad.2 (pat ▸ Finset.mem_inter.mpr ⟨mem,bad.1⟩)
    · exact small.2.not_ge (floor p (Finset.mem_sdiff.mpr ⟨mem,small.1⟩))
    · exact none p listed mem
  let W : ℕ → ℚ := fun p => match p with
    | 15583 => (23376487/23374500)
    | 30271 => (22704473/22703250)
    | 58321 => (29161/29160)
    | 74293 => (37147/37146)
    | 77977 => (38989/38988)
    | 82903 => (41452/41451)
    | 85711 => (42856/42855)
    | 117127 => (58564/58563)
    | 131071 => (65536/65535)
    | 524287 => (262144/262143)
    | 7496191 => (3748096/3748095)
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => (22704473/22703250)
    | 127 => (38989/38988)
    | 241 => (29161/29160)
    | 307 => (37147/37146)
    | 487 => (23376487/23374500)
    | 967 => (48001/48000)
    | _ => 1
  apply obstruction (cap := 96000) (M := 17612287185475506250595533418191890044888123943210459991113728) (S := {15583,30271,58321,74293,77977,82903,85711}) (D := {43,127,241,307,487,967})
    W F (951377846217515/951099569733632) ha ha4 he hP incl ex forbid E
  case table =>
    apply closure_table (cap := 96000) (M := 17612287185475506250595533418191890044888123943210459991113728) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (307, 1), (487, 1), (967, 1), (15583, 1), (30271, 1), (58321, 1), (74293, 1), (77977, 1), (82903, 1), (85711, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 67, 71, 73, 83, 107, 109, 157]
    · intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1 (prime_of_cert)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem exponent_factor {q d : ℕ} (h : (11 : ZMod q)^d = -1) : q ∣ 1+11^d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  rw [h, add_neg_cancel]

private theorem cert17029 : Nat.Prime 17029 := by
  apply prime_of_cert 17029 10 (List.replicate 2 2 ++ List.replicate 2 3 ++ [11] ++ [43]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert147457 : Nat.Prime 147457 := by
  apply prime_of_cert 147457 10 (List.replicate 14 2 ++ List.replicate 2 3) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert385531 : Nat.Prime 385531 := by
  apply prime_of_cert 385531 26 ([2] ++ [3] ++ [5] ++ [71] ++ [181]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1097729 : Nat.Prime 1097729 := by
  apply prime_of_cert 1097729 3 (List.replicate 14 2 ++ [67]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert1376257 : Nat.Prime 1376257 := by
  apply prime_of_cert 1376257 5 (List.replicate 16 2 ++ [3] ++ [7]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert1589249 : Nat.Prime 1589249 := by
  apply prime_of_cert 1589249 3 (List.replicate 14 2 ++ [97]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert3850241 : Nat.Prime 3850241 := by
  apply prime_of_cert 3850241 3 (List.replicate 14 2 ++ [5] ++ [47]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert10027009 : Nat.Prime 10027009 := by
  apply prime_of_cert 10027009 7 (List.replicate 16 2 ++ List.replicate 2 3 ++ [17]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert91865089 : Nat.Prime 91865089 := by
  apply prime_of_cert 91865089 19 (List.replicate 14 2 ++ List.replicate 2 3 ++ [7] ++ [89]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert236716033 : Nat.Prime 236716033 := by
  apply prime_of_cert 236716033 5 (List.replicate 18 2 ++ [3] ++ [7] ++ [43]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert363282433 : Nat.Prime 363282433 := by
  apply prime_of_cert 363282433 5 (List.replicate 14 2 ++ [3] ++ [19] ++ [389]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1191813121 : Nat.Prime 1191813121 := by
  apply prime_of_cert 1191813121 17 (List.replicate 13 2 ++ List.replicate 2 3 ++ [5] ++ [53] ++ [61]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1840545793 : Nat.Prime 1840545793 := by
  apply prime_of_cert 1840545793 5 (List.replicate 15 2 ++ List.replicate 2 3 ++ List.replicate 2 79) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert2383626241 : Nat.Prime 2383626241 := by
  apply prime_of_cert 2383626241 21 (List.replicate 14 2 ++ List.replicate 2 3 ++ [5] ++ [53] ++ [61]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert51358679041 : Nat.Prime 51358679041 := by
  apply prime_of_cert 51358679041 7 (List.replicate 14 2 ++ [3] ++ [5] ++ [53] ++ [3943]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert184683593729 : Nat.Prime 184683593729 := by
  apply prime_of_cert 184683593729 3 (List.replicate 32 2 ++ [43]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert1819992391681 : Nat.Prime 1819992391681 := by
  apply prime_of_cert 1819992391681 41 (List.replicate 30 2 ++ [3] ++ [5] ++ [113]) (by decide +kernel)
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-- In the two 487 patterns the large exponent avoids every odd multiple of each listed index. -/
theorem forbidden_exponents {a e : ℕ} {P : Finset ℕ}
    (ha4 : a%4=2) (five : 5 ∈ P) (no13 : 13 ∉ P)
    (seven : ∀ p ∈ P, 7 ∣ p+1 → p=223 ∨ p=307)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    ∀ d ∈ ([8192*7, 8192*9, 8192*17, 8192*19, 8192*43, 8192*47, 8192*53, 8192*61, 8192*67, 8192*79, 8192*89, 8192*97, 2^29, 2^31] : List ℕ), e%(2*d) ≠ d := by
  obtain ⟨reach, _, unique, occupied, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 11)) balance
  have ban3 (p : ℕ) (hp : p ∈ P) (ne : p ≠ 5) (dv : 3 ∣ p+1) : False :=
    ne (unique 3 (by decide) (by decide) (by decide) p hp 5 five dv (by decide))
  have ban5 := occupied 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4)
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have dv := (exponent_factor (q := 1376257) (d := 57344) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1376257 cert1376257 (by decide) (by decide) dv
    exact no13 (reach 13 (by decide) (by decide) (by decide) 1376257 h0 (by decide))
  · have dv := (exponent_factor (q := 147457) (d := 73728) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 147457 cert147457 (by decide) (by decide) dv
    have h1 := reach 17 (by norm_num) (by decide) (by decide) 147457 h0 (by decide)
    exact ban3 17 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 10027009) (d := 139264) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 10027009 cert10027009 (by decide) (by decide) dv
    exact ban5 10027009 h0 (by decide)
  · have dv := (exponent_factor (q := 363282433) (d := 155648) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 363282433 cert363282433 (by decide) (by decide) dv
    have h1 := reach 71 (by norm_num) (by decide) (by decide) 363282433 h0 (by decide)
    exact ban3 71 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 236716033) (d := 352256) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 236716033 cert236716033 (by decide) (by decide) dv
    have h1 := reach 385531 cert385531 (by decide) (by decide) 236716033 h0 (by decide)
    rcases seven 385531 h1 (by decide) with hs | hs <;> omega
  · have dv := (exponent_factor (q := 3850241) (d := 385024) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 3850241 cert3850241 (by decide) (by decide) dv
    exact ban3 3850241 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 51358679041) (d := 434176) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 51358679041 cert51358679041 (by decide) (by decide) dv
    have h1 := reach 293 (by norm_num) (by decide) (by decide) 51358679041 h0 (by decide)
    exact ban3 293 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 2383626241) (d := 499712) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 2383626241 cert2383626241 (by decide) (by decide) dv
    have h1 := reach 1191813121 cert1191813121 (by decide) (by decide) 2383626241 h0 (by decide)
    have h2 := reach 47 (by norm_num) (by decide) (by decide) 1191813121 h1 (by decide)
    exact ban3 47 h2 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1097729) (d := 548864) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1097729 cert1097729 (by decide) (by decide) dv
    exact ban3 1097729 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1840545793) (d := 647168) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1840545793 cert1840545793 (by decide) (by decide) dv
    have h1 := reach 313 (by norm_num) (by decide) (by decide) 1840545793 h0 (by decide)
    have h2 := reach 157 (by norm_num) (by decide) (by decide) 313 h1 (by decide)
    have h3 := reach 79 (by norm_num) (by decide) (by decide) 157 h2 (by decide)
    exact ban5 79 h3 (by decide)
  · have dv := (exponent_factor (q := 91865089) (d := 729088) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 91865089 cert91865089 (by decide) (by decide) dv
    exact ban5 91865089 h0 (by decide)
  · have dv := (exponent_factor (q := 1589249) (d := 794624) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1589249 cert1589249 (by decide) (by decide) dv
    exact ban3 1589249 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1819992391681) (d := 536870912) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1819992391681 cert1819992391681 (by decide) (by decide) dv
    have h1 := reach 17029 cert17029 (by decide) (by decide) 1819992391681 h0 (by decide)
    exact ban5 17029 h1 (by decide)
  · have dv := (exponent_factor (q := 184683593729) (d := 2147483648) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 184683593729 cert184683593729 (by decide) (by decide) dv
    exact ban3 184683593729 h0 (by decide) (by decide)



private theorem support_budget {a e : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (inc : C ⊆ P) : (∏ p ∈ C, (1+1/(p:ℚ))) ≤ 2 := by
  let v : ℚ := ∏ p ∈ C, (1+1/(p:ℚ))
  have pos : 0 < v := Finset.prod_pos (fun _ _ => by positivity)
  have ratio := residual_eq hP balance inc (R := 2/v) (div_mul_cancel₀ 2 pos.ne')
  have lower : 1 ≤ 2/v := by
    rw [← ratio]
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
    · exact Finset.one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  simpa [v] using (le_div_iff₀ pos).mp lower

private theorem classify_required_223_487 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ⊆ P) (has : ∃ q ∈ ({9811,15583} : Finset ℕ), q ∈ P) :
    (P ∩ ({9811,15583} : Finset ℕ)) ∈ ({{9811},{15583}} : Finset (Finset ℕ)) ∧ (9811 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,9811} : Finset ℕ), 508448 ≤ r) ∧ (15583 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,15583} : Finset ℕ), 25178 ≤ r) := by
  let I := P ∩ ({9811,15583} : Finset ℕ)
  have incI : I ⊆ P := Finset.inter_subset_left
  have nonempty : I.Nonempty := by
    obtain ⟨q,hq,mem⟩ := has
    exact ⟨q, Finset.mem_inter.mpr ⟨mem,hq⟩⟩
  have unique := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
  have classify : I ∈ ({{9811},{15583}} : Finset (Finset ℕ)) := by
    apply (by decide +kernel : ∀ Z ∈ ({9811,15583} : Finset ℕ).powerset, Z.Nonempty →
      (∏ p ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ∪ Z, (1+1/(p:ℚ))) ≤ 2 →
      (∀ p ∈ Z, ∀ q ∈ Z, 61 ∣ p+1 → 61 ∣ q+1 → p=q) → Z ∈ ({{9811},{15583}} : Finset (Finset ℕ))) I
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact nonempty
    · exact support_budget hP E (Finset.union_subset incl incI)
    · exact fun p hp q hq => unique 61 (by decide) (by decide) (by decide) p (incI hp) q (incI hq)
  refine ⟨classify,?_ ,?_ ⟩
  · intro mem
    have inc : ({3,5,7,31,43,61,127,223,241,487,9811} : Finset ℕ) ⊆ P := by
      intro r hr
      rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,487,9811} : Finset ℕ), r=9811 ∨ r ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ)) r hr with rfl | h
      · exact mem
      · exact incl h
    exact remaining_floor hP E inc (R := 31441369928285/31441308090368) (by decide +kernel) (by decide +kernel)
  · intro mem
    have inc : ({3,5,7,31,43,61,127,223,241,487,15583} : Finset ℕ) ⊆ P := by
      intro r hr
      rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,487,15583} : Finset ℕ), r=15583 ∨ r ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ)) r hr with rfl | h
      · exact mem
      · exact incl h
    exact remaining_floor hP E inc (R := 22867314099545/22866405883904) (by decide +kernel) (by decide +kernel)

private theorem classify_required_223_967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ P) (has : ∃ q ∈ ({1783,1933,1951,2683} : Finset ℕ), q ∈ P) :
    (P ∩ ({1783,1933,1951,2683} : Finset ℕ)) ∈ ({{1783},{1933},{1951},{2683},{1783,1933},{1783,1951},{1783,2683},{1933,1951},{1933,2683}} : Finset (Finset ℕ)) := by
  let I := P ∩ ({1783,1933,1951,2683} : Finset ℕ)
  have incI : I ⊆ P := Finset.inter_subset_left
  have nonempty : I.Nonempty := by
    obtain ⟨q,hq,mem⟩ := has
    exact ⟨q, Finset.mem_inter.mpr ⟨mem,hq⟩⟩
  have unique := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
  have classify : I ∈ ({{1783},{1933},{1951},{2683},{1783,1933},{1783,1951},{1783,2683},{1933,1951},{1933,2683}} : Finset (Finset ℕ)) := by
    apply (by decide +kernel : ∀ Z ∈ ({1783,1933,1951,2683} : Finset ℕ).powerset, Z.Nonempty →
      (∏ p ∈ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ∪ Z, (1+1/(p:ℚ))) ≤ 2 →
      (∀ p ∈ Z, ∀ q ∈ Z, 61 ∣ p+1 → 61 ∣ q+1 → p=q) → Z ∈ ({{1783},{1933},{1951},{2683},{1783,1933},{1783,1951},{1783,2683},{1933,1951},{1933,2683}} : Finset (Finset ℕ))) I
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact nonempty
    · exact support_budget hP E (Finset.union_subset incl incI)
    · exact fun p hp q hq => unique 61 (by decide) (by decide) (by decide) p (incI hp) q (incI hq)
  exact classify

private theorem classify_required_307_613_967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ⊆ P) (has : ∃ q ∈ ({1933,1951,2683,4903,5323} : Finset ℕ), q ∈ P) :
    (P ∩ ({1933,1951,2683,4903,5323} : Finset ℕ)) ∈ ({{1933},{1951},{2683},{4903},{5323},{1933,5323},{1951,5323},{2683,4903},{2683,5323},{4903,5323}} : Finset (Finset ℕ)) := by
  let I := P ∩ ({1933,1951,2683,4903,5323} : Finset ℕ)
  have incI : I ⊆ P := Finset.inter_subset_left
  have nonempty : I.Nonempty := by
    obtain ⟨q,hq,mem⟩ := has
    exact ⟨q, Finset.mem_inter.mpr ⟨mem,hq⟩⟩
  have unique := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
  have classify : I ∈ ({{1933},{1951},{2683},{4903},{5323},{1933,5323},{1951,5323},{2683,4903},{2683,5323},{4903,5323}} : Finset (Finset ℕ)) := by
    apply (by decide +kernel : ∀ Z ∈ ({1933,1951,2683,4903,5323} : Finset ℕ).powerset, Z.Nonempty →
      (∏ p ∈ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ∪ Z, (1+1/(p:ℚ))) ≤ 2 →
      (∀ p ∈ Z, ∀ q ∈ Z, 61 ∣ p+1 → 61 ∣ q+1 → p=q) → Z ∈ ({{1933},{1951},{2683},{4903},{5323},{1933,5323},{1951,5323},{2683,4903},{2683,5323},{4903,5323}} : Finset (Finset ℕ))) I
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact nonempty
    · exact support_budget hP E (Finset.union_subset incl incI)
    · exact fun p hp q hq => unique 61 (by decide) (by decide) (by decide) p (incI hp) q (incI hq)
  exact classify

private theorem classify_required_307_487_967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ⊆ P) (has : ∃ q ∈ ({5323,5503,8191} : Finset ℕ), q ∈ P) :
    (P ∩ ({5323,5503,8191} : Finset ℕ)) ∈ ({{5323},{5503},{8191}} : Finset (Finset ℕ)) ∧ (5323 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5323} : Finset ℕ), 9552 ≤ r) ∧ (5503 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5503} : Finset ℕ), 9022 ≤ r) ∧ (8191 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,8191} : Finset ℕ), 5866 ≤ r) := by
  let I := P ∩ ({5323,5503,8191} : Finset ℕ)
  have incI : I ⊆ P := Finset.inter_subset_left
  have nonempty : I.Nonempty := by
    obtain ⟨q,hq,mem⟩ := has
    exact ⟨q, Finset.mem_inter.mpr ⟨mem,hq⟩⟩
  have unique := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
  have classify : I ∈ ({{5323},{5503},{8191}} : Finset (Finset ℕ)) := by
    apply (by decide +kernel : ∀ Z ∈ ({5323,5503,8191} : Finset ℕ).powerset, Z.Nonempty →
      (∏ p ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ∪ Z, (1+1/(p:ℚ))) ≤ 2 →
      (∀ p ∈ Z, ∀ q ∈ Z, 61 ∣ p+1 → 61 ∣ q+1 → p=q) → Z ∈ ({{5323},{5503},{8191}} : Finset (Finset ℕ))) I
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact nonempty
    · exact support_budget hP E (Finset.union_subset incl incI)
    · exact fun p hp q hq => unique 61 (by decide) (by decide) (by decide) p (incI hp) q (incI hq)
  refine ⟨classify,?_ ,?_ ,?_ ⟩
  · intro mem
    have inc : ({3,5,7,31,43,61,127,241,307,487,967,5323} : Finset ℕ) ⊆ P := by
      intro r hr
      rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,487,967,5323} : Finset ℕ), r=5323 ∨ r ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ)) r hr with rfl | h
      · exact mem
      · exact incl h
    exact remaining_floor hP E inc (R := 5064184275415832345/5063654109261856768) (by decide +kernel) (by decide +kernel)
  · intro mem
    have inc : ({3,5,7,31,43,61,127,241,307,487,967,5503} : Finset ℕ) ⊆ P := by
      intro r hr
      rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,487,967,5503} : Finset ℕ), r=5503 ∨ r ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ)) r hr with rfl | h
      · exact mem
      · exact incl h
    exact remaining_floor hP E inc (R := 121754239249650815/121740744925904896) (by decide +kernel) (by decide +kernel)
  · intro mem
    have inc : ({3,5,7,31,43,61,127,241,307,487,967,8191} : Finset ℕ) ⊆ P := by
      intro r hr
      rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,487,967,8191} : Finset ℕ), r=8191 ∨ r ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ)) r hr with rfl | h
      · exact mem
      · exact incl h
    exact remaining_floor hP E inc (R := 7792735938367665365/7791407675257913344) (by decide +kernel) (by decide +kernel)

/-- The uniform gap estimate with 223 supplying seven. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) →
    (∀ q ∈ P, 7 ∣ q+1 → q=223) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) ∈ ({{223,487},{223,967}} : Finset (Finset ℕ))) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,487} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), 9626 ≤ r) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), 892 ≤ r) →
    (487 ∈ P → 8192 ∣ e) →
    (487 ∈ P → ∃ q ∈ P, 160038913 ≤ q ∧ q ∣ 1+11^e ∧ 16384 ∣ q-1) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,487} → (P ∩ ({9811,15583} : Finset ℕ)) ∈ ({{9811},{15583}} : Finset (Finset ℕ)) ∧ (9811 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,9811} : Finset ℕ), 508448 ≤ r) ∧ (15583 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,15583} : Finset ℕ), 25178 ≤ r)) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,967} → (P ∩ ({1783,1933,1951,2683} : Finset ℕ)) ∈ ({{1783},{1933},{1951},{2683},{1783,1933},{1783,1951},{1783,2683},{1933,1951},{1933,2683}} : Finset (Finset ℕ))) →
    (∀ d ∈ ([8192*7, 8192*9, 8192*17, 8192*19, 8192*43, 8192*47, 8192*53, 8192*61, 8192*67, 8192*79, 8192*89, 8192*97, 2^29, 2^31] : List ℕ), e%(2*d) ≠ d) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

/-- The uniform gap estimate with 307 supplying seven. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) →
    (∀ q ∈ P, 7 ∣ q+1 → q=307) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ))) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,613,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), 1401 ≤ r) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,487,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), 3418 ≤ r) →
    (487 ∈ P → 8192 ∣ e) →
    (487 ∈ P → ∃ q ∈ P, 160038913 ≤ q ∧ q ∣ 1+11^e ∧ 16384 ∣ q-1) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,613,967} → (P ∩ ({1933,1951,2683,4903,5323} : Finset ℕ)) ∈ ({{1933},{1951},{2683},{4903},{5323},{1933,5323},{1951,5323},{2683,4903},{2683,5323},{4903,5323}} : Finset (Finset ℕ))) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,487,967} → (P ∩ ({5323,5503,8191} : Finset ℕ)) ∈ ({{5323},{5503},{8191}} : Finset (Finset ℕ)) ∧ (5323 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5323} : Finset ℕ), 9552 ≤ r) ∧ (5503 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5503} : Finset ℕ), 9022 ≤ r) ∧ (8191 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,8191} : Finset ℕ), 5866 ≤ r)) →
    (∀ d ∈ ([8192*7, 8192*9, 8192*17, 8192*19, 8192*43, 8192*47, 8192*53, 8192*61, 8192*67, 8192*79, 8192*89, 8192*97, 2^29, 2^31] : List ℕ), e%(2*d) ≠ d) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨D1,h1⟩ ⟨D2,h2⟩
  refine ⟨max D1 D2,?_⟩
  intro a e P he cls ha ha4 hP zP incl excl E
  have ea : Even a := Nat.even_iff.mpr (by omega)
  have ee : Even e := Nat.even_iff.mpr (by rcases cls with m | ⟨k,hk⟩ <;> omega)
  have link := linked_of_balance ea ee hP zP E
  have f := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have exp61 (hit : 487 ∈ P) : 8192 ∣ e := by
    rcases cls with c | d
    · have hd : 61 ∣ 1+11^e := (by decide : 61 ∣ 1+11^2).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0 := 2) c)
      exact (f.2.2.2.2.2.2.2 61 (by decide) (by decide) (by decide) hd 487 hit (by decide)).elim
    · exact d
  have forced := fun hit : 487 ∈ P => large_supplier he (exp61 hit) ha4 excl (incl (by decide : 5 ∈ core)) hP E
  have pattern := support_patterns ha ha4 he hP incl excl E
  have split := (by decide +kernel : ∀ I ∈ fullPatterns,
    (I ∈ ({{223,487},{223,967}} : Finset (Finset ℕ))) ∨
    (I ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ)))) _ pattern
  rcases split with g | g
  · have hit := (by decide : ∀ I ∈ ({{223,487},{223,967}} : Finset (Finset ℕ)), 223 ∈ I) _ g
    have inp := (Finset.mem_inter.mp hit).1
    have single := fun q (hq : q ∈ P) (dv : 7 ∣ q+1) => f.2.2.1 7 (by decide) (by decide) (by decide) q hq 223 inp dv (by decide)
    have floor0 (ids : P ∩ seven = {223,487}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), 9626 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), r ∈ core ∨ r ∈ ({223,487} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 714649423505/714575183872) (by decide +kernel) (by decide +kernel)
    have floor1 (ids : P ∩ seven = {223,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), 892 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), r ∈ core ∨ r ∈ ({223,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 86560627401005/86463597248512) (by decide +kernel) (by decide +kernel)
    have must0 : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,487} → (P ∩ ({9811,15583} : Finset ℕ)) ∈ ({{9811},{15583}} : Finset (Finset ℕ)) ∧ (9811 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,9811} : Finset ℕ), 508448 ≤ r) ∧ (15583 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487,15583} : Finset ℕ), 25178 ≤ r) := by
      intro pat
      have inc : ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ⊆ P := by
        intro r hr
        obtain base | inPattern := (by decide : ∀ x ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), x ∈ core ∨ x ∈ ({223,487} : Finset ℕ)) r hr
        · exact incl base
        · exact (Finset.mem_inter.mp (pat.symm ▸ inPattern)).1
      exact classify_required_223_487 hP E inc (required_223_487 ha ha4 he hP inc excl E pat (floor0 pat))
    have must1 : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,967} → (P ∩ ({1783,1933,1951,2683} : Finset ℕ)) ∈ ({{1783},{1933},{1951},{2683},{1783,1933},{1783,1951},{1783,2683},{1933,1951},{1933,2683}} : Finset (Finset ℕ)) := by
      intro pat
      have inc : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ P := by
        intro r hr
        obtain base | inPattern := (by decide : ∀ x ∈ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), x ∈ core ∨ x ∈ ({223,967} : Finset ℕ)) r hr
        · exact incl base
        · exact (Finset.mem_inter.mp (pat.symm ▸ inPattern)).1
      exact classify_required_223_967 hP E inc (required_223_967 ha ha4 he hP inc excl E pat (floor1 pat))
    have sieve := forbidden_exponents ha4 (incl (by decide : 5 ∈ core)) excl
      (fun p hp dv => Or.inl (single p hp dv)) hP E
    exact (h1 a e P he cls ha ha4 hP zP incl excl E link single g floor0 floor1 exp61 forced must0 must1 sieve).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hit := (by decide : ∀ I ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ)), 307 ∈ I) _ g
    have inp := (Finset.mem_inter.mp hit).1
    have single := fun q (hq : q ∈ P) (dv : 7 ∣ q+1) => f.2.2.1 7 (by decide) (by decide) (by decide) q hq 307 inp dv (by decide)
    have floor0 (ids : P ∩ seven = {307,613,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), 1401 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), r ∈ core ∨ r ∈ ({307,613,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 237944684290655/237774892433408) (by decide +kernel) (by decide +kernel)
    have floor1 (ids : P ∩ seven = {307,487,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), 3418 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), r ∈ core ∨ r ∈ ({307,487,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 951377846217515/951099569733632) (by decide +kernel) (by decide +kernel)
    have must0 : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,613,967} → (P ∩ ({1933,1951,2683,4903,5323} : Finset ℕ)) ∈ ({{1933},{1951},{2683},{4903},{5323},{1933,5323},{1951,5323},{2683,4903},{2683,5323},{4903,5323}} : Finset (Finset ℕ)) := by
      intro pat
      have inc : ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ⊆ P := by
        intro r hr
        obtain base | inPattern := (by decide : ∀ x ∈ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), x ∈ core ∨ x ∈ ({307,613,967} : Finset ℕ)) r hr
        · exact incl base
        · exact (Finset.mem_inter.mp (pat.symm ▸ inPattern)).1
      exact classify_required_307_613_967 hP E inc (required_307_613_967 ha ha4 he hP inc excl E pat (floor0 pat))
    have must1 : P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,487,967} → (P ∩ ({5323,5503,8191} : Finset ℕ)) ∈ ({{5323},{5503},{8191}} : Finset (Finset ℕ)) ∧ (5323 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5323} : Finset ℕ), 9552 ≤ r) ∧ (5503 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,5503} : Finset ℕ), 9022 ≤ r) ∧ (8191 ∈ P → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967,8191} : Finset ℕ), 5866 ≤ r) := by
      intro pat
      have inc : ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ⊆ P := by
        intro r hr
        obtain base | inPattern := (by decide : ∀ x ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), x ∈ core ∨ x ∈ ({307,487,967} : Finset ℕ)) r hr
        · exact incl base
        · exact (Finset.mem_inter.mp (pat.symm ▸ inPattern)).1
      exact classify_required_307_487_967 hP E inc (required_307_487_967 ha ha4 he hP inc excl E pat (floor1 pat))
    have sieve := forbidden_exponents ha4 (incl (by decide : 5 ∈ core)) excl
      (fun p hp dv => Or.inr (single p hp dv)) hP E
    exact (h2 a e P he cls ha ha4 hP zP incl excl E link single g floor0 floor1 exp61 forced must0 must1 sieve).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
